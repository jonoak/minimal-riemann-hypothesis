#!/usr/bin/env python3
"""Engine 1: PlanarCrossing tensor-network lab (PyTorch ROCm, MI300X).

Lean source: GaussianModel/Foundations/PlanarCrossing/Defs.lean
  crossing N x = if x0 = x2 and x1 = x3 then 1 else 0
  IsSquare ab bc cd da ac bd F: F x = sum_{i j k l p q} [A(x0) l i p AND B(x1) i j q AND C(x2) j k p AND D(x3) k l q]
NOTE: Lean's IsSquare uses Bool factors with Boolean AND (a {0,1} product). Part (b) here relaxes this to
REAL-valued factors with ordinary products, so it is a continuous relaxation: real-valued error floors are a
LOWER bound on what Boolean factors can achieve at the same bond dimensions, not a statement about Boolean IsSquare.
Part (a) is exact linear algebra on the crossing tensor itself (no relaxation).
"""
import json, time, math, sys, itertools
import torch
import matplotlib; matplotlib.use("Agg")
import matplotlib.pyplot as plt

dev = "cuda"
torch.backends.cuda.matmul.allow_tf32 = False
torch.set_float32_matmul_precision("highest")
res = {"engine": "planar_crossing_gpu", "device": torch.cuda.get_device_name(), "torch": torch.__version__}
windows = {}

def sync(): torch.cuda.synchronize()

def crossing_tensor(N, dtype):
    I = torch.eye(N, device=dev, dtype=dtype)
    # F[x0,x1,x2,x3] = I[x0,x2] I[x1,x3]
    return torch.einsum("ac,bd->abcd", I, I)

# ---------------- (a) exact entanglement ranks ----------------
BIPARTS = {"(0,1)|(2,3)": (0, 1, 2, 3), "(0,3)|(1,2)": (0, 3, 1, 2), "(0,2)|(1,3)": (0, 2, 1, 3)}
ta0 = time.time(); part_a = []
for k in range(2, 8):
    N = 2 ** k; dtype = torch.float64 if k <= 6 else torch.float32
    F = crossing_tensor(N, dtype)
    for name, perm in BIPARTS.items():
        t = time.time()
        M = F.permute(*perm).reshape(N * N, N * N)
        sync(); t1 = time.time()
        s = torch.linalg.svdvals(M)
        sync(); dt = time.time() - t1
        tol = s.max() * max(M.shape) * torch.finfo(dtype).eps
        rank = int((s > tol).sum())
        ent = s.double() ** 2 / (s.double() ** 2).sum()
        entropy = float(-(ent[ent > 0] * ent[ent > 0].log()).sum())
        row = dict(k=k, N=N, entries=N ** 4, gb_fp32=N ** 4 * 4 / 1e9, bipartition=name, rank=rank,
                   predicted_rank=(1 if name == "(0,2)|(1,3)" else N * N), sigma_max=float(s.max()), sigma_min_nonzero=float(s[s > tol].min()),
                   entropy_nats=entropy, svd_seconds=dt, dtype=str(dtype).split(".")[-1])
        part_a.append(row); print(row, flush=True)
    del F, M, s; torch.cuda.empty_cache()
ta1 = time.time(); windows["part_a_svd"] = (ta0, ta1)
res["part_a_entanglement"] = part_a
res["part_a_all_ranks_match_prediction"] = all(r["rank"] == r["predicted_rank"] for r in part_a)

# ---------------- peak matmul reference ----------------
def bench_mm(dtype, n=8192, it=20):
    a = torch.randn(n, n, device=dev, dtype=dtype); b = torch.randn(n, n, device=dev, dtype=dtype)
    for _ in range(3): a @ b
    sync(); t = time.time()
    for _ in range(it): a @ b
    sync(); dt = time.time() - t
    return 2 * n ** 3 * it / dt / 1e12
tb0 = time.time()
ref = {}
for nm, dt in [("fp32", torch.float32), ("fp64", torch.float64), ("bf16", torch.bfloat16)]:
    if nm == "fp32": torch.backends.cuda.matmul.allow_tf32 = False
    ref[nm + "_matmul_TFLOPS"] = bench_mm(dt)
torch.backends.cuda.matmul.allow_tf32 = True; torch.set_float32_matmul_precision("high")
ref["fp32_tf32_matmul_TFLOPS"] = bench_mm(torch.float32)
torch.backends.cuda.matmul.allow_tf32 = False; torch.set_float32_matmul_precision("highest")
tb1 = time.time(); windows["matmul_bench"] = (tb0, tb1)
res["matmul_reference_TFLOPS"] = ref; print(ref, flush=True)

# ---------------- (b) continuous IsSquare fits ----------------
def contract(A, B, C, D):
    # A[x0,l,i,p] B[x1,i,j,q] C[x2,j,k,p] D[x3,k,l,q]
    T = torch.einsum("alip,bijq->ablpjq", A, B)        # contract i
    U = torch.einsum("ablpjq,cjkp->abclqk", T, C)      # contract j,p
    return torch.einsum("abclqk,dklq->abcd", U, D)     # contract k,l,q

def flops(N, ab, bc, cd, da, ac, bd):
    return 2 * (N * N * da * ac * bc * bd * ab + N ** 3 * da * bd * cd * bc * ac + N ** 4 * cd * da * bd)

def fit(k, ab, bc, cd, da, ac, bd, seed, adam_steps, lbfgs_iters):
    N = 2 ** k; g = torch.Generator(device=dev).manual_seed(seed)
    target = crossing_tensor(N, torch.float32); tn = float(target.norm())
    scale = 0.5
    mk = lambda *s: (torch.randn(*s, device=dev, generator=g) * scale / math.sqrt(max(1, s[1] * s[2]) ** 0.5)).requires_grad_()
    A = mk(N, da, ab, ac); B = mk(N, ab, bc, bd); C = mk(N, bc, cd, ac); D = mk(N, cd, da, bd)
    ps = [A, B, C, D]
    opt = torch.optim.Adam(ps, lr=2e-2)
    sched = torch.optim.lr_scheduler.CosineAnnealingLR(opt, adam_steps, eta_min=1e-4)
    def lossf():
        return ((contract(*ps) - target) ** 2).sum() / tn ** 2
    sync(); t0 = time.time()
    for s in range(adam_steps):
        opt.zero_grad(set_to_none=True); l = lossf(); l.backward(); opt.step(); sched.step()
    lb = torch.optim.LBFGS(ps, lr=1.0, max_iter=lbfgs_iters, history_size=50, line_search_fn="strong_wolfe",
                           tolerance_grad=1e-12, tolerance_change=1e-14)
    def closure():
        lb.zero_grad(); l = lossf(); l.backward(); return l
    lb.step(closure)
    sync(); dt = time.time() - t0
    with torch.no_grad():
        F = contract(*ps); d = F - target
        rel_f = float(d.norm() / tn); mx = float(d.abs().max())
    evals = adam_steps + lbfgs_iters * 1.25
    return rel_f, mx, dt, 3 * flops(N, ab, bc, cd, da, ac, bd) * evals  # fwd+bwd ~ 3x fwd

def rank_lower_bound(N, ab, bc, cd, da, ac, bd):
    """Eckart-Young: every singular value of the (0,1)|(2,3) and (0,3)|(1,2) flattenings is 1 (N^2 of them).
    Cut {A,B}|{C,D} crosses bc,da,ac,bd; cut {A,D}|{B,C} crosses ab,cd,ac,bd => rank <= product of crossed bonds."""
    r = min(N * N, bc * da * ac * bd, ab * cd * ac * bd)
    return math.sqrt(max(0.0, 1 - r / (N * N)))

part_b = []; tc0 = time.time(); total_flops = 0.0; total_fit_time = 0.0
cfg = {3: dict(adam=2500, lb=300, seeds=3), 4: dict(adam=2500, lb=300, seeds=3), 5: dict(adam=1500, lb=200, seeds=2)}
for k in (3, 4, 5):
    N = 2 ** k
    root = int(round(math.sqrt(N)))
    perims = sorted({max(2, root), N // 2 if N // 2 > root else N})
    diags = [1, 2, 4, 8, 16, 32]
    diags = [d for d in diags if d <= N]
    for P in perims:
        for dd in diags:
            best = None
            for seed in range(cfg[k]["seeds"]):
                r = fit(k, P, P, P, P, dd, dd, seed, cfg[k]["adam"], cfg[k]["lb"])
                total_flops += r[3]; total_fit_time += r[2]
                if best is None or r[0] < best[0]: best = r
            row = dict(k=k, N=N, perimeter_bond=P, diag_bond=dd, rel_frobenius_error=best[0], max_entry_error=best[1],
                       eckart_young_rank_floor=rank_lower_bound(N, P, P, P, P, dd, dd), seeds=cfg[k]["seeds"],
                       seconds_best_seed=best[2], params=4 * N * P * P * dd)
            part_b.append(row); print(row, flush=True)
tc1 = time.time(); windows["part_b_fit"] = (tc0, tc1)
res["part_b_fits"] = part_b
res["part_b_total_fit_seconds"] = total_fit_time
res["part_b_total_TFLOP"] = total_flops / 1e12
res["part_b_sustained_TFLOPS"] = total_flops / total_fit_time / 1e12
res["note_bool_vs_real"] = ("Lean IsSquare uses Bool factors combined with Boolean AND; part (b) uses real-valued factors with "
                            "ordinary multiplication and a sum over bond indices, so it is a continuous relaxation and its error "
                            "is a lower bound for the Boolean problem at the same bond dimensions.")
res["windows"] = windows
json.dump(res, open("results/planar_crossing.json", "w"), indent=1)

# plot
fig, axs = plt.subplots(1, 3, figsize=(14, 4.6), sharey=True)
for ax, k in zip(axs, (3, 4, 5)):
    N = 2 ** k
    for P, col in zip(sorted({r["perimeter_bond"] for r in part_b if r["k"] == k}), ("#1f77b4", "#ff7f0e")):
        rows = sorted([r for r in part_b if r["k"] == k and r["perimeter_bond"] == P], key=lambda r: r["diag_bond"])
        ax.plot([r["diag_bond"] for r in rows], [max(r["rel_frobenius_error"], 1e-9) for r in rows], "o-", color=col, label=f"fit, perimeter bond {P}")
        ax.plot([r["diag_bond"] for r in rows], [max(r["eckart_young_rank_floor"], 1e-9) for r in rows], "--", color=col, alpha=.6, label=f"rank floor, perimeter {P}")
    ax.set_xscale("log", base=2); ax.set_yscale("log"); ax.set_title(f"k={k}, N={N}"); ax.set_xlabel("diagonal bond dimension (ac = bd)")
    ax.grid(alpha=.3)
axs[0].set_ylabel("relative Frobenius error vs crossing(2^k)"); axs[0].legend(fontsize=7)
fig.suptitle("Real-valued IsSquare relaxation fit to the crossing tensor (MI300X, Adam + L-BFGS)")
plt.tight_layout(); plt.savefig("plots/planar_crossing_curve.png", dpi=140)
print("DONE", res["part_b_sustained_TFLOPS"], res["part_a_all_ranks_match_prediction"])
