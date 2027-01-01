#!/usr/bin/env python3
"""Engine 3 driver: hall_primes_ap.hip (gfx942) Hall near-miss sweep + PyTorch/ROCm prime-in-AP envelope.
Lean link: minimal-abc-conjecture/Examples/PillaiAndHall.lean (Hall: |x^3-y^2| >= C x^(1/2-eps) under abc),
           Examples/PrimesInAP.lean (pi(x;N,a) = pi(x)/phi(N) + O(x^(1/2+eps)) from GRH-type input)."""
import subprocess, json, time, math, sys, re
import numpy as np, torch
import matplotlib; matplotlib.use("Agg")
import matplotlib.pyplot as plt
XH = int(sys.argv[1]) if len(sys.argv)>1 else 1_000_000_000
NP = int(sys.argv[2]) if len(sys.argv)>2 else 100_000_000
def sh(c):
    r=subprocess.run(c,shell=True,capture_output=True,text=True)
    if r.returncode: print(r.stdout,r.stderr); raise SystemExit(1)
    return r.stdout
def parse(o): return {k:float(v) for k,v in re.findall(r"^([A-Z_]+) ([0-9.]+)$",o,re.M)}
sh("hipcc -O3 --offload-arch=gfx942 -w hall_primes_ap.hip -o hall_primes_ap")
res={"engine":"hall_primes_ap"}
# ---- Sweep A: Hall ----
t0=time.time(); o=sh(f"./hall_primes_ap hall {XH} results/hall_candidates.txt"); t1=time.time(); print(o); p=parse(o)
rows=[tuple(map(int,l.split())) for l in open("results/hall_candidates.txt")]
# exact re-verification on CPU with Python big ints: nearest y to x^1.5 and d
def exact(x):
    c=x**3; s=math.isqrt(c); lo=c-s*s; hi=(s+1)**2-c
    return (s,lo) if lo<=hi else (s+1,hi)
ver=[]; mism=0
for x,y,d in rows:
    yy,dd=exact(x)
    if (yy,dd)!=(y,d): mism+=1
    ver.append((x,y,d,d/math.sqrt(x)))
ver.sort(key=lambda r:r[3])
# record-holders (successive minima of ratio as x grows)
rec=[];best=1e18
for x,y,d,r in sorted(ver):
    if r<best: best=r; rec.append(dict(x=x,y=y,abs_diff=d,ratio=r))
top=[dict(x=x,y=y,abs_diff=d,ratio=r,sign="x^3>y^2" if x**3>y*y else "x^3<y^2") for x,y,d,r in ver[:25]]
known={5234:(17,0.235),28187351:(1090,0.205),384242766:(14668,0.748)}
sc={str(x):dict(expected_abs_diff=d,found=next((r[2] for r in ver if r[0]==x),None)) for x,(d,_) in known.items()}
res["sweepA"]=dict(x_max=XH,x_tested=int(p["X_TESTED"]),perfect_square_x_excluded=int(p["SQUARE_X"]),gpu_kernel_ms=p["HALL_KERNEL_MS"],total_wall_s=t1-t0,
  throughput_billion_x_per_s=XH/(p["HALL_KERNEL_MS"]/1e3)/1e9,candidates_ratio_lt_3=len(rows),cpu_reverify_mismatches=mism,
  top25=top,record_holders=rec,self_check_known=sc,window=(t0,t1))
print(json.dumps(top[:8],indent=0)); print(sc)
# ---- Sweep B: primes in AP ----
t2=time.time(); o=sh(f"./hall_primes_ap sieve {NP} results/primes.u32"); t3=time.time(); print(o)
pr=np.fromfile("results/primes.u32",dtype=np.uint32).astype(np.int64)
dev="cuda"; P=torch.from_numpy(pr).to(dev)
from math import gcd
def phi(q): return sum(1 for a in range(1,q+1) if gcd(a,q)==1)
def kron(q,p):  # nonprincipal real character used for "Legendre" sum
    if q in (3,5,7,11): 
        r=p%q
        if r==0: return 0
        return 1 if pow(r,(q-1)//2,q)==1 else -1
    if q==4: return 0 if p%2==0 else (1 if p%4==1 else -1)
    if q==12:
        r=p%12
        return {1:1,11:1,5:-1,7:-1}.get(r,0)
sqx=torch.sqrt(P.double()); idx=torch.arange(1,len(pr)+1,device=dev,dtype=torch.float64)
checks=[int(10**(e/4)) for e in range(8,4*int(math.log10(NP))+1)]  # 10^2 ... 10^8, 4 per decade
out={}; tq0=time.time()
for q in (3,4,5,7,11,12):
    ph=phi(q); classes=[a for a in range(1,q) if gcd(a,q)==1]
    res_q=P%q; E_sup={}; cp={}
    for a in classes:
        ind=(res_q==a).double(); c=torch.cumsum(ind,0); E=(c-idx/ph)/sqx
        i=int(torch.argmax(E.abs())); E_sup[a]=dict(sup_abs=float(E[i].abs()),at_x=int(pr[i]))
        cp[a]=[float(E[int(np.searchsorted(pr,x,side="right"))-1]) for x in checks if x<=NP]
    # Legendre / character sum over primes
    lut=torch.tensor([kron(q,r) for r in range(q)],device=dev,dtype=torch.float64)
    S=torch.cumsum(lut[res_q],0); L=S/sqx; i=int(torch.argmax(L.abs()))
    Lcp=[float(L[int(np.searchsorted(pr,x,side="right"))-1]) for x in checks if x<=NP]
    worstE=max(E_sup.items(),key=lambda kv:kv[1]["sup_abs"])
    out[str(q)]=dict(phi=ph,classes=classes,sup_E_over_sqrtx_by_class=E_sup,sup_E_over_sqrtx=worstE[1]["sup_abs"],sup_E_class=worstE[0],sup_E_at_x=worstE[1]["at_x"],
      character_sum=dict(sup_abs_over_sqrtx=float(L[i].abs()),at_x=int(pr[i]),final_sum=float(S[-1]),
        character="Legendre (p/q)" if q in (3,5,7,11) else ("chi_{-4}" if q==4 else "Kronecker (12/p)")),
      checkpoints=checks[:len(Lcp)],E_over_sqrtx_checkpoints={str(a):v for a,v in cp.items()},L_over_sqrtx_checkpoints=Lcp)
torch.cuda.synchronize(); tq1=time.time()
res["sweepB"]=dict(N=NP,primes=len(pr),sieve_kernel_ms=parse(o)["SIEVE_KERNEL_MS"],torch_analysis_s=tq1-tq0,results=out,window=(t2,tq1),
  note="sup taken over every prime x<=N (exact) plus log-spaced checkpoints 4 per decade")
# plot
fig,ax=plt.subplots(1,2,figsize=(12.5,4.8)); cm=plt.get_cmap("tab10")
for j,q in enumerate(out):
    d=out[q]; ck=d["checkpoints"]
    worst=str(d["sup_E_class"]); ax[0].plot(ck,np.abs(d["E_over_sqrtx_checkpoints"][worst]),marker="o",ms=3,color=cm(j),label=f"q={q} (class {worst} worst, sup {d['sup_E_over_sqrtx']:.2f})")
    ax[1].plot(ck,np.abs(d["L_over_sqrtx_checkpoints"]),marker="o",ms=3,color=cm(j),label=f"q={q} (sup {d['character_sum']['sup_abs_over_sqrtx']:.2f})")
for a,t in zip(ax,[r"$|\pi(x;q,a)-\pi(x)/\varphi(q)|/\sqrt{x}$ (worst class)",r"$|\sum_{p\leq x}\chi_q(p)|/\sqrt{x}$"]):
    a.set_xscale("log"); a.set_xlabel("x"); a.set_ylabel(t); a.legend(fontsize=7)
ax[0].set_title("Prime counts in APs: square-root envelope"); ax[1].set_title("Legendre / character prime sums")
plt.tight_layout(); plt.savefig("plots/primes_ap_sqrt_envelope.png",dpi=140)
json.dump(res,open("results/hall_primes_ap.json","w"),indent=1)
print({q:(out[q]["sup_E_over_sqrtx"],out[q]["character_sum"]["sup_abs_over_sqrtx"]) for q in out})
