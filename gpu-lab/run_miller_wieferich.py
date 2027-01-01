#!/usr/bin/env python3
"""Engine 2 driver: compile + run miller_wieferich.hip (gfx942) and analyse.
Lean link: Examples/MillerPrimality.lean (isStrongProbablePrime, Bach-style GRH witness bound context),
           minimal-abc-conjecture/Examples/NonWieferichPrimes.lean (Silverman non-Wieferich, a^(p-1) mod p^2)."""
import subprocess, json, time, math, sys, re
import numpy as np
import matplotlib; matplotlib.use("Agg")
import matplotlib.pyplot as plt
import telem_util
NW = int(sys.argv[1]) if len(sys.argv)>1 else 100_000_000
NP = int(sys.argv[2]) if len(sys.argv)>2 else 200_000_000
def sh(c):
    r=subprocess.run(c,shell=True,capture_output=True,text=True); 
    if r.returncode: print(r.stdout,r.stderr); raise SystemExit(1)
    return r.stdout
sh("hipcc -O3 --offload-arch=gfx942 -w miller_wieferich.hip -o miller_wieferich")
res={"engine":"miller_wieferich","N_witness":NW,"N_wieferich":NP}
def parse(o): return {k:float(v) for k,v in re.findall(r"^([A-Z_]+) ([0-9.]+)$",o,re.M)}

# ---- Sweep A ----
tA0=time.time(); o=sh(f"./miller_wieferich witness {NW} results/witness.bin"); tA1=time.time()
pa=parse(o); print(o)
w=np.fromfile("results/witness.bin",dtype=np.uint8)
n=2*np.arange(len(w),dtype=np.int64)+1
mask=w>0; nc=n[mask]; wc=w[mask].astype(np.int64)
assert len(nc)==int(pa["COMPOSITES"])
# independent CPU cross-check on a random sample (pure python, Lean-literal definition)
def spp(nn,a):
    a%=nn
    if a==0: return False
    d=nn-1; s=0
    while d%2==0: d//=2; s+=1
    x=pow(a,d,nn)
    if x==1: return True
    for _ in range(s):
        if x==nn-1: return True
        x=x*x%nn
    return False
def wit(nn):
    a=2
    while spp(nn,a): a+=1
    return a
rng=np.random.default_rng(0); idx=rng.choice(len(nc),20000,replace=False)
bad=[int(nc[i]) for i in idx if wit(int(nc[i]))!=wc[i]]
# also all small composites exhaustively
smallbad=[int(x) for x,ww in zip(nc[:50000],wc[:50000]) if wit(int(x))!=ww]
ln2=np.log(nc.astype(np.float64))**2
ratio=wc/ln2
def top(arr,k=20):
    o=np.lexsort((nc,-arr)); return o[:k]   # largest value, ties by smallest n
tw=top(wc); tr=top(ratio)
fmt=lambda i:dict(n=int(nc[i]),w=int(wc[i]),w_over_ln2=float(ratio[i]),bach_bound_2ln2=float(2*ln2[i]))
hist={int(k):int(v) for k,v in zip(*np.unique(wc,return_counts=True))}
# strong-pseudoprime-to-base-2 count (w>2) and first n with w>k records
firsts={}
for k in sorted(hist):
    j=np.argmax(wc>=k) if (wc>=k).any() else None
    if j is not None: firsts[int(k)]=int(nc[j])
res["sweepA"]=dict(composites_tested=int(len(nc)),gpu_kernel_ms=pa["WITNESS_KERNEL_MS"],total_wall_s=tA1-tA0,
  throughput_Mcomposites_per_s=len(nc)/(pa["WITNESS_KERNEL_MS"]/1e3)/1e6,
  max_w=int(wc.max()),max_w_over_ln2=float(ratio.max()),bach_max_allowed_ratio=2.0,
  never_exceeds_bach=bool((wc<=2*ln2).all()),cpu_crosscheck_sample=20000,cpu_crosscheck_mismatches=len(bad),cpu_exhaustive_first50000_mismatches=len(smallbad),
  top20_by_w=[fmt(i) for i in tw],top20_by_w_over_ln2=[fmt(i) for i in tr],histogram=hist,first_n_with_w_ge=firsts,
  window=(tA0,tA1))
print("max w",wc.max(),"max ratio",ratio.max(),"mismatch",len(bad),len(smallbad))
# plot
fig,ax=plt.subplots(1,2,figsize=(12,4.6))
step=max(1,len(nc)//400000); sel=np.arange(0,len(nc),step)
ax[0].scatter(nc[sel],wc[sel],s=2,alpha=.25,color="#1f77b4",label="w(n), sampled")
xs=np.logspace(1,np.log10(NW),300); ax[0].plot(xs,2*np.log(xs)**2,color="#d62728",label=r"Bach GRH bound $2(\ln n)^2$")
ax[0].scatter(nc[tw],wc[tw],s=30,color="#ff7f0e",zorder=5,label="top 20 by w")
ax[0].set_xscale("log"); ax[0].set_yscale("log"); ax[0].set_xlabel("odd composite n"); ax[0].set_ylabel("least strong-test witness w(n)")
ax[0].set_title(f"Least witness, all {len(nc):,} odd composites to {NW:.0e}"); ax[0].legend()
ax[1].scatter(nc[sel],ratio[sel],s=2,alpha=.25,color="#1f77b4"); ax[1].axhline(2,color="#d62728",label="Bach constant 2")
ax[1].scatter(nc[tr],ratio[tr],s=30,color="#ff7f0e",zorder=5,label="top 20 by ratio")
ax[1].set_xscale("log"); ax[1].set_xlabel("odd composite n"); ax[1].set_ylabel(r"$w(n)/(\ln n)^2$"); ax[1].set_title("Normalised by (ln n)^2"); ax[1].legend()
plt.tight_layout(); plt.savefig("plots/miller_witness_vs_bach.png",dpi=140); plt.close()

# ---- Sweep B ----
tB0=time.time(); o=sh(f"./miller_wieferich wief {NP} results/wieferich_hits.txt"); tB1=time.time(); print(o)
pb=parse(o)
hits={}
for l in open("results/wieferich_hits.txt"):
    a,p=map(int,l.split()); hits.setdefault(a,[]).append(p)
hits={a:sorted(v) for a,v in sorted(hits.items())}
known={2:[1093,3511],3:[11,1006003],5:[2,20771,40487,53471161],6:[66161,534851,3152573],7:[5,491531],10:[3,487,56598313],11:[71],13:[2,863,1747591]}
check={str(a):dict(expected=v,found=hits.get(a,[]),all_expected_found=all(x in hits.get(a,[]) for x in v)) for a,v in known.items()}
ntot=int(pb["PRIMES_TESTED"])
pairs=ntot*8
res["sweepB"]=dict(primes_tested=ntot,bases=[2,3,5,6,7,10,11,13],prime_base_pairs=pairs,hits_by_base=hits,total_hits=int(pb["HITS"]),
  non_wieferich_fraction=1-int(pb["HITS"])/pairs,gpu_kernel_ms=pb["WIEF_KERNEL_MS"],total_wall_s=tB1-tB0,
  throughput_Mpairs_per_s=pairs/(pb["WIEF_KERNEL_MS"]/1e3)/1e6,self_check=check,window=(tB0,tB1))
res["pass_self_checks"]=dict(all_known_wieferich_found=all(c["all_expected_found"] for c in check.values()),
  cpu_witness_crosscheck=(len(bad)==0 and len(smallbad)==0))
json.dump(res,open("results/miller_wieferich.json","w"),indent=1)
print(json.dumps({k:v for k,v in res.items() if k.startswith("pass")},indent=1)); print(json.dumps(res["sweepB"]["hits_by_base"]))
