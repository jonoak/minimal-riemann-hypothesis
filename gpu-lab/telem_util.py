import json
def load(path="results/telemetry.jsonl"):
    rows=[]
    for line in open(path):
        try:
            d=json.loads(line); c=d["smi"]["card0"]
            rows.append(dict(t=d["t"],use=float(c["GPU use (%)"]),pw=float(c["Current Socket Graphics Package Power (W)"]),
              temp=float(c["Temperature (Sensor junction) (C)"]),vram=float(c["VRAM Total Used Memory (B)"]),vtot=float(c["VRAM Total Memory (B)"])))
        except Exception: pass
    return rows
def window(t0,t1,path="results/telemetry.jsonl"):
    r=[x for x in load(path) if t0<=x["t"]<=t1]
    if not r: return dict(n=0)
    f=lambda k:[x[k] for x in r]
    return dict(n=len(r),gpu_use_mean=sum(f("use"))/len(r),gpu_use_max=max(f("use")),power_mean_w=sum(f("pw"))/len(r),power_max_w=max(f("pw")),
                temp_max_c=max(f("temp")),vram_peak_gb=max(f("vram"))/1e9,vram_total_gb=r[0]["vtot"]/1e9 if "vtot" in r[0] else None)
