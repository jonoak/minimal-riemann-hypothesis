// Engine 3: Hall near-miss sweep (__int128) + prime sieve for primes-in-AP envelope on MI300X (gfx942).
// Build: hipcc -O3 --offload-arch=gfx942 hall_primes_ap.hip -o hall_primes_ap
// Usage: ./hall_primes_ap hall <X> <out.txt>      ; ./hall_primes_ap sieve <N> <primes.u32>
#include <hip/hip_runtime.h>
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <vector>
#include <cmath>
#include <string>
#include <chrono>
#define CK(x) do{hipError_t e=(x); if(e!=hipSuccess){fprintf(stderr,"HIP error %s at %d\n",hipGetErrorString(e),__LINE__);exit(1);}}while(0)
typedef __int128 i128; typedef unsigned __int128 u128; typedef uint64_t u64;

struct Rec { u64 x; u64 y; u64 d; };
// For each x: y = nearest integer to x^(3/2) checked among s-1,s,s+1 (s=floor(sqrt(x^3)) from double, fixed up exactly).
__global__ void hall_kernel(u64 X, Rec* recs, unsigned* nrec, double thresh, u64* nsq){
  for(u64 x = blockIdx.x*(u64)blockDim.x+threadIdx.x+1; x <= X; x += (u64)gridDim.x*blockDim.x){
    u128 c = (u128)x*x*x;
    double dc = (double)x; dc = dc*dc*dc;
    u64 s = (u64)sqrt(dc);
    // exact fixup: s = floor(sqrt(c))
    while((u128)s*s > c) s--;
    while((u128)(s+1)*(s+1) <= c) s++;
    u128 lo = (u128)s*s, hi = (u128)(s+1)*(s+1);
    if(lo == c){ atomicAdd((unsigned long long*)nsq,1ull); continue; } // x^3 = y^2: excluded by Hall
    u64 dl = (u64)(c - lo), dh = (u64)(hi - c);
    u64 d = dl < dh ? dl : dh; u64 y = dl < dh ? s : s+1;
    // y-1, y, y+1 are all covered: nearest of floor/ceil is always the minimum
    if((double)d < thresh*sqrt((double)x)){ unsigned k = atomicAdd(nrec,1u); if(k<16384){ recs[k].x=x; recs[k].y=y; recs[k].d=d; } }
  }
}
__global__ void sieve_small(uint8_t* comp, u64 N, const uint32_t* primes, int np){
  int t = blockIdx.x*blockDim.x+threadIdx.x; if(t>=np) return;
  u64 p = primes[t];
  for(u64 m = p*p; m <= N; m += 2*p) comp[(m-1)>>1] = 1;
}
int main(int argc,char**argv){
  if(argc<4) return 1; std::string mode=argv[1]; u64 N=strtoull(argv[2],0,10); const char* out=argv[3];
  hipDeviceProp_t pr; CK(hipGetDeviceProperties(&pr,0));
  printf("device %s CUs=%d arch=%s N=%llu\n", pr.name, pr.multiProcessorCount, pr.gcnArchName,(unsigned long long)N);
  hipEvent_t e0,e1; hipEventCreate(&e0); hipEventCreate(&e1);
  int grid = pr.multiProcessorCount*64;
  if(mode=="hall"){
    Rec* r; unsigned* n; u64* nsq; CK(hipMalloc(&r,sizeof(Rec)*16384)); CK(hipMalloc(&n,4)); CK(hipMalloc(&nsq,8));
    CK(hipMemset(n,0,4)); CK(hipMemset(nsq,0,8));
    hipEventRecord(e0);
    hall_kernel<<<grid,256>>>(N,r,n,3.0,nsq);
    CK(hipDeviceSynchronize()); hipEventRecord(e1); hipEventSynchronize(e1);
    float ms; hipEventElapsedTime(&ms,e0,e1);
    unsigned hn; u64 hsq; CK(hipMemcpy(&hn,n,4,hipMemcpyDeviceToHost)); CK(hipMemcpy(&hsq,nsq,8,hipMemcpyDeviceToHost));
    std::vector<Rec> h(16384); CK(hipMemcpy(h.data(),r,sizeof(Rec)*16384,hipMemcpyDeviceToHost));
    FILE*f=fopen(out,"w"); for(unsigned k=0;k<hn&&k<16384;k++) fprintf(f,"%llu %llu %llu\n",(unsigned long long)h[k].x,(unsigned long long)h[k].y,(unsigned long long)h[k].d); fclose(f);
    printf("HALL_KERNEL_MS %.3f\nCANDIDATES %u\nSQUARE_X %llu\nX_TESTED %llu\n",ms,hn,(unsigned long long)hsq,(unsigned long long)N);
  } else {
    u64 nh=(N+1)/2; u64 rr=(u64)sqrt((double)N)+2; std::vector<char> sv(rr+1,1); std::vector<uint32_t> sp;
    for(u64 i=2;i<=rr;i++){ if(sv[i]){ if(i>2) sp.push_back((uint32_t)i); for(u64 j=i*i;j<=rr;j+=i) sv[j]=0; } }
    uint8_t* comp; CK(hipMalloc(&comp,nh+8)); CK(hipMemset(comp,0,nh+8));
    uint32_t* dsp; CK(hipMalloc(&dsp,sp.size()*4)); CK(hipMemcpy(dsp,sp.data(),sp.size()*4,hipMemcpyHostToDevice));
    hipEventRecord(e0);
    sieve_small<<<(sp.size()+255)/256,256>>>(comp,N,dsp,(int)sp.size());
    CK(hipDeviceSynchronize()); hipEventRecord(e1); hipEventSynchronize(e1);
    float ms; hipEventElapsedTime(&ms,e0,e1);
    std::vector<uint8_t> h(nh); CK(hipMemcpy(h.data(),comp,nh,hipMemcpyDeviceToHost));
    std::vector<uint32_t> pl; pl.push_back(2);
    for(u64 i=1;i<nh;i++) if(!h[i] && 2*i+1<=N) pl.push_back((uint32_t)(2*i+1));
    FILE*f=fopen(out,"wb"); fwrite(pl.data(),4,pl.size(),f); fclose(f);
    printf("SIEVE_KERNEL_MS %.3f\nPRIMES %zu\n",ms,pl.size());
  }
}
