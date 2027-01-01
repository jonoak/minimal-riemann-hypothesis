// Engine 2: Miller witness sweep + multi-base Wieferich sweep on MI300X (gfx942).
// Build: hipcc -O3 --offload-arch=gfx942 miller_wieferich.hip -o miller_wieferich
// Usage: ./miller_wieferich witness <N> <out.bin>     (w(n) as uint8 for odd n, index (n-1)/2; 0 = prime/none)
//        ./miller_wieferich wief <N> <out.txt>         (Wieferich hits for bases 2,3,5,6,7,10,11,13)
#include <hip/hip_runtime.h>
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <vector>
#include <cmath>
#include <chrono>
#define CK(x) do{hipError_t e=(x); if(e!=hipSuccess){fprintf(stderr,"HIP error %s at %d\n",hipGetErrorString(e),__LINE__);exit(1);}}while(0)
typedef unsigned __int128 u128;
typedef uint64_t u64;

__device__ __forceinline__ u64 mulmod(u64 a, u64 b, u64 m){ return (u64)(((u128)a*b)%m); }
__device__ u64 powmod(u64 a, u64 e, u64 m){
  u64 r = 1 % m; a %= m;
  while(e){ if(e&1) r = mulmod(r,a,m); a = mulmod(a,a,m); e >>= 1; }
  return r;
}
// Mirrors Lean MillerPrimality.isStrongProbablePrime: a^d = 1 or a^(2^r d) = -1 for some r < s (in ZMod n)
__device__ bool isSPP(u64 n, u64 a){
  u64 nm1 = n-1; int s = __builtin_ctzll(nm1); u64 d = nm1 >> s;
  u64 x = powmod(a, d, n);
  if(x == 1) return true;
  for(int r=0;r<s;r++){ if(x == nm1) return true; x = mulmod(x,x,n); }
  return false;
}

// sieve: flag[i]=1 if odd number 2i+1 is composite (i>=1). Thread per odd prime p<=sqrt(N).
__global__ void sieve_small(uint8_t* comp, u64 N, const uint32_t* primes, int np){
  int t = blockIdx.x*blockDim.x+threadIdx.x; if(t>=np) return;
  u64 p = primes[t];
  for(u64 m = p*p; m <= N; m += 2*p) comp[(m-1)>>1] = 1;
}
__global__ void witness_kernel(const uint8_t* comp, uint8_t* w, u64 N){
  u64 nh = (N+1)/2; // odd numbers 1,3,...
  for(u64 i = blockIdx.x*(u64)blockDim.x+threadIdx.x; i < nh; i += (u64)gridDim.x*blockDim.x){
    u64 n = 2*i+1; uint8_t out = 0;
    if(n >= 9 && comp[i]){
      out = 255;
      for(u64 a=2; a<250; a++){ // a mod n == 0 is a non-unit: fails, as in Lean
        u64 am = a % n;
        if(am==0 || !isSPP(n, am)){ out = (uint8_t)a; break; }
      }
    }
    w[i] = out;
  }
}

__global__ void wief_kernel(const uint8_t* comp, u64 N, const uint32_t* bases, int nb, u64* hits, unsigned* nhits, u64* tested){
  u64 nh = (N+1)/2; u64 cnt = 0;
  for(u64 i = blockIdx.x*(u64)blockDim.x+threadIdx.x; i < nh+1; i += (u64)gridDim.x*blockDim.x){
    u64 p = (i==0) ? 2 : 2*i+1; // index 0 stands for p=2; odd 1 is skipped
    if(i==0 || (p>1 && p<=N && !comp[i])){
      if(i!=0 && p==1) continue;
      cnt++;
      u64 m = p*p;
      for(int b=0;b<nb;b++){
        u64 a = bases[b];
        if(p == a || (a % p)==0) continue;          // p | a: a^(p-1) = 0 mod p^2, not Wieferich
        if(powmod(a, p-1, m) == 1 % m){ unsigned k = atomicAdd(nhits,1u); if(k<4096){ hits[2*k]=p; hits[2*k+1]=a; } }
      }
    }
  }
  atomicAdd((unsigned long long*)tested, (unsigned long long)cnt);
}

int main(int argc, char** argv){
  if(argc<4){ fprintf(stderr,"usage\n"); return 1; }
  std::string mode = argv[1]; u64 N = strtoull(argv[2],0,10); const char* out = argv[3];
  hipDeviceProp_t pr; CK(hipGetDeviceProperties(&pr,0));
  printf("device %s CUs=%d arch=%s N=%llu\n", pr.name, pr.multiProcessorCount, pr.gcnArchName, (unsigned long long)N);
  u64 nh = (N+1)/2;
  // host small primes up to sqrt(N)
  u64 r = (u64)sqrt((double)N)+2; std::vector<char> sv(r+1,1); std::vector<uint32_t> sp;
  for(u64 i=2;i<=r;i++){ if(sv[i]){ if(i>2) sp.push_back((uint32_t)i); for(u64 j=i*i;j<=r;j+=i) sv[j]=0; } }
  uint8_t* comp; CK(hipMalloc(&comp, nh+8)); CK(hipMemset(comp,0,nh+8));
  uint32_t* dsp; CK(hipMalloc(&dsp, sp.size()*4)); CK(hipMemcpy(dsp, sp.data(), sp.size()*4, hipMemcpyHostToDevice));
  hipEvent_t e0,e1; hipEventCreate(&e0); hipEventCreate(&e1);
  auto t0 = std::chrono::steady_clock::now();
  hipEventRecord(e0);
  sieve_small<<<(sp.size()+255)/256,256>>>(comp,N,dsp,(int)sp.size());
  CK(hipDeviceSynchronize());
  int grid = pr.multiProcessorCount*32;
  if(mode=="witness"){
    uint8_t* w; CK(hipMalloc(&w, nh+8));
    hipEventRecord(e0);
    witness_kernel<<<grid,256>>>(comp,w,N);
    CK(hipDeviceSynchronize()); hipEventRecord(e1); hipEventSynchronize(e1);
    float ms; hipEventElapsedTime(&ms,e0,e1);
    std::vector<uint8_t> h(nh); CK(hipMemcpy(h.data(), w, nh, hipMemcpyDeviceToHost));
    FILE* f = fopen(out,"wb"); fwrite(h.data(),1,nh,f); fclose(f);
    u64 ncomp=0; for(u64 i=0;i<nh;i++) if(h[i]) ncomp++;
    double sec = std::chrono::duration<double>(std::chrono::steady_clock::now()-t0).count();
    printf("WITNESS_KERNEL_MS %.3f\nCOMPOSITES %llu\nTOTAL_SEC %.3f\n", ms,(unsigned long long)ncomp,sec);
  } else {
    uint32_t hb[8] = {2,3,5,6,7,10,11,13}; uint32_t* db; CK(hipMalloc(&db,32)); CK(hipMemcpy(db,hb,32,hipMemcpyHostToDevice));
    u64* hits; unsigned* nhits; u64* tested; CK(hipMalloc(&hits, 4096*16)); CK(hipMalloc(&nhits,4)); CK(hipMalloc(&tested,8));
    CK(hipMemset(nhits,0,4)); CK(hipMemset(tested,0,8));
    hipEventRecord(e0);
    wief_kernel<<<grid,256>>>(comp,N,db,8,hits,nhits,tested);
    CK(hipDeviceSynchronize()); hipEventRecord(e1); hipEventSynchronize(e1);
    float ms; hipEventElapsedTime(&ms,e0,e1);
    unsigned nh2; u64 tst; CK(hipMemcpy(&nh2,nhits,4,hipMemcpyDeviceToHost)); CK(hipMemcpy(&tst,tested,8,hipMemcpyDeviceToHost));
    std::vector<u64> hh(8192); CK(hipMemcpy(hh.data(),hits,4096*16,hipMemcpyDeviceToHost));
    FILE* f = fopen(out,"w"); for(unsigned k=0;k<nh2 && k<4096;k++) fprintf(f,"%llu %llu\n",(unsigned long long)hh[2*k+1],(unsigned long long)hh[2*k]); fclose(f);
    printf("WIEF_KERNEL_MS %.3f\nPRIMES_TESTED %llu\nHITS %u\n", ms,(unsigned long long)tst,nh2);
  }
  return 0;
}
