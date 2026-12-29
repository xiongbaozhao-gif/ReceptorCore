#include <cstdint>
#include <algorithm>
extern "C" void tick(const float* u, const int32_t* src, const float* W, float* H, int T,int n,int fan) {
    for (int t=0;t<T;t++){
        const float* prev=H+t*n;
        float* cur=H+(t+1)*n;
        const float* a=u+t*2*n;
        for(int i=0;i<n;i++){
            float r=a[i]+a[n+i]*prev[i];
            for(int k=0;k<fan;k++) r+=W[fan*i+k]*prev[src[fan*i+k]];
            cur[i]=std::min(std::max(r,-1.f),1.f);
        }
    }
}
