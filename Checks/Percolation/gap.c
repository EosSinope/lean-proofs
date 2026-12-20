/* Compare normalized cumulative transition counts at two successive scales.
 * Uses the same critical-grid sampler as the ordinary contact measurements. */
#include "sample.c"

void gap(int w, int h, U seed, int count, int *queue,
         unsigned char *lab, unsigned char *bits, int *hist, long long *out){
    int m=h+1,n=(w+1)*m;
    for(int j=0;j<count;++j) {
        for(int i=0;i<n;){
            U x=next(&seed);
            for(int r=0;r<32&&i<n;++r){bits[i++]=x&3;x>>=2;}
        }
        int p,q;
        if(explore(w,h,bits,queue,lab,&p,&q)){out[0]++;continue;}
        for(int r=0;r<=w;r++)hist[r]=0;
        for(int y=0;y<m;y++) {
            int last=1, start=0;
            for(int x=1;x<=w;x++){
                int z=lab[x*m+y];
                if(z){
                    hist[x-start]+=z-last;
                    last=z;start=x;
                }
            }
        }
        if(hist[1]!=p-q){out[1]=-1;return;}
        for(int i=1;i<=w;i++)hist[i]+=hist[i-1];
        if(hist[w]!=m || hist[w/2]<0){out[1]=-1;return;}
        for(int r=1;r<=w/2;r*=2){
            long long d=2LL*hist[r]-hist[2*r];
            out[4*r]+=hist[r];
            out[4*r+1]+=hist[2*r];
            out[4*r+2]+=d;
            out[4*r+3]+=d*d;
        }
    }
}
