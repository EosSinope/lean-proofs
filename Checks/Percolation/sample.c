/* Boundary contact sampler. Each vertex stores a right and an up bit.
   Columns are contiguous. Scratch memory is provided by the caller.
   SplitMix64 output mixing constants from Steele, Lea and Flood (2014). */
typedef unsigned long long U;
static U next(U *s) {
    U x = (*s += 0x9e3779b97f4a7c15ULL);
    x = (x ^ (x >> 30)) * 0xbf58476d1ce4e5b9ULL;
    x = (x ^ (x >> 27)) * 0x94d049bb133111ebULL;
    return x ^ (x >> 31);
}
/* 2 travel directions per bond, labels 1 and 2 for the two clusters. */
static int explore(int w, int h, unsigned char *bits, int *queue,
                   unsigned char *lab, int *pos, int *neg) {
    int m=h+1, n=(w+1)*m;
    for(int i=0;i<n;++i)lab[i]=0;
    for(int side=1;side<=2;++side){
        int head=0,tail=0;
        for(int i=0;i<m;++i){
            int k= (side==1 ? i : w*m+i);
            if(lab[k])return 1;
            queue[tail++]=k; lab[k]=side;
        }
        while(head<tail){
            int u=queue[head++],r=u%m;
            #define VISIT(v) do {int z=(v); if(lab[z]==0){lab[z]=side;queue[tail++]=z;}}while(0)
            if(u<n-m && (bits[u]&1))VISIT(u+m);
            if(u>=m && (bits[u-m]&1))VISIT(u-m);
            if(r<h && (bits[u]&2))VISIT(u+1);
            if(r>0 && (bits[u-1]&2))VISIT(u-1);
            #undef VISIT
        }
    }
    int p=0,q=0;
    for(int k=0;k<n-m;++k){
        p+=(lab[k]==1)&(lab[k+m]==2);
        q+=(lab[k]==2)&(lab[k+m]==1);
    }
    *pos=p; *neg=q;
    return 0;
}
/* Six integers per sample block. In exact mode enumerate every configuration
   with the boundary columns wired and vertical boundary bits suppressed. */
void sample(int w, int h, U seed, int count, int exact, int *queue,
            unsigned char *lab, unsigned char *bits, long long *out){
    int n=(w+1)*(h+1);
    for(int j=0;j<count;++j){
        if(exact){
            U v=j;
            for(int i=0;i<n;++i){
                bits[i]=0;
                if(i<w*(h+1)){bits[i]=v&1;v>>=1;}
                if(i>h&&i<w*(h+1)&&i%(h+1)<h){bits[i]|=(v&1)<<1;v>>=1;}
            }
        } else {
            for(int i=0;i<n;){
                U x=next(&seed);
                for(int r=0;r<32&&i<n;++r){bits[i++]=x&3;x>>=2;}
            }
        }
        int p=0,q=0;
        int a=explore(w,h,bits,queue,lab,&p,&q);
        out[0]+=a;out[1]+=p;out[2]+=q;
        out[3]+=(long long)(p-q)*(p-q);
        out[4]+=(long long)(p+q)*(p+q);
        out[5]+=(p<q);
    }
}
