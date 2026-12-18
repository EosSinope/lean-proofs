/* Compare an undirected sample with two nested uniform pin sets.
   Horizontal state 0 closed, 1 open, 4 or 5 forced east. Vertical mask 2. */
typedef unsigned long long U;
static U next(U *s) {
    U x = (*s += 0x9e3779b97f4a7c15ULL);
    x = (x ^ (x >> 30)) * 0xbf58476d1ce4e5b9ULL;
    x = (x ^ (x >> 27)) * 0x94d049bb133111ebULL;
    return x ^ (x >> 31);
}
static unsigned uniform(U *s,unsigned m) {
    unsigned threshold=(-m)%m;
    U x;
    do { x=(U)(unsigned)next(s)*m; } while ((unsigned)x<threshold);
    return x>>32;
}
int hit(int w,int h,unsigned char *a,int *q,unsigned char *seen,unsigned char stamp){
    int m=h+1,last=w*m;
    int head=0,tail=0;
    for(int i=0;i<m;i++){seen[i]=stamp;q[tail++]=i;}
    while(head<tail) {
        int u=q[head++],r=u%m;
        #define VISIT(v) do {int z=(v); if(seen[z]!=stamp){seen[z]=stamp;q[tail++]=z;}}while(0)
        if(a[u]&5){
            if(u+m>=last)return 1;
            VISIT(u+m);
        }
        if(u>=m && (a[u-m]&5)==1)VISIT(u-m);
        if(r<h && (a[u]&2))VISIT(u+1);
        if(r>0 && (a[u-1]&2))VISIT(u-1);
        #undef VISIT
    }
    return 0;
}
int simulate(int w,int h,int k,int count,U seed,int *q,unsigned char *a,unsigned char *seen,int *hist){
    int n=(w+1)*(h+1),m=w*(h+1);
    if(k<1 || 2*k>m || w<1 || h<1)return -1;
    for(int trial=0;trial<count;trial++) {
        for(int i=0;i<n;){
            U x=next(&seed);
            for(int r=0;r<32&&i<n;++r){seen[i]=0; a[i++]=x&3; x>>=2;}
        }
        int result=hit(w,h,a,q,seen,1);
        for(int j=1;j<=2;j++){
            for(int s=0;s<k;){
                unsigned i=uniform(&seed,m);
                if(!(a[i]&4)){a[i]|=4; ++s;}
            }
            result|=hit(w,h,a,q,seen,j+1)<<j;
        }
        hist[result]++;
    }
    return 0;
}
