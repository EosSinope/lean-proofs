/* Every horizontal edge has one arrow. A 1 bit is east. A 2 bit opens
   the vertical edge above a vertex. The last column needs no traversal.
   SplitMix64 output mixing constants from Steele, Lea and Flood (2014). */
typedef unsigned long long U;
static U next(U *s) {
    U x = (*s += 0x9e3779b97f4a7c15ULL);
    x = (x ^ (x >> 30)) * 0xbf58476d1ce4e5b9ULL;
    x = (x ^ (x >> 27)) * 0x94d049bb133111ebULL;
    return x ^ (x >> 31);
}
static unsigned uniform(U *s, unsigned m) {
    unsigned threshold = (-m) % m;
    U x;
    do { x = (U)(unsigned)next(s)*m; } while ((unsigned)x < threshold);
    return x >> 32;
}

int reach(int w, int h, const unsigned char *a, int *queue, unsigned char *seen,
          unsigned char stamp) {
    int m=h+1, last=w*m;
    int head=0, tail=0;
    for (int i=0; i<m; ++i) { seen[i]=stamp; queue[tail++]=i; }
    while (head<tail) {
        int u=queue[head++], r=u%m;
        #define VISIT(v) do {int z=(v); if (seen[z]!=stamp) {seen[z]=stamp;queue[tail++]=z;}} while (0)
        if (a[u]&1) {
            if (u+m>=last) return 1;
            VISIT(u+m);
        }
        if (u>=m && !(a[u-m]&1)) VISIT(u-m);
        if (r<h && (a[u]&2)) VISIT(u+1);
        if (r>0 && (a[u-1]&2)) VISIT(u-1);
        #undef VISIT
    }
    return 0;
}

/* Given a uniform r-set, deleting uniform members or adding uniform
   non-members produces a uniform set at the requested rank. */
static void adjust(U *s, unsigned char *a, unsigned m, int current, int goal) {
    while (current<goal) {
        unsigned i=uniform(s,m);
        if (!(a[i]&1)) { a[i]|=1; ++current; }
    }
    while (current>goal) {
        unsigned i=uniform(s,m);
        if (a[i]&1) { a[i]^=1; --current; }
    }
}

int measure(int w, int h, int gap, int count, U seed, int *queue, unsigned char *a,
            unsigned char *seen, int *hist) {
    if (w<1 || w>2048 || h<1 || h>1024 || count<1) return -1;
    int m=w*(h+1), middle=m/2;
    if ((m&1) || gap<1 || gap>middle) return -1;
    for (int trial=0; trial<count; ++trial) {
        int rank=0;
        for (int i=0; i<m;) {
            U x=next(&seed);
            for (int j=0; j<32 && i<m; ++j) {
                seen[i]=0; a[i++]=x&3; rank+=x&1; x>>=2;
            }
        }
        int z=reach(w,h,a,queue,seen,1);
        adjust(&seed,a,m,rank,middle-gap);
        z|=reach(w,h,a,queue,seen,2)<<1;
        adjust(&seed,a,m,middle-gap,middle);
        z|=reach(w,h,a,queue,seen,3)<<2;
        adjust(&seed,a,m,middle,middle+gap);
        z|=reach(w,h,a,queue,seen,4)<<3;
        ++hist[z];
    }
    return 0;
}
