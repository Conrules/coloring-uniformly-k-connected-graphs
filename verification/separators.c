/* Filter graph6 records by exhaustive vertex separators, independently of
   the cut routine in uniform.py. Orders 5 through 12. Standard C99.
   Example: geng -q -d4 10 | ./separators > uniform10.g6
*/
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <inttypes.h>
#define N 12
typedef uint32_t mask;
static int index1[1<<N], size[1<<N], n, k;
static mask adj[N], full, high;

static int parse(const char *s) {
    n=(unsigned char)s[0]-63;
    if(n<5||n>N) return 0;
    full=(1u<<n)-1;
    memset(adj,0,sizeof(adj));
    int pos=0;
    for(int j=1;j<n;j++) for(int i=0;i<j;i++,pos++){
        int v=(unsigned char)s[1+pos/6]-63;
        if(v<0||v>=64) return 0;
        if(v & (32>>(pos%6))){
            adj[i] |= (1u<<j);
            adj[j] |= (1u<<i);
        }
    }
    k=n;
    high=0;
    for(int i=0;i<n;i++) if(size[adj[i]]<k) k=size[adj[i]];
    for(int i=0;i<n;i++) if(size[adj[i]]>k) high|=1u<<i;
    return 1;
}

static mask reach(mask start, mask allowed) {
    mask all=start;
    mask queue=start;
    while(queue){
        mask a=queue&-queue;
        queue-=a;
        mask fresh=(adj[index1[a]]&allowed)&~all;
        queue|=fresh;
        all|=fresh;
    }
    return all;
}

/* For high endpoints remove a possible direct edge, then delete at most
   k-(edge present) other vertices. A separator this small must exist. */
static int upper(int i,int j) {
    mask a=1u<<i, b=1u<<j;
    int direct=(adj[i]&b)!=0;
    mask common=adj[i]&adj[j];
    int r=k-direct-size[common];
    if (r<0) return 0;
    mask pot=full&~(a|b|common);
    adj[i]^=direct*b; adj[j]^=direct*a;
    int ok=0;
    for(mask d=pot;;d=(d-1)&pot){
        if(size[d]==r && !(reach(a,full&~(common|d))&b)){
            ok=1; break;
        }
        if(!d) break;
    }
    adj[i]^=direct*b; adj[j]^=direct*a;
    return ok;
}

static int uniform(void) {
    if(k<4) return 0;
    /* Menger's theorem gives the upper bound. For a non-edge between two
       high vertices n-2>k, so a smaller separator can always be padded. */
    for(mask y=high;y;y&=y-1){
        mask a=y&-y;
        for(mask z=y-a;z;z&=z-1)
            if(!upper(index1[a],index1[z&-z]))return 0;
    }
    /* Connectivity survives every deletion of k-1 vertices. */
    for(mask w=full;w;w--)
        if(size[w]==n+1-k && reach(w&-w,w)!=w) return 0;
    return 1;
}
int main(void) {
    char buf[1024];
    uint64_t total=0, accept=0;
    for(int a=0;a<N;a++)index1[1u<<a]=a;
    for(int m=1;m<(1<<N);m++)size[m]=1+size[m&(m-1)];
    while(fgets(buf,sizeof(buf),stdin)){
        buf[strcspn(buf,"\r\n")]=0;
        if(!*buf)continue;
        if(!parse(buf)){fprintf(stderr,"invalid record\n");return 2;}
        total++;
        if(uniform()){puts(buf);accept++;}
    }
    fprintf(stderr,"scanned %" PRIu64 "  uniform %" PRIu64 "\n", total, accept);
    return 0;
}
