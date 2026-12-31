// Common unit 1/N. Keep the weighted G23 fallback. The new test covers
// the entire continuum of first capacities by intervals of assignments.
constexpr int Rmax=5;
ll calls=0,better=0;
ll price_level(int r){
    ++calls;
    ll old=baseline(r);
    assert(r<=Rmax && 100000*theta==1900*N);
    if(r<=1)return old;
    ll low[1<<Rmax]={}, high[1<<Rmax]={};
    int all=(1<<r)-1;
    for(int i=1;i<=all;i++){
        int j=__builtin_ctz(i);
        low[i]=low[i&(i-1)]+bot[j];
        high[i]=high[i&(i-1)]+top[j];
    }
    // A two-bin placement of the marks for Type I.
    bool split_ok=false;
    for(int i=0;i<=all;i++)
        if(high[i]<=185*N/1000 && high[all-i]<=405*N/1000){
            split_ok=true;break;
        }
    if(!split_ok)return old;
    const ll A=N-4*theta-N/2500, B=A+N, E=B-(7*theta+15)/16;
    for(int num:{578,572,566,560,555,550,545,540,535,530,520,510,500,490,480}){
        ll b=N*num/1000;
        if(b<=old || high[all]+Z>b)break;
        ll u=min((B-2*b)/3,(256*E-624*b)/551);
        ll slack=u+A-2*b;
        if(slack<0)continue;
        // All intervals are closed and have integer endpoints. Starting at W=0,
        // compute the right endpoint of the covered component.
        ll to=0;
        while(3*to<N){
            ll next=to;
            for(int s=0;s<=all;s++){
                if(high[s]>to)continue;
                ll right=b-high[all-s];
                if(right<=next)continue;
                for(int d=all-s;;d=(d-1)&(all-s)){
                    if(high[d]<=u){
                        int f=all-s-d;
                        ll h=min(right,A-b-high[f]);
                        if(h>next){
                            if(slack>=Z || u-low[d]<=slack ||
                               A-b-low[f]-slack<=to){
                                next=h;
                            }else next=max(next,min(h,slack+low[s]));
                        }
                    }
                    if(!d)break;
                }
            }
            if(next==to)break;
            to=next;
        }
        if(3*to>=N){++better;return b;}
    }
    return old;
}
