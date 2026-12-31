// Assignment search using G35 individual and joint capacities.
constexpr int Rmax=5;
ll calls=0,better=0;
ll price_level(int r){
    ++calls;
    ll old=0;
    const ll eta=SHIFT*N/100000;
    assert(r<=Rmax && 100000*theta==THETA*N);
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
    const ll A=N-4*theta-N/5000+N*bonus/100000, B=A+N;
    for(int num:{0,100,200,292,300,400,500,750,1000,1250,1500,1750,2000,2170,2500,3000,3500,4000,4500,5000,6000,7000,8000,9000,10000,11000,12000}){
        ll b=min(57450*N/100000,(4*A+N)/8-N/2500)-N*num/100000;
        if(b<=old || high[all]+Z>b)break;
        ll u=(B-2*b)/3;
        ll slack=u+A-2*b;
        if(IDEAL==3 && slack+2*eta<Z)continue;
        if(IDEAL==1)return b;
        if(slack<0)continue;
        // All intervals are closed and have integer endpoints. Starting at W=0,
        // compute the right endpoint of the covered component.
        ll to=N*6498/100000-theta;
        while(to<N*33334/100000-theta){
            ll next=to;
            for(int s=0;s<=all;s++){
                if(high[s]>to+eta)continue;
                ll right=b-high[all-s];
                if(right<=next)continue;
                const int j=all-s;
                for(int d=j;;d=(d-1)&j){
                    if(high[d]<=u){
                        // d marks occur at least once, e marks occur twice in D.
                        int e=EXT?d:0;
                        for(;;e=(e-1)&d){
                            if(high[d]+high[e]<=u){
                                int f=j-d,f1=j-e;
                                ll h=min(right,(A-high[f]-high[f1])/2);
                                if(h>next && h>=high[s]){
                                    if(IDEAL==2 || slack+2*eta>=Z || u-low[d]-low[e]<=slack ||
                                       A-low[f]-low[f1]-slack<=2*(to+eta)){
                                        next=h;
                                    }else if(slack+low[s]>=high[s])next=max(next,min(h,slack+low[s]));
                                }
                            }
                            if(!e)break;
                        }
                    }
                    if(!d || next==right)break;
                }
            }
            if(next==to)break;
            to=next;
        }
        if(to>=N*33334/100000-theta){++better;return b;}
    }
    return old;
}
