// Integer enclosures for the two linear-sieve prices of a marked profile.
// A row is emitted for every nondecreasing tuple of bins in scope.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <string>
#include <utility>
#include <vector>
using namespace std;
using wide=__int128_t;
using ll=int64_t;
constexpr ll P=100'000'000'000'000LL;
constexpr int Q=200000;
constexpr int K=7;
int n,q,m,R;
ll N,step,Z;
// Cell endpoints and widths are stored in 1/N, N=100000*n*m units.
array<ll,K> basep,bot,top;
vector<ll> hi,lo;
ll up(wide x,ll y) {
    assert(y>0 && x>=0 && x<(wide(1)<<125));
    wide z=(x+y-1)/y;
    assert(z<(wide(1)<<62)); return ll(z);
}

void curves() {
    int k=int((5*N*Q)/(8*Z))+20;
    hi.assign(k+1,2*P);
    lo.assign(k+1,0);
    auto u=hi, d=lo;
    for(int i=2*Q;i<k;i++){
        int j=i-Q;
        lo[i+1]=lo[i]+u[j]/(j+1);
        d[i+1]=d[i]+up(hi[j+1],j);
        if(i>=3*Q){
            u[i+1]=u[i]+lo[j]/(j+1);
            hi[i+1]=hi[i]+up(d[j+1],j);
        }
    }
}
// log((a+w)/a) from a series in w/(2a+w).
pair<ll,ll> logprice(ll a,ll w){
    assert(a>=3*w);
    ll y=2*a+w,t=P,x=0;
    for(int i=1;i<=19;i+=2){
        t=wide(t)*w/y;
        x+=t/i;
        t=wide(t)*w/y;
    }
    return {2*x,2*x+60};
}

ll theta;
ll price_level(int r){
    auto bot=::bot, top=::top;
    for(int j=1;j<r;++j){
        for(int i=j;i>0;--i){
            if(bot[i]>bot[i-1])swap(bot[i],bot[i-1]);
            if(top[i]>top[i-1])swap(top[i],top[i-1]);
        }
    }
    ll need=0,last=0;
    for(int i=0;i<r;i++){
        need=max(need,last+2*top[i]);
        last+=top[i];
    }
    const ll A=N-4*theta-N/2500, B=A+N, E=B-(7*theta+15)/16;
    const ll cap=min(A-(N+2)/3,662*N/1000-(16*theta+4)/5);
    if(need>cap)return 0;
    // With no marks, all slots are short and the second test applies.
    ll best=0;
    for(int mask=0;mask<(1<<r);mask++){
        ll lo=0,hi=0,remain=0,R=0;
        for(int i=0;i<r;i++){
            if(mask&(1<<i)){
                lo+=bot[i];hi+=top[i];
            }else{
                R=max(R,remain+2*top[i]);remain+=top[i];
            }
        }
        if(R+hi>cap)continue;
        // u >= hi from the ordinary and the exceptional bound.
        ll v0=min({cap,(B-3*hi)/2,(256*E-551*hi)/624});
        // d >= 2v-A. Pack all remaining slots in two bins.
        ll v=min(v0,(A+lo)/2);
        if(v>best && v>=R+hi)best=v;
        // u >= 2v-A+Z, two other bins for the residual marks.
        v=min({v0,A-R,(B+3*(A-Z))/8,(256*E+551*(A-Z))/1726});
        if(v>best && v>=R+hi)best=v;
    }
    if(best>=need && best>=N*45/100)return best;
    return 0;
}
struct value { ll low,high; };
const ll INF=1'000*P;
array<ll,K> widths;

value local_price(int r,ll v){
    if(!v)return {0,INF};
    ll x=0,y=0,V=0;
    for(int i=0;i<r;++i){
        x+=bot[i]; y+=top[i];
        V+=widths[i]*widths[i];
    }
    assert(v-y>=Z);
    ll idx=Q*(2*v-x-y)/(2*Z);
    assert(idx>=Q && idx<ll(hi.size()));
    // A uniform sum has variance V/(12 Z^2). Curvature penalties at its mean.
    ll du=(v-y>=2*Z)?1:4, dl=(v-y>=3*Z)?1:2;
    ll e=up(wide(P)*V,24*Z*Z);
    ll lower=ll(wide(lo[idx])*Q/idx);
    return {max<ll>(0,lower-dl*e),up(wide(hi[idx])*Q,idx)+du*e};
}

array<vector<ll>,K> cl,ch;
ll weight(ll lo1,ll hi1,bool upper){
    return upper ? up(wide(lo1)*hi1,P) : ll(wide(lo1)*hi1/P);
}
ll sumL,sumH;
bool failed;
int split;
void price(int r,int pos,ll l,ll u){
    if(pos<split){
        for(int j=0;j<m;j++){
            bot[pos]=basep[pos]+100000*j;
            top[pos]=bot[pos]+100000;
            price(r,pos+1,weight(l,cl[pos][j],false),weight(u,ch[pos][j],true));
        }
    }else{
        auto p=local_price(r,price_level(r));
        sumL+=weight(l,p.low,false);
        if(p.high==INF) failed=true;
        else sumH+=weight(u,p.high,true);
        assert(sumH<20*P && sumL<20*P);
    }
}
void row(int r){
    split=min(3,r);
    for(int i=0;i<r;i++){
        widths[i]=i<split?100000:step;
        if(i>=split){
            bot[i]=basep[i]; top[i]=basep[i]+step;
        }else{
            auto d=logprice(basep[i],step); assert(d.first>0);
            cl[i].clear(); ch[i].clear();
            for(int j=0;j<m;j++){
                auto t=logprice(basep[i]+100000*j,100000);
                cl[i].push_back(wide(P)*t.first/d.second);
                ch[i].push_back(up(wide(P)*t.second,d.first));
            }
        }
    }
    failed=false;
    sumL=sumH=0;
    price(r,0,P,P);
    cout<<sumL<<' '<<(failed?-1:sumH);
    for(int i=r-1;i>=0;--i)cout<<' '<<basep[i]/step;
    cout<<'\n';
}

void generate(int r,int last,ll left){
    row(r);
    if(r==R)return;
    for(int j=q;j<=last && 2*j*step<=left;j++){
        basep[r]=j*step;
        generate(r+1,j,left-j*step);
    }
}

int main(int argc,char**argv){
    assert(argc==6);
    n=stoi(argv[1]);q=stoi(argv[2]);m=stoi(argv[3]);R=stoi(argv[4]);
    assert(n>=20 && n<=160 && q>=3 && q*6<=n && m>=1 && m<=256 && R<=K && R>=1);
    step=100000*m; Z=q*step; N=n*step;
    assert(n<=110 && m<=40 && q<=8);
    theta=stoi(argv[5])*N/100000;
    assert(theta>=N/100 && theta<=3*N/100);
    curves();
    cout<<P<<' '<<n<<' '<<q<<' '<<m<<' '<<R<<' '<<argv[5]<<'\n';
    generate(0,n,5*N/8);
}
