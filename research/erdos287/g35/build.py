"""Assemble the pinned G23 integer price calculator with G35 packing."""
from pathlib import Path
import hashlib,json
g23=Path("/src/g23/weighted")
g35=Path("/src/g35")
def pinned(name,sha):
    raw=(g23/name).read_bytes()
    assert hashlib.sha256(raw).hexdigest()==sha
    return raw.decode("ascii")
cpp=pinned("levels.cpp","12e69d999c77dd44772bfc2f6c3dee8a88dcc539a832a5b7574369d622dd4538")
test=json.loads(pinned("w1900.json","c671dc5a417477952c29fd991447435c612fba68aa9cbaaf1d5081e74be92fa5"))
assert Path.cwd()==Path('/build')
cpp=cpp.replace("ll price_level(int r){","ll baseline(int r){")
cpp=cpp.replace("struct value", '#include "/src/g35/cover.hpp"\nstruct value')
cpp=cpp[:cpp.index('void generate(')] + """
int main(){
    n=68;q=4;m=20;R=5;step=100000*m;Z=q*step;N=n*step;
    theta=1900*N/100000;
    curves();
    cout<<P<<' '<<n<<' '<<q<<' '<<m<<' '<<R<<" 1900\\n";
    int r;
    while(cin>>r){
        assert(0<=r && r<=5);
        for(int i=r-1;i>=0;i--){
            ll digit;
            if(!(cin>>digit))return 1;
            assert(4<=digit && digit<=17);
            basep[i]=digit*step;
        }
        row(r);
    }
    cerr<<"cells "<<calls<<" improved "<<better<<'\\n';
}
"""
cpp='#include <fstream>\nstatic std::ofstream trace("/tmp/b.bin",std::ios::binary);\n'+cpp
assert cpp.count("auto p=local_price(r,price_level(r));")==1
cpp=cpp.replace("auto p=local_price(r,price_level(r));","""auto lev=price_level(r);
        for(int k=0;k<4;k++)trace.put(static_cast<char>((lev>>(8*k))&255));
        assert(trace.good());
        auto p=local_price(r,lev);""")
Path("cells.cpp").write_text(cpp)
with open("support","w") as f:
    print(0,file=f)
    for key in test[-1]:
        digits=key.split(',')
        print(len(digits),*digits,file=f)
Path("w1900.json").write_text(json.dumps(test))
