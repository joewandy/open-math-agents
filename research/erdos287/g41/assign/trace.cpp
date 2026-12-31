// Fixed witness search for the supported marked cells. No price calculation.
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
using namespace std;
using ll=int64_t;
constexpr ll N=136000000,Z=8000000,theta=N/40;
constexpr ll THETA=2500,SHIFT=2499,EXT=1,bonus=0,IDEAL=3;
ll top[5],bot[5],digit[5];
#include "cover.hpp"
ofstream stream("/tmp/levels.bin",ios::binary);
void visit(int r,int j){
    if(j==r){
        ll b=price_level(r);
        for(int i=0;i<4;i++)stream.put(char((b>>(8*i))&255));
        return;
    }
    const int p=j<3?20:1;
    for(int i=0;i<p;i++){
        bot[j]=(digit[j]*p+i)*(N/68/p);
        top[j]=bot[j]+N/68/p;
        visit(r,j+1);
    }
}
int main(){
    int r;
    while(cin>>r){
        assert(r>=0 && r<=5);
        for(int i=r-1;i>=0;i--){
            cin>>digit[i];assert(cin && 4<=digit[i] && digit[i]<=16);
        }
        visit(r,0);
    }
    stream.close();assert(stream.good());
    cout<<"cells "<<calls<<" retained "<<better<<" omitted "<<calls-better<<"\n";
}
