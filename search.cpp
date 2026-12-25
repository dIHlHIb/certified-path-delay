// Diagnostic numerical search. Physical node charges, explicit midpoint,
// and a fixed-point voltage recovery. No checker code or transcapacitances.
#include <array>
#include <algorithm>
#include <cmath>
#include <iomanip>
#include <iostream>
#include <random>
#include <stdexcept>
#include <string>
#include <vector>
using namespace std;
using State=array<double,13>;
constexpr int IN=10, LO=11, HI=12, grid=20000;
double lookup[5*grid+1];
void fillTable(){
    for(int i=-3*grid;i<=2*grid;i++){
        double a=0,b=60,v=40.*i/grid;
        for(int j=0;j<80;j++){
            double q=(a+b)*.5;
            if(log(q)+2*q>v)b=q;else a=q;
        }
        lookup[i+3*grid]=(a+b)*.5;
    }
}
double q(double x){
    if(!(x>=-3 && x<2))throw runtime_error("lookup range");
    double t=(x+3)*grid;
    // A value just below 2 can round to the last knot during scaling.
    int i=min(int(t),5*grid-1);
    return lookup[i]+(t-i)*(lookup[i+1]-lookup[i]);
}
struct FET{int d,g,s;bool p;};
struct Net{
    vector<FET> dev;
    int nodes;
    State diag{};
    array<double,20> theta{};
    Net(bool mix):nodes(mix?10:8){
        // Build an ordinary physical net, including rails and tied gates.
        for(int i=0;i<8;i++){
            int g=i?i-1:IN;
            if(mix && i==1){ // NAND with second input at supply
                dev.push_back({1,0,HI,true});dev.push_back({1,0,8,false});
                dev.push_back({8,HI,LO,false});dev.push_back({1,HI,HI,true});
            }else if(mix && i==2){ // NOR with second input grounded
                dev.push_back({2,1,LO,false});dev.push_back({2,1,9,true});
                dev.push_back({9,LO,HI,true});dev.push_back({2,LO,LO,false});
            }else{
                FET a{i,g,LO,false},b{i,g,HI,true};
                if(i%2)swap(a,b);
                dev.push_back(a);dev.push_back(b);
            }
        }
        for(int i=0;i<nodes;i++)diag[i]=i<8?1.:.25;
        for(auto t:dev){diag[t.d]+=.085;diag[t.s]+=.085;diag[t.g]+=.11;}
    }
    // fC = .06*.025 times normalized charge. Use the unexpanded cubic.
    static double terminal(double x,double y){
        return -.0015*((4./15)*(2*x*x*x+4*x*x*y+6*x*y*y+3*y*y*y)/((x+y)*(x+y))-.5);
    }
    template<bool charges> State evaluate(const State &v)const{
        State out{};
        if(charges)for(int k=0;k<nodes;k++)out[k]=(k<8?1.:.25)*v[k];
        int k=0;
        for(auto a:dev){
            double r=a.p?1.:0.,sign=a.p?-1.:1.;
            double g=sign*(v[a.g]-r),d=sign*(v[a.d]-r),s=sign*(v[a.s]-r);
            double vp=g-theta[k++]+.06*(d+s),u=q(vp-s),w=q(vp-d);
            if(charges){
                double dq=terminal(u+.5,w+.5)+.04*(d-g);
                double sq=terminal(w+.5,u+.5)+.04*(s-g);
                out[a.d]+=sign*(dq+.08*(sqrt(1+d)-1));
                out[a.s]+=sign*(sq+.08*(sqrt(1+s)-1));
                out[a.g]-=sign*(dq+sq);
            }else{
                double amp=sign*(a.p?.42:.56)*.0025*(u-w)*(1+u+w);
                out[a.d]-=amp;out[a.s]+=amp;
            }
        }
        return out;
    }
    void recover(State &v,const State &target,double t,double tol)const{
        v[IN]=min(t/10,1.);
        for(int j=0;j<32;j++){
            State a=evaluate<true>(v);
            double norm=0;
            for(int i=0;i<nodes;i++){
                double e=(target[i]-a[i])/diag[i];
                norm=max(norm,abs(e));v[i]+=e;
            }
            if(norm<tol)return;
        }
        throw runtime_error("recovery");
    }
    double delay(int m)const{
        State v{1,0,1,0,1,0,1,0,0,1,0,0,1},a=evaluate<true>(v);
        double dt=1./m,tol=m>10?1.e-11:1.e-7;
        for(int j=0;j<80*m;j++){
            State b=a,f=evaluate<false>(v);
            for(int k=0;k<nodes;k++)b[k]+=.5*dt*f[k];
            double prev=v[7];
            recover(v,b,(j+.5)*dt,tol);
            f=evaluate<false>(v);
            for(int k=0;k<nodes;k++)a[k]+=dt*f[k];
            recover(v,a,(j+1)*dt,tol);
            if(v[7]>=.5)return (j+(.5-prev)/(v[7]-prev))*dt-5;
        }
        throw runtime_error("no crossing");
    }
};
void search(bool mix){
    mt19937_64 rng(8013+mix);
    Net net(mix);
    int n=net.dev.size();
    string seeds[2]={mix?"-+-+---+---+-+-+-+-+":"-+-+-+-+-+-+-+-+",
                     mix?"+++-+++-+++-+-+-+-+-":"+++-+-+-+-+-+-+-"};
    double l=mix?48.09:48.56,h=mix?68.71:65.88;
    double best[2]={1.e6,-1.e6};
    array<double,20> winner[2]{};
    auto trial=[&](int){
        double d=net.delay(5);
        if(!(d>=l && d<=h)){
            cerr<<"possible escape "<<d<<" refined "<<net.delay(100)<<"\n";
            for(int k=0;k<n;k++)cerr<<net.theta[k]<<" ";
            throw runtime_error("investigate candidate");
        }
        for(int i=0;i<2;i++)if(i?d>best[i]:d<best[i]){
            best[i]=d;winner[i]=net.theta;
        }
    };
    // Named corners and all one-bit changes, interior and other corners,
    // then biased local modifications of the most extreme points so far.
    int count=0;
    for(string seed:seeds)for(int j=-1;j<n;j++){
        for(int k=0;k<n;k++)net.theta[k]=((seed.at(k)=='+')!=(j==k))?.38:.32;
        trial(count++);
    }
    for(int j=0;j<2048;j++){
        for(int k=0;k<n;k++){
            double t=(rng()>>11)*0x1p-53;
            if(j<768)net.theta[k]=.32+.06*t;
            else if(j<1536)net.theta[k]=t>.5?.38:.32;
            else{
                double old=winner[j%2][k];
                net.theta[k]=(rng()%5)?old:clamp(old+.04*(2*t-1),.32,.38);
            }
        }
        trial(count++);
    }
    cout<<(mix?"INRIIIII":"IIIIIIII")<<" "<<count<<" trials\n";
    for(int i=0;i<2;i++){
        net.theta=winner[i];
        cout<<(i?"max":"min")<<" at 5, 25, 100 steps/ps: "<<best[i]<<" "
            <<net.delay(25)<<" "<<net.delay(100)<<"\n";
    }
}
#ifndef MODEL_TEST
int main(){
    cout<<setprecision(10);fillTable();
    search(false);search(true);
}
#endif
