// Integer replay for the constant-capacitance paths. Compile with -ftrapv.
#include <algorithm>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>

static void poll_stop(){
    if(const char *path=std::getenv("REPLAY_STOP_FILE")){
        if(std::ifstream(path).good())throw std::runtime_error("stop file");
    }
}
using namespace std;
using Z=long long;
using Big=__int128;
constexpr Z S=1000000000000LL, T=100000000000000000LL;
constexpr Z low=32*S/100, high=38*S/100;
void check(bool ok,const char *msg){if(!ok)throw runtime_error(msg);}
Z floorq(Big a,Z b){
    check(b>0,"denominator");
    Big q=a<0?-((-a+b-1)/b):a/b;
    check(-8*Big(T)<=q && q<=8*Big(T),"overflow");
    return Z(q);
}
Z ceilq(Big a,Z b){return -floorq(-a,b);}
struct Curve{
    Z a[3]{};
    Z& operator[](int i){return a[i];}
    Z delta(){return abs(a[2]-a[0]);}
    Z bend(){return abs(a[2]+a[0]-2*a[1]);}
};
struct Band{Curve lo,hi;};
struct Bound{Z a,b;}; // two upper endpoints, scale T
struct Cell{
    Z amin,amax,bmin,bmax;
    int drive;
    Big maximum(Z l,Z h,Z x,int sign){
        // sum of four weights times positive parts of (v-r) or (r-v), squared
        Z a=sign*(S-x)<0?amax:amin,b=sign*x<0?bmin:bmax;
        Z r[]={a,a+S-x,S-b,S-b-x};
        int k=drive*sign,m=(98-drive)*sign;
        int weight[]={k,-k,-m,m};
        auto at=[&](Z v){
            Big y=0;
            for(int i=0;i<4;i++){
                Z p=i<2?v-r[i]:r[i]-v;
                if(p>0)y+=Big(weight[i])*p*p;
            }
            return y;
        };
        if(x>=0 && x<=S)return at(sign>0?h:l);
        // Enumerate all active sets, with ties allowed on either side.
        Big ans=max(at(l),at(h));
        for(Z v:r)if(l<v && v<h)ans=max(ans,at(v));
        for(int mask=0;mask<16;mask++){
            Z A=0,B=0,L=l,H=h;
            Big C=0;
            for(int i=0;i<4;i++){
                bool on=mask&(1<<i);
                if(on==(i<2))L=max(L,r[i]);else H=min(H,r[i]);
                if(on){A+=weight[i];B+=weight[i]*r[i];C+=Big(weight[i])*r[i]*r[i];}
            }
            if(A<0 && L<=H && A*H<=B && B<=A*L){
                Big z=Big(B)*B;
                ans=max(ans,C+(z-A-1)/(-A));
            }
        }
        return ans;
    }
    Bound bound(Band g,Band d,int sign){
        Curve x=sign==1?d.lo:d.hi;
        Z u=0,v=0,w=0,y=0;
        for(Curve t:{g.lo,g.hi}){
            u=max(u,t.delta());v=max(v,t.bend());
            for(int i=0;i<3;i++){
                check(g.lo[i]<=g.hi[i] && d.lo[i]<=d.hi[i] &&
                      -low<=t[i] && t[i]<=S+low && -low<=x[i] && x[i]<=S+low,"domain");
                t[i]+=x[i];
            }
            w=max(w,t.delta());y=max(y,t.bend());
        }
        Big pad=98*(3*Big(S)*(v+y)+Big(u)*u+Big(w)*w);
        auto end=[&](int i){
            Big top=4*maximum(g.lo[i],g.hi[i],x[i],sign)+pad;
            return ceilq(top,400*(S/(T/S)));
        };
        return {end(0),end(2)};
    }
};
struct Row{
    Z num[8]{},den,feed;
};
struct Path {
    int c,m;
    Z p[9]={1,100};
    Cell cells[8];
    Row rows[16];
    Path(int link,int steps,string mask):c(link),m(steps){
        // p[k] = k-by-k determinant of 100 M.
        for(int i=2;i<=8;i++)p[i]=100*p[i-1]-c*c*p[i-2];
        for(int i=0;i<8;i++){
            string t=mask.substr(2*i,2);
            Cell b{low,high,low,high,i%2?42:56};
            if(t=="L*")b.amax=35*S/100;
            else if(t=="H*")b.amin=35*S/100;
            else if(t!="**"){
                check(t.size()==2 && t.find_first_not_of("+-")==string::npos,"mask");
                b.amin=b.amax=t[0]=='-'?low:high;
                b.bmin=b.bmax=t[1]=='-'?low:high;
            }
            cells[i]=b;
            Row &a=rows[i],&y=rows[8+i];
            a.den=p[8];y.den=p[8-i];y.feed=0;
            for(int j=0;j<8;j++){
                Z v=100;
                for(int k=0;k<abs(j-i);k++)v*=-c;
                a.num[j]=v*p[min(i,j)]*p[7-max(i,j)];
                if(j>=i)y.num[j]=v*p[7-j];
            }
            a.feed=-c*a.num[0];
            for(int j=0;j<8;j++){
                Big z=100*Big(a.num[j])+c*Big((j?a.num[j-1]:0)+(j<7?a.num[j+1]:0));
                check(z==(j==i?100*Big(a.den):0),"inverse");
                Big b=100*Big(y.num[j])+c*Big((j?y.num[j-1]:0)+(j<7?y.num[j+1]:0));
                Big goal=(j==i?100*Big(y.den):0)+(j==i-1?100*Big(c)*p[7-i]:0);
                check(b==goal,"strip row");
            }
            if(i==0){
                check(c*Big(y.num[0])==100*Big(c)*p[7],"input cancellation");
            }
        }
    }
    void face(int j,int sign,Band *obs,Bound base[][2],bool ramp,bool pairs,bool use=true){
        int i=j%8;
        bool strip=j>=8;
        Band v[9];copy(obs,obs+9,v);
        auto sel=[&](Band &b)->Curve&{return sign>0?b.hi:b.lo;};
        Curve f=sel(obs[j+1]);
        if(!strip)v[i+1]={f,f};
        if(use && pairs && (strip || i)){
            Z r=c*p[7-i],q=p[8-i];
            Band &box=v[i+int(strip)];
            bool upper=strip?(sign<0):(sign>0);
            Curve &old=upper?box.hi:box.lo,alt;
            bool valid=true;
            for(int k=0;k<3;k++){
                Big x=strip?Big(q)*f[k]-Big(r)*sel(v[i])[k]:
                             Big(q)*(sel(obs[9+i])[k]-f[k]);
                Z h=strip?q:r;
                alt[k]=upper?max(box.lo[k],ceilq(x,h)):min(box.hi[k],floorq(x,h));
                valid=valid && -low<=alt[k] && alt[k]<=S+low;
            }
            if(valid)old=alt;
        }
        Row &a=rows[j];
        Big feed=ramp?Big(a.feed)*sign*(T/1000):0;
        Big left=feed,right=feed;
        for(int k=0;k<8;k++)if(a.num[k]){
            int s=a.num[k]>0?sign:-sign;
            Bound t=k>=i-1 && k<=i+1?cells[k].bound(v[k],v[k+1],s):base[k][s==1];
            Z w=abs(a.num[k]);
            left+=Big(w)*t.a;right+=Big(w)*t.b;
        }
        Big scale=Big(2*m*sign)*(T/S)*a.den;
        if(left>=scale*(f[1]-f[0]) || right>=scale*(f[2]-f[1])){
            if(use && pairs)return face(j,sign,obs,base,ramp,pairs,false);
            cerr<<"face "<<j<<" sign "<<sign<<"\n";
            throw runtime_error("slope");
        }
    }
};
struct Run { const char *id; int link,m,count; const char *point; int begin,end; };
const Run runs[]={
    {"fine",10,80,16,"",3512,4341},
    {"fast",10,100,8,"--",4454,4456},
    {"slow",10,100,8,"++",5271,5272},
    {"naiveF",10,40,8,"-+",1786,1788},
    {"naiveS",10,40,8,"+-",2101,2103},
    {"stressF",18,100,8,"--",4792,4793},
    {"stressS",18,100,8,"++",5693,5695},
    {"cell1",18,40,16,"LL",1848,2504},
    {"cell2",18,40,16,"LH",1868,2542},
    {"cell3",18,40,16,"HL",1865,2530},
    {"cell4",18,40,16,"HHL",1891,2486},
    {"cell5",18,40,16,"HHH",1910,2519}
};
int step;
void verify(Run a){
    string label=a.point,mask;
    for(int i=0;i<8;i++)
        mask+=a.count==8?label:(i<int(label.size())?label.substr(i,1)+"*":"**");
    int m=a.m;
    check(S%(20*m)==0,"input grid");
    Path path(a.link,m,mask);
    Z diff[5][64]{};
    Band v[17];
    int early=-1,late=-1;
    for(step=0;step<a.end;step++){
        if(step%64==0)poll_stop();
        Curve input;
        for(int i=0;i<3;i++)input[i]=min(S,(2*step+i)*(S/(20*m)));
        v[0]={input,input};
        int k=0;
        for(int j=1;j<=a.count;j++){
            for(Curve *r:{&v[j].lo,&v[j].hi}){
                (*r)[0]=(*r)[2];
                for(int i=1;i<=2;i++,k++){
                    Z x;check(bool(cin>>x),"short file");
                    for(auto &d:diff)x=d[k]+=x;
                    check(-2*S<x && x<2*S,"control"); (*r)[i]=x;
                }
            }
            for(int i=0;i<3;i++)check(v[j].lo[i]<=v[j].hi[i],"order");
        }
        Bound base[8][2];
        for(int i=0;i<8;i++)for(int s:{-1,1})base[i][s==1]=path.cells[i].bound(v[i],v[i+1],s);
        for(int j=0;j<a.count;j++)for(int s:{-1,1})path.face(j,s,v,base,step<10*m,a.count==16);
        if(early<0)for(Z x:v[8].hi.a)if(x>=S/2)early=step;
        if(late<0 && v[8].lo[2]>S/2)late=step+1;
    }
    check(early==a.begin && late==a.end,"passage");
    cout<<a.id<<" "<<early<<" "<<late<<" / "<<m<<" minus 5 ps\n"<<flush;
}
int main(int argc,char **argv){
    try{
        ios::sync_with_stdio(false);cin.tie(nullptr);
        check(argc<=2,"usage: check [case]");
        // Each closed low/high half-box for the first three drivers
        // must be contained in a single certified cell for the entire run.
        for(int bits=0;bits<8;bits++){
            bool found=false;
            for(auto a:runs)if(a.link==18 && a.count==16){
                bool match=true;
                string word=a.point;
                check(word.size()<=3,"driver split");
                for(int i=0;i<int(word.size());i++)
                    match=match && word[i]==((bits>>i&1)?'H':'L');
                found=found || match;
            }
            check(found,"missing cell");
        }
        int count=0;
        for(auto a:runs)if(argc==1||string(argv[1])==a.id){verify(a);++count;}
        cin>>ws;check(count>0 && cin.eof() && !cin.bad(),"extra data or case name");
    }catch(exception& e){cerr<<"Rejected on step "<<step<<": "<<e.what()<<"\n";return 1;}
}

