// Proof checker for both charge-based paths. Compile with signed overflow traps.
#include <algorithm>
#include <cmath>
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
using Z = long long;
using Wide = __int128;
constexpr Z S=100000000000000LL, G=20000, step=S/G;
constexpr int N=10;
int row=0;
void need(bool ok,const char *what){if(!ok) throw runtime_error(what);}
Z down(Wide a,Z b){
    need(b>0,"denominator");
    Wide q=a>=0?a/b:-((-a+b-1)/b);
    need(q>=-8000000000000000000LL && q<=8000000000000000000LL,"range");
    return Z(q);
}
Z up(Wide a,Z b){return -down(-a,b);}
struct R {
    Z l,h;
    R(Z a=0):l(a),h(a){}
    R(Z a,Z b):l(a),h(b){need(l<=h,"empty interval");}
};
R operator-(R a){return {-a.h,-a.l};}
R operator+(R a,R b){return {a.l+b.l,a.h+b.h};}
R operator-(R a,R b){return a+(-b);}
R hull(R a,R b){return {min(a.l,b.l),max(a.h,b.h)};}
bool zero(R a){return a.l==0 && a.h==0;}
R operator*(R a,R b){
    if(zero(a)||zero(b))return {};
    Wide ll=Wide(a.l)*b.l, lh=Wide(a.l)*b.h, hl=Wide(a.h)*b.l, hh=Wide(a.h)*b.h;
    return {down(min(min(ll,lh),min(hl,hh)),S),up(max(max(ll,lh),max(hl,hh)),S)};
}
R operator/(R x,R y){
    need(y.l>0,"nonpositive divisor");
    return {down(Wide(S)*x.l,x.l<0?y.l:y.h),up(Wide(S)*x.h,x.h<0?y.h:y.l)};
}
R root(Z a){
    need(a>0,"junction domain");
    Wide target=Wide(S)*a;
    double guess=sqrt(double(target));
    need(guess>0 && guess<4*S,"root proposal");
    Z r=Z(guess);
    while(Wide(r)*r>target)--r;
    while(Wide(r+1)*(r+1)<=target)++r;
    return {r,r+1};
}

// A separate fixed-point scale for checking log(candidate).
// For 1 <= a/b <= 2 evaluate 2 atanh((a-b)/(a+b)).
constexpr Z L=100000000000000000LL;
R small_log(Z a,Z b){
    need(b<=a && a<=2*b,"log reduction");
    Z v=down(Wide(a-b)*L,a+b), w=v+1;
    Z low=0,high=0, p=v,q=w;
    for(int n=1;n<=39;n+=2){
        low+=p/n; high+=up(q,n);
        p=down(down(Wide(p)*v,L)*Wide(v),L);
        q=up(up(Wide(q)*w,L)*Wide(w),L);
    }
    return {2*low,2*high+1}; // tail < 1/L
}
R residual(Z a,Z x){
    need(a>0 && a<50*S,"log input");
    static const R two=small_log(2,1);
    Z b=S, m=a;
    R sum(2*a*(L/S)-40*x*(L/S));
    while(m<b){m*=2;sum=sum-two;}
    while(m>2*b){b*=2;sum=sum+two;}
    return sum+small_log(m,b);
}
struct Sample { R q,h; };
Sample table[3*G+1];
void build(){
    for(Z i=-G;i<=2*G;++i){
        Z x=i*step;
        // A suggestion only. The two inequalities authorize use of the bracket.
        double v=40.*i/G, z=v<0?v:log(1+v/2);
        for(int it=0;it<12;++it) z-=(z+2*exp(z)-v)/(1+2*exp(z));
        double hint=exp(z)*S;
        need(hint>=0 && hint<45*S,"bad proposal");
        Z a=max<Z>(0,Z(hint)-100), b=Z(hint)+101;
        need((!a || residual(a,x).h<=0) && residual(b,x).l>=0,"implicit root");
        R q(a,b);
        table[i+G]={q,(q*(q+S))*(S/400)};
    }
}
Z minArg=2*S,maxArg=-2*S,minDiff=S,maxDiff=0,minPivot=2*S;
int indexOf(Z x){
    minArg=min(minArg,x); maxArg=max(maxArg,x);
    need(x<=2*S,"table domain");
    return x< -S?-1:int((x+S)/step);
}
// q is convex, with q'' = 1600q/(1+2q)^3 < 120.
R qpoint(Z x){
    int i=indexOf(x);
    if(i<0)return {0,table[0].q.h};
    if(i==3*G)return table[i].q;
    Z f=(x+S)%step;
    R a=table[i].q,b=table[i+1].q;
    return {max<Z>(0,down(Wide(step-f)*a.l+Wide(f)*b.l,step)-up(15*S,G*G)),
            up(Wide(step-f)*a.h+Wide(f)*b.h,step)};
}
R qrange(R a){return {qpoint(a.l).l,qpoint(a.h).h};}
R H(Z x){
    int i=indexOf(x);
    if(i<0)return {0,table[0].h.h};
    if(i==3*G)return table[i].h;
    Z f=(x+S)%step;
    R a=table[i].h,b=table[i+1].h;
    return {down(Wide(step-f)*a.l+Wide(f)*b.l,step)-up(S,4*G*G),
            up(Wide(step-f)*a.h+Wide(f)*b.h,step)};
}
constexpr Z alpha=6*S/100, drainShare=S-alpha, overlap=S/25;
// Here the intrinsic capacitance and DIBL coefficient happen to
// have the same numerical value, in their respective units.
constexpr Z intrinsic=6*S/100;
R channel(R g,R d,R s,R threshold,Z k){
    auto extreme=[&](Z D,Z A,bool high){
        R gate=g-threshold;
        Z w=(high==(D>=A))?gate.h:gate.l;
        R P=R(w)+R(alpha)*R(D+A);
        // Both H terms receive the true common P.
        return R(k)*(H(high?P.h-A:P.l-A)-H(high?P.l-D:P.h-D));
    };
    return {extreme(d.l,s.h,false).l,extreme(d.h,s.l,true).h};
}
// Partials of W and the sum (X first, Y second).
R partial(R t,int kind){
    auto one=[&](R u)->R{
        R square=u*u, cube=square*u;
        if(kind==0)return R(4*S)*(2*S-R(4*S)*square+R(2*S)*cube)/(15*S);
        if(kind==1)return R(4*S)*(R(8*S)*u-R(7*S)*square+R(2*S)*cube)/(15*S);
        return R(4*S)*(S-square)/(3*S);
    };
    return hull(one(t.l),one(t.h));
}
R frac(R y,R x){ // y/(x+y)
    return {(R(y.l)/(y.l+x.h)).l,(R(y.h)/(y.h+x.l)).h};
}
R junction(R v){
    minDiff=min(minDiff,v.l);maxDiff=max(maxDiff,v.h);
    return R(overlap)/R(root(S+v.l).l,root(S+v.h).h);
}
struct Local { R a[3][3]; }; // D,S,G in bulk-relative polarity
Local jac(R gate,R d,R s,R T){
    R h=gate-T;
    R qs=qrange(h+R(alpha)*d-R(drainShare)*s), qd=qrange(h+R(alpha)*s-R(drainShare)*d);
    R X=qs+S/2,Y=qd+S/2;
    R t=frac(Y,X),u=frac(X,Y);
    R dx=R(intrinsic/2)*frac(qs,S/2), dy=R(intrinsic/2)*frac(qd,S/2);
    Local M;
    for(int r=0;r<3;++r){
        R a=dx*(r==1?partial(u,1):partial(t,r));
        R b=dy*(r==0?partial(t,1):partial(u,r==1?0:2));
        if(r<2){a=-a;b=-b;}
        M.a[r][0]=alpha*a-drainShare*b;
        M.a[r][1]=alpha*b-drainShare*a;
        M.a[r][2]=a+b;
    }
    for(int i=0;i<2;i++){
        M.a[i][i]=M.a[i][i]+overlap+junction(i?s:d);
        M.a[i][2]=M.a[i][2]-overlap;
        M.a[2][i]=M.a[2][i]-overlap;
        M.a[2][2]=M.a[2][2]+overlap;
    }
    return M;
}

// Unknowns are signed progress variables. Node n is the input, -1 a tie.
using Box=R[2*N];
struct Branch {
    int d=0,s=0;
    R value; // injection at d, withdrawal at s
};
struct Stage {
    Local blocks[4];
    int contacts[4][3]{}, count=0;
    Branch b[3];
    int currents=0;
};
int n;
R theta[20];
constexpr Z W=7*S/100;
Stage stage(int i,const Box& v){
    int g=i==0?n:i-1, z=(n==10 && (i==1 || i==2))?i+7:-1;
    R x=v[i], y=v[g], a=z<0?R(0):v[z];
    Z kd=(i%2?42:56)*(S/100), ko=98*(S/100)-kd;
    int base=2*i+(n==10?2*((i>=2)+(i>=3)):0);
    auto T=theta+base;
    Stage out;
    auto stamp=[&](int j,int d,int s,int gate,R G,R D,R A){
        out.blocks[j]=jac(G,D,A,T[j]);
        out.contacts[j][0]=d;out.contacts[j][1]=s;out.contacts[j][2]=gate;
        out.count++;
    };
    stamp(0,i,-1,g,y,S-x,0);
    stamp(1,i,z,g,S-y,x,a);
    if(z<0){
        // Hull over closed subintervals of the shared gate.
        int parts=x.h<0||x.l>S?16:1;
        R net;
        for(int j=0;j<parts;j++){
            R u(y.l+(y.h-y.l)*j/parts,y.l+(y.h-y.l)*(j+1)/parts);
            R f=channel(u,S-x,0,T[0],kd)-channel(S-u,x,0,T[1],ko);
            net=j?hull(net,f):f;
        }
        out.b[0]={i,-1,net}; out.currents=1;
    }else{
        stamp(2,z,-1,-1,S,a,0);
        stamp(3,i,-1,-1,0,S-x,0);
        out.b[0]={i,-1,channel(y,S-x,0,T[0],kd)+channel(0,S-x,0,T[3],kd)};
        out.b[1]={z,i,channel(S-y,x,a,T[1],ko)};
        out.b[2]={z,-1,-channel(S,a,0,T[2],ko)};
        out.currents=3;
    }
    return out;
}
struct System {
    R c[N][N+1], f[N];
    Branch terms[24];
    int nt=0;
    System(const Box& v,const Stage *cache=nullptr,const R *old=nullptr,Stage *save=nullptr){
        for(int i=0;i<n;i++)c[i][i]=i<8?S:S/4;
        for(int i=0;i<8;i++){
            auto same=[&](int k){return v[k].l==old[k].l && v[k].h==old[k].h;};
            bool reuse=cache && same(i) && same(i?i-1:n) &&
                (n==8 || i<1 || i>2 || same(i+7));
            Stage tmp;
            if(!reuse)tmp=stage(i,v);
            const Stage& t=reuse?cache[i]:tmp;
            if(save)save[i]=t;
            for(int j=0;j<t.count;j++){
                const int *id=t.contacts[j];
                for(int a=0;a<3;a++)if(id[a]>=0 && id[a]<n)
                    for(int b=0;b<3;b++)if(id[b]>=0){
                        R h=t.blocks[j].a[a][b];
                        R &e=c[id[a]][id[b]];
                        e=((a==2)==(b==2))?e+h:e-h;
                    }
            }
            for(int j=0;j<t.currents;j++){
                Branch h=terms[nt++]=t.b[j];
                f[h.d]=f[h.d]+h.value;
                if(h.s>=0)f[h.s]=f[h.s]-h.value;
            }
        }
    }
};
R pivot(R p){
    minPivot=min(minPivot,p.l);
    need(p.l>0,"pivot");
    return p;
}
// Backward elimination returns a row with just the predecessor left.
R chain(const System& a,R input,int target,bool strip){
    R r[8], l[8];
    for(int i=7;i>=0;i--){
        R d=a.c[i][i], b=a.f[i];
        if(i<7){d=d-a.c[i][i+1]*l[i+1];b=b-a.c[i][i+1]*r[i+1];}
        R p=pivot(d);
        l[i]=a.c[i][i?i-1:n]/p;
        r[i]=b/p;
    }
    for(int i=0;i<target;i++)input=r[i]-l[i]*input;
    return r[target]+(R(strip?W:0)-l[target])*input;
}
struct Inverse {
    R e[N][N];
    explicit Inverse(System a){
        // Row operations applied to an identity matrix.
        for(int k=n-1;k>=0;k--){
            e[k][k]=S;
            R d=pivot(a.c[k][k]);
            for(int j=0;j<k;j++)if(!zero(a.c[k][j]))a.c[k][j]=a.c[k][j]/d;
            for(int j=k;j<n;j++)if(!zero(e[k][j]))e[k][j]=e[k][j]/d;
            for(int i=0;i<n;i++)if(i!=k && !zero(a.c[i][k])){
                R factor=a.c[i][k];
                for(int j=0;j<k;j++)if(!zero(a.c[k][j]))
                    a.c[i][j]=a.c[i][j]-factor*a.c[k][j];
                for(int j=k;j<n;j++)if(!zero(e[k][j]))
                    e[i][j]=e[i][j]-factor*e[k][j];
            }
        }
    }
    R rate(const System& a,R du,int i,bool strip)const{
        R w[N];
        for(int j=0;j<n;j++)w[j]=e[i][j]+(strip && i?R(W)*e[i-1][j]:R(0));
        R b=strip && !i?R(W):R(0), f;
        for(int j=0;j<n;j++)b=b-w[j]*a.c[j][n];
        for(int j=0;j<a.nt;j++){
            Branch h=a.terms[j];
            f=f+(w[h.d]-(h.s<0?R(0):w[h.s]))*h.value;
        }
        return f+b*du;
    }
};
Z slack=10*S;
void slab(const Box& start,const Box& end,int m){
    Box v;
    for(int j=0;j<=n;j++)v[j]=hull(start[j],end[j]);
    R du=(end[n].l-start[n].l)*m;
    Stage cache[8];
    System full(v,nullptr,nullptr,cache);
    if(n==8)chain(full,du,7,false);
    else (void)Inverse(full);
    for(int j=0;j<n+8;j++)for(int side:{-1,1}){
        bool strip=j>=n;
        int i=strip?j-n:j, g=i?i-1:n, y=n+1+i;
        Box face;
        copy(v,v+n+1,face);
        auto at=[&](R p){return side==1?p.h:p.l;};
        auto on=[&](const Box& b){
            return strip?R(at(b[y]))-R(W)*at(b[g]):
                         (R(at(b[y]))-at(b[i]))/W;
        };
        if(!strip)face[i]=hull(at(start[i]),at(end[i]));
        if(i<8){
            R t=hull(on(start),on(end));
            R &a=face[strip?i:g];
            if(strip==(side==1))a.l=max(a.l,t.l);
            else a.h=min(a.h,t.h);
            if(a.l>a.h)continue; // empty over entire slab
        }
        System b(face,cache,v);
        R f;
        if(n==8)f=chain(b,du,i,strip);
        else{
            Inverse inv(b);
            f=inv.rate(b,du,i,strip);
            if((i==1||i==2) && (face[i].h<0||face[i].l>S)){
                // Subdivide only the switched pair's current contribution.
                R x=face[i],a=face[7+i],v0=face[g];
                Z kd=(i==1?42:56)*(S/100),ko=98*(S/100)-kd;
                auto T=theta+(i==1?2:6);
                for(int tile=0;tile<16;tile++){
                    Z h=v0.h-v0.l;
                    R u(v0.l+h*tile/16,v0.l+h*(tile+1)/16);
                    b.terms[i==1?1:4].value=channel(u,S-x,0,T[0],kd)+channel(0,S-x,0,T[3],kd);
                    b.terms[i==1?2:5].value=channel(S-u,x,a,T[1],ko);
                    R part=inv.rate(b,du,i,strip);
                    f=tile?hull(f,part):part;
                }
            }
        }
        int k=strip?y:i;
        Z margin=side*((at(end[k])-at(start[k]))*m-at(f));
        if(margin<=0){
            cerr<<"observation "<<j<<" side "<<side<<" margin "<<margin<<" / "<<S<<"\n";
            throw runtime_error("face");
        }
        slack=min(slack,margin);
    }
}
struct Case {const char *name,*mask; int nodes,m,first,last;};
const Case cases[]={
    {"box","****************",8,100,5356,7088},
    {"fast","-+-+-+-+-+-+-+-+",8,200,11134,11159},
    {"slow","+++-+-+-+-+-+-+-",8,200,13152,13178},
    {"long","********************",10,100,5309,7371},
    {"longfast","-+-+---+---+-+-+-+-+",10,100,5618,5674},
    {"longslow","+++-+++-+++-+-+-+-+-",10,100,6643,6704}
};
void check(Case c){
    n=c.nodes;
    string mask=c.mask;
    need(int(mask.size())==2*n,"mask length");
    for(int j=0;j<2*n;j++){
        char t=mask[j];
        need(t=='-'||t=='+'||t=='*',"threshold");
        theta[j]=R((t=='+'?38:32)*(S/100),(t=='-'?32:38)*(S/100));
    }
    Box a,b;
    int first=-1,last=-1;
    minPivot=2*S;minDiff=S;maxDiff=0;minArg=2*S;maxArg=-2*S;slack=10*S;
    for(row=1;row<=c.last;row++){
        if(row%32==1)poll_stop();
        for(int k=0;k<n+9;k++){
            if(k==n){b[k]=min(S,row*(S/(10*c.m)));continue;}
            Z l,h;need(bool(cin>>l>>h),"incomplete controls");
            need(-2*S/100<=l && l<=h && h<=2*S/100,"voltage controls");
            b[k]=R(l*100,h*100);
        }
        slab(a,b,c.m);
        if(first<0 && b[7].h>=S/2)first=row-1;
        if(last<0 && b[7].l>S/2)last=row;
        copy(b,b+n+9,a);
    }
    need(first==c.first && last==c.last,"passage");
    // Conservative bounds printed in the paper for the two full boxes.
    if(mask.find('*')!=string::npos){
        need(mask==string(2*n,'*'),"full box");
        bool mixed=n==10;
        Z edge=(mixed?112:89)*(S/1000);
        need(minDiff>=-edge && maxDiff<=S+edge,"diffusion table");
        need(minArg>=-(mixed?1507:1459)*(S/1000) &&
             maxArg<=(mixed?867:819)*(S/1000),"argument table");
        need(minPivot>(mixed?425:1134)*(S/1000) &&
             slack>(mixed?200000000:10000000),"lower margins");
    }else need(mask.find_first_not_of("+-")==string::npos,"witness");
    cout<<c.name<<" "<<first<<" "<<last<<" / "<<c.m<<" minus 5 ps"
        <<"  diffusion ["<<minDiff<<","<<maxDiff<<"] argument ["<<minArg<<","<<maxArg
        <<"] pivot >= "<<minPivot<<" margin >= "<<slack<<" (scale "<<S<<")\n"<<flush;
}
#ifndef MODEL_TEST
int main(int argc,char **argv){
    try{
        ios::sync_with_stdio(false);cin.tie(nullptr);
        need(argc<=2,"usage: check [case]");
        build();
        int count=0;
        for(auto c:cases)if(argc==1||string(argv[1])==c.name){check(c);++count;}
        need(count>0,"unknown case");
        cin>>ws;need(cin.eof() && !cin.bad(),"extra data");
    }catch(exception& e){cerr<<"Rejected at step "<<row<<": "<<e.what()<<"\n";return 1;}
}
#endif
