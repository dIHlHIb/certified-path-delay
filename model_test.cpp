// Diagnostic bridge. Neither the simulator nor the proof depends on agreement.
// Compare physical charge differences with every row and column in progress coordinates.
#define MODEL_TEST
#include "smooth/check.cpp"
#include "search.cpp"

double midpoint(R a){return .5*(a.l+a.h)/S;}
void compare(bool mixed){
    Net net(mixed);
    n=net.nodes;
    mt19937_64 rng(2700+n);
    double largest=0,current=0;
    for(int t=0;t<64;t++){
        Box x;
        State v{};
        v[HI]=1;
        auto sign=[](int j){return (j<8 && j%2==0)||j==9?-1.:1.;};
        for(int i=0;i<n;i++){
            Z val=t==0?0:t==1?S:t==2?S/2:Z(rng()%(12*S/10))-S/10;
            x[i]=val;
            v[i]=sign(i)>0?midpoint(x[i]):1-midpoint(x[i]);
        }
        x[n]=Z(rng()%S);
        v[IN]=midpoint(x[n]);
        for(size_t i=0;i<net.dev.size();i++){
            theta[i]=Z(32*S/100+rng()%(6*S/100+1));
            net.theta[i]=midpoint(theta[i]);
        }
        System assembly(x);
        State f=net.evaluate<false>(v);
        for(int i=0;i<n;i++){
            double err=abs(midpoint(assembly.f[i])-sign(i)*f[i]);
            need(err<1e-7,"current discrepancy");
            current=max(current,err);
        }
        for(int j=0;j<=n;j++){
            State p=v,m=v;
            int k=j==n?IN:j;
            const double h=.0001;
            p[k]+=h;m[k]-=h;
            auto qp=net.evaluate<true>(p),qm=net.evaluate<true>(m);
            for(int i=0;i<n;i++){
                double value=sign(i)*sign(k)*(qp[i]-qm[i])/(2*h);
                double err=abs(midpoint(assembly.c[i][j])-value);
                need(err<1e-5,"charge derivative discrepancy");
                largest=max(largest,err);
            }
        }
    }
    cout<<n<<" states, largest physical discrepancies: "<<current
        <<" mA, "<<largest<<" fF\n";
}
template<class F> void mustFail(F f){
    try{f();}catch(const runtime_error&){return;}
    throw runtime_error("missing refusal");
}
int main(){
    try{
        build();fillTable();
        mustFail([](){pivot(R(-1,1));});
        mustFail([](){junction(R(-S));});
        mustFail([](){qpoint(2*S+1);});
        Local j=jac(S/2,0,0,35*S/100);
        need(j.a[0][2].h<j.a[2][0].l,"reciprocity");
        compare(false);compare(true);
    }catch(exception& e){cerr<<e.what()<<"\n";return 1;}
}

