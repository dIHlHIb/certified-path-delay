/* Optional adversarial search. All computations here are approximate.
   State = physical total charge. Index 0 = output of first inverter.
   cc -O2 -std=c99 search.c -lm -o search && ./search */
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>


static double c, inv[8][8], early, late, rails[2];
static int runs;
static uint32_t seed = 1234567;
static double unit(void) {
    seed ^= seed << 13; seed ^= seed >> 17; seed ^= seed << 5;
    return (double)seed / 4294967296.;
}
static void matrix(void) {
    /* Cofactors for the physical matrix with off-diagonals -c. */
    double d[9] = {1,1};
    for(int k=2;k<=8;k++) d[k]=d[k-1]-c*c*d[k-2];
    for(int i=0;i<8;i++) for(int j=i;j<8;j++)
        inv[i][j]=inv[j][i]=d[i]*pow(c,j-i)*d[7-j]/d[8];
}

static double voltage(int i, const double q[], double u) {
    double z = inv[i][0]*(q[0]+c*u);
    for(int j=1;j<8;j++) z += inv[i][j]*q[j];
    return z;
}

/* Signed channel current by swapping rail and output, then selecting
   cutoff, linear or saturation. PMOS uses complemented potentials. */
static double channel(double gate, double out, double threshold) {
    double source = out < 0 ? out : 0;
    double over = gate-source-threshold;
    if(over<=0) return 0;
    double drop=fabs(out), v=drop < over ? drop : over;
    return copysign(v*(2*over-v),out);
}
static void rhs(const double q[], double t, const double th[], double f[]) {
    double u=t<10 ? t*.1 : 1, gate=u;
    for(int i=0;i<8;i++) {
        double v=voltage(i,q,u);
        if(v < rails[0]) rails[0]=v;
        if(v > rails[1]) rails[1]=v;
        f[i]=.42*channel(1-gate,1-v,th[2*i+1])-.56*channel(gate,v,th[2*i]);
        gate=v;
    }
}

static double delay(const double th[], int m) {

    for(int i=0;i<16;i++) if(!(th[i]>=.32 && th[i]<=.38)) abort();
    double q[8], a[8], b[8], f[8], temp[8], prev=0, h=1./m;
    /* High nodes have two low neighbors. Low nodes have one or two high. */
    for(int i=0;i<8;i++) q[i]=i%2==0 ? 1 : -(i==7 ? c : 2*c);
    runs++;
    for(int k=0;k<80*m;k++) {
        /* Kutta third order. The input is continuous in this equation. */
        rhs(q,k*h,th,a);
        for(int i=0;i<8;i++) temp[i]=q[i]+h*.5*a[i];
        rhs(temp,(k+.5)*h,th,b);
        for(int i=0;i<8;i++) temp[i]=q[i]+h*(2*b[i]-a[i]);
        rhs(temp,(k+1)*h,th,f);
        for(int i=0;i<8;i++) q[i]+=h/6*(a[i]+4*b[i]+f[i]);
        double v=voltage(7,q,fmin(1.,(k+1)*h*.1));
        if(v>=.5) {
            double hit=(k+(.5-prev)/(v-prev))*h-5;
            if(hit<early) early=hit;
            if(hit>late) late=hit;
            if(!(hit >= (c==.10 ? 38.9 : 41.2) && hit <= (c==.10 ? 49.2625 : 58.55))) {
                printf("Possible violation %.10f at",hit);
                for(int i=0;i<16;i++) printf(" %.17g",th[i]);
                printf("\n");
                exit(1);
            }
            return hit;
        }
        prev=v;
    }
    abort();
}

static double clip(double x) {return fmin(.38,fmax(.32,x));}
static void climb(double th[], int sense) {
    for(int k=0;k<6;k++) {
        double slope[16], maxabs=0, trial[16], base=delay(th,12);
        for(int i=0;i<16;i++) {
            double old=th[i], l=clip(old-.00005), r=clip(old+.00005);
            th[i]=l;
            double a=delay(th,12);
            th[i]=r;
            slope[i]=sense*(delay(th,12)-a)/(r-l);
            th[i]=old;
            if(clip(old+slope[i])==old) slope[i]=0;
            maxabs=fmax(maxabs,fabs(slope[i]));
        }
        if(maxabs==0) break;
        int accept=0;
        for(double step=.06;step>.0001;step*=.5) {
            for(int i=0;i<16;i++) trial[i]=clip(th[i]+step*slope[i]/maxabs);
            if(sense*(delay(trial,12)-base)>0) {
                memcpy(th,trial,sizeof trial);
                accept=1;
                break;
            }
        }
        if(!accept) break;
    }
}
int main(void) {
    for(int test=0;test<2;test++) {
        c=test==0 ? .10 : .18;
        matrix();
        printf("c=%.2f\n",c);
        runs=0; early=100; late=0; rails[0]=0; rails[1]=1;
        double t[16];
        for(int it=0;it<4096;it++) {
            /* Uniform interior points, then distinct corners from an odd stride. */
            unsigned mask=(it*31337u+12345u)&65535;
            for(int j=0;j<16;j++)
                t[j]=it<2048 ? .32+.06*unit() : ((mask>>j)&1 ? .38 : .32);
            delay(t,10);
        }
        printf("2048 interior + 2048 corners  %.7f to %.7f ps\n",early,late);
        for(int s=-1;s<=1;s+=2) {
            double best= s<0 ? 100 : 0;
            for(int it=0;it<6;it++) {
                for(int j=0;j<16;j++)
                    t[j]=it==0 ? .35 : (it==1 ? (unit()>.5 ? .32 : .38) : .32+.06*unit());
                climb(t,s);
                double d=delay(t,200);
                if(s*(d-best)>0) best=d;
            }
            printf("gradient %2d  %.8f ps\n",s,best);
        }
        for(int i=0;i<4;i++) {
            for(int j=0;j<16;j++) {
                int driver=j%2==(j/2)%2;
                t[j]=(i<2 ? i : driver==(i==3)) ? .38 : .32;
            }
            double coarse=delay(t,20), fine=delay(t,200), finer=delay(t,400);
            printf("point %d  %.8f  %.8f  %.8f ps\n",i,coarse,fine,finer);
        }
        printf("%d simulations  %.7f to %.7f ps  stage evaluations [%.6f, %.6f] V\n",
               runs,early,late,rails[0],rails[1]);
    }
    return 0;
}
