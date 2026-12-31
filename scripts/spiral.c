// conformal geodesics of g = delta + h (coef.h), full nonlinear equations, conformal time dt = kappa ds
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <string.h>
#include "coef.h"
#include "dop.h"
static double pw(double b,int n){double r=1;while(n-->0)r*=b;return r;}
static void geom(const double*x,double g[3][3],double Gm[3][3][3],double L[3][3]){
 double d1[3][3][3]={0},d2[3][3][3][3]={0};
 double P[3][3][6];
 for(int a=0;a<3;a++)for(int n=0;n<6;n++){P[a][0][n]=pw(x[a],n);P[a][1][n]=n?n*pw(x[a],n-1):0;P[a][2][n]=n>1?n*(n-1)*pw(x[a],n-2):0;}
 for(int i=0;i<3;i++)for(int j=0;j<3;j++)g[i][j]=(i==j);
 for(int q=0;q<NT;q++){int i=TI[q][0],j=TI[q][1];const int*m=TI[q]+2;double c=TC[q];
  g[i][j]+=c*P[0][0][m[0]]*P[1][0][m[1]]*P[2][0][m[2]];
  for(int k=0;k<3;k++){int o[3]={0,0,0};o[k]++;d1[k][i][j]+=c*P[0][o[0]][m[0]]*P[1][o[1]][m[1]]*P[2][o[2]][m[2]];
   for(int l=k;l<3;l++){int p[3]={o[0],o[1],o[2]};p[l]++;d2[k][l][i][j]+=c*P[0][p[0]][m[0]]*P[1][p[1]][m[1]]*P[2][p[2]][m[2]];}}}
 for(int i=0;i<3;i++)for(int j=0;j<i;j++){g[i][j]=g[j][i];for(int k=0;k<3;k++){d1[k][i][j]=d1[k][j][i];for(int l=k;l<3;l++)d2[k][l][i][j]=d2[k][l][j][i];}}
 for(int k=0;k<3;k++)for(int l=0;l<k;l++)memcpy(d2[k][l],d2[l][k],sizeof d2[k][l]);
 double I[3][3];double D=0;
 for(int i=0;i<3;i++)for(int j=0;j<3;j++){int a=(j+1)%3,b=(j+2)%3,c=(i+1)%3,e=(i+2)%3;I[i][j]=g[a][c]*g[b][e]-g[a][e]*g[b][c];}
 for(int i=0;i<3;i++)D+=g[0][i]*I[i][0]; for(int i=0;i<3;i++)for(int j=0;j<3;j++)I[i][j]/=D;
 double Gl[3][3][3];
 for(int k=0;k<3;k++)for(int i=0;i<3;i++)for(int j=0;j<3;j++)Gl[k][i][j]=.5*(d1[i][k][j]+d1[j][k][i]-d1[k][i][j]);
 for(int k=0;k<3;k++)for(int i=0;i<3;i++)for(int j=0;j<3;j++){double s=0;for(int m=0;m<3;m++)s+=I[k][m]*Gl[m][i][j];Gm[k][i][j]=s;}
 // R_{ijkl} (all low): .5(d_j d_k g_il + d_i d_l g_jk - d_i d_k g_jl - d_j d_l g_ik) + G^m_jk G_m,il - G^m_jl G_m,ik ; Ric_jl = g^{ik}R_ijkl
 double Ric[3][3]={0};
 for(int j=0;j<3;j++)for(int l=0;l<3;l++)for(int i=0;i<3;i++)for(int k=0;k<3;k++){
  double R=.5*(d2[j][k][i][l]+d2[i][l][j][k]-d2[i][k][j][l]-d2[j][l][i][k]);
  for(int m=0;m<3;m++)R+=Gm[m][j][k]*Gl[m][i][l]-Gm[m][j][l]*Gl[m][i][k];
  Ric[j][l]+=I[i][k]*R;}
 double S=0;for(int i=0;i<3;i++)for(int j=0;j<3;j++)S+=I[i][j]*Ric[i][j];
 double Lo[3][3];for(int i=0;i<3;i++)for(int j=0;j<3;j++)Lo[i][j]=Ric[i][j]-S*g[i][j]/4;
 for(int i=0;i<3;i++)for(int j=0;j<3;j++){double s=0;for(int m=0;m<3;m++)s+=I[i][m]*Lo[m][j];L[i][j]=s;} // L^i_j
}
static double ip(double g[3][3],const double*a,const double*b){double s=0;for(int i=0;i<3;i++)for(int j=0;j<3;j++)s+=g[i][j]*a[i]*b[j];return s;}
static void rhs(const double*y,double*f){double g[3][3],G[3][3][3],L[3][3];geom(y,g,G,L);const double*u=y+3,*e=y+6;double k=y[9],Lu[3];
 for(int i=0;i<3;i++){Lu[i]=0;for(int j=0;j<3;j++)Lu[i]+=L[i][j]*u[j];}
 double a=ip(g,u,Lu),b=ip(g,e,Lu);
 for(int i=0;i<3;i++){double p=0,q=0;for(int j=0;j<3;j++)for(int m=0;m<3;m++){p+=G[i][j][m]*u[j]*u[m];q+=G[i][j][m]*u[j]*e[m];}
  f[i]=u[i]/k;f[3+i]=e[i]-p/k;f[6+i]=-u[i]-q/k+(Lu[i]-a*u[i]-b*e[i])/(k*k);}
 f[9]=b/k;}
static void norm(double*y){double g[3][3],G[3][3][3],L[3][3];geom(y,g,G,L);double n=sqrt(ip(g,y+3,y+3));for(int i=0;i<3;i++)y[3+i]/=n;double c=ip(g,y+3,y+6);for(int i=0;i<3;i++)y[6+i]-=c*y[3+i];n=sqrt(ip(g,y+6,y+6));for(int i=0;i<3;i++)y[6+i]/=n;}
static void step(double*y,double h){double K[12][10],z[10];for(int s=0;s<12;s++){for(int i=0;i<10;i++){double v=0;for(int j=0;j<s;j++)v+=DA[s][j]*K[j][i];z[i]=y[i]+h*v;}rhs(z,K[s]);}
 for(int i=0;i<10;i++){double v=0;for(int s=0;s<12;s++)v+=DB[s]*K[s][i];y[i]+=h*v;}}
// returns sign of exit in z ; 0 if kappa target reached
static int run(double k0,double kt,double cx,double cy,double cz,double n1,double n2,double h,int print){
 double N[3]={n1,n2,1},m=sqrt(1+n1*n1+n2*n2);for(int i=0;i<3;i++)N[i]/=m;
 double e[3]={1,0,0},d=N[0];for(int i=0;i<3;i++)e[i]-=d*N[i];m=sqrt(e[0]*e[0]+e[1]*e[1]+e[2]*e[2]);for(int i=0;i<3;i++)e[i]/=m;
 double u[3]={e[1]*N[2]-e[2]*N[1],e[2]*N[0]-e[0]*N[2],e[0]*N[1]-e[1]*N[0]}; // N = u x e
 double y[10]={cx-e[0]/k0,cy-e[1]/k0,cz-e[2]/k0,u[0],u[1],u[2],e[0],e[1],e[2],k0};norm(y);
 double t=0,nextk=k0;long ns=0;
 double A[7]={0};long per=(long)round(2*M_PI/h);h=2*M_PI/per;
 for(;;){
  double c[3];for(int i=0;i<3;i++)c[i]=y[i]+y[6+i]/y[9];
  double w[3]={y[4]*y[8]-y[5]*y[7],y[5]*y[6]-y[3]*y[8],y[3]*y[7]-y[4]*y[6]};
  for(int i=0;i<3;i++){A[i]+=c[i];A[3+i]+=w[i];}A[6]+=y[9];
  if((ns+1)%per==0){for(int i=0;i<7;i++)A[i]/=per;
   if(print&&A[6]>=nextk){printf("t=%.4g kappa=%.5f centre=(% .5f,% .5f,% .5f) N=(% .5f,% .5f) (k^4-k0^4)/t=%.5f\n",t,A[6],A[0],A[1],A[2],A[3],A[4],t?(pow(A[6],4)-pow(k0,4))/t:0);fflush(stdout);nextk*=1.189207115;}
   if(A[6]>=kt)return A[2]>0?1:-1;
   double R=sqrt(A[0]*A[0]+A[1]*A[1]);
   if(fabs(A[2])>.1||R>.6||A[6]<k0*.7){if(print)printf("exit t=%.4g k=%.4f z=%.4f R=%.4f\n",t,A[6],A[2],R);return A[2]>0?1:-1;}
   memset(A,0,sizeof A);norm(y);}
  step(y,h);t+=h;ns++;}
}
int main(int c,char**v){double k0=atof(v[1]),kt=atof(v[2]),cx=atof(v[3]),cy=atof(v[4]),n1=atof(v[5]),n2=atof(v[6]),h=atof(v[7]);
 double lo=-.06,hi=.06;int sl=run(k0,kt,cx,cy,lo,n1,n2,h,0),sh=run(k0,kt,cx,cy,hi,n1,n2,h,0);printf("signs %d %d\n",sl,sh);if(sl*sh>=0){run(k0,kt,cx,cy,0,n1,n2,h,1);return 1;}
 double z=0;for(int it=0;it<ITS;it++){z=.5*(lo+hi);int s=run(k0,kt,cx,cy,z,n1,n2,h,0);if(!s)break;if(s==sl)lo=z;else hi=z;}
 printf("start centre z=%.15g\n",z);return run(k0,kt,cx,cy,z,n1,n2,h,1);}
