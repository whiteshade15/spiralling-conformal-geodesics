"""(b)+(c) Formula (8) against the full nonlinear equations, metric with generic terms of degree 1..5 (Gamma, L, Riem all
nonzero at the centre: not an adapted gauge).  One turn, return to the section Phi=const of phase; drift of x+rho e (corrected
for Gamma), N (covariant), rho.  Section and variables are equivalent to the adapted ones up to relative O(rho).
Orientation: N = u x e with the same volume form as in Y_ij = eps_j^{kl} D_k L_il."""
import numpy as np, sys
from geom import *
seed=int(sys.argv[1]) if len(sys.argv)>1 else 1
rng=np.random.default_rng(seed)
t={}
for m in itertools.product(range(6),repeat=3):
    if 1<=sum(m)<=5:
        for i in range(3):
            for j in range(i,3): t[i,j,m]=.35*rng.normal()/(1+.3*sum(m))
met=Metric(np.eye(3)+.2*np.array([[1,.5,-.3],[.5,-1,.4],[-.3,.4,.6]]),t,5)
eps=LC()
ip=lambda g,a,b:np.einsum('i,ij,j',a,g,b)
def cross(g,I,u,e): return I@np.einsum('ijk,j,k->i',eps,u,e)*np.sqrt(det_ld(g))
def rhs(y):
    x,u,e,r=y[:3],y[3:6],y[6:9],y[9]
    g,I,G,L=geom2(met,x); Lu=I@(L@u); D=np.einsum('kij,i->kj',G,u); au=u@(L@u); ae=e@(L@u)
    # directly from (1): kappa' (in s) = L(u,e), D_u e = -kappa u + rho (L^u - L(u,u)u - L(u,e)e)
    return r*np.r_[u,e/r-D@u,-u/r-D@e+r*(Lu-au*u-ae*e),-r*r*ae]
g0,G0,L0,Y0,DY0=cotton_york(met,np.zeros(3)); I0=inv_ld(g0)
if seed==1: print('at 0: |Gamma|=%.2f |L|=%.2f |Y|=%.2f |DY|=%.2f  Y-Y^T %.0e trY %.0e divY %.0e'%(abs(G0).max(),abs(L0).max(),abs(Y0).max(),abs(DY0).max(),abs(Y0-Y0.T).max(),abs(np.einsum('ij,ij',I0,Y0)),abs(np.einsum('ki,kij->j',I0,DY0)).max()))
# start frame at centre 0
n=np.array(rng.normal(size=3),LD); n/=np.sqrt(ip(g0,n,n)); w=np.array(rng.normal(size=3),LD); w-=ip(g0,w,n)*n; w/=np.sqrt(ip(g0,w,w)); w2=cross(g0,I0,n,w)
def pred(q,N):
    g,Ga,L,Y,DY=cotton_york(met,q); I=inv_ld(g); YN=I@(Y@N); YNN=N@Y@N; gr=np.einsum('kij,i,j->k',DY,N,N); s=gr@N
    return -(2*YN-5*YNN*N)/8,(I@gr-s*N)/8,-s/8,-(2*YN)/8
qp,Np,rp,qpnoN=pred(np.zeros(3),n)
print('seed',seed,' Y(N,N)=%.3f  D_NY(N,N)=%.3f'%(n@Y0@n,-8*rp))
def turn(rho,ph,NT=1):
    e=np.cos(ph)*w+np.sin(ph)*w2; x=-rho*e+rho**2*0
    # put a covariant frame at x: transport approx then Gram-Schmidt
    g,I,G,L=geom2(met,x); N=n+rho*np.einsum('kij,i,j->k',G,e,n); e=e+rho*np.einsum('kij,i,j->k',G,e,e)
    e/=np.sqrt(ip(g,e,e)); N-=ip(g,N,e)*e; N/=np.sqrt(ip(g,N,N)); u=cross(g,I,e,N)
    y0=np.r_[x,u,e,LD(rho)]; y=y0.copy(); H=2*LD(np.pi)/12
    for _ in range(12*NT): y=gbs(rhs,y,H,8)
    # section: coordinate product <e(t),u0>=0
    for _ in range(6):
        y=gbs(rhs,y,-(y[6:9]@g@u)/(rhs(y)[6:9]@g@u),4)
    def cN(y):
        x,u,e,r=y[:3],y[3:6],y[6:9],y[9]; g,I,G,L=geom2(met,x); N=cross(g,I,u,e)
        # exp_x(rho e) to 2nd order ; N transported to it
        return x+r*e-r*r/2*np.einsum('kij,i,j->k',G,e,e), N-r*np.einsum('kij,i,j->k',G,e,N), r, G
    c0,N0,r0,G=cN(y0); c1,N1,r1,_=cN(y); dc=c1-c0; T=2*LD(np.pi)*NT
    dN=N1-N0+np.einsum('kij,i,j->k',G0,dc,N0)
    return dc/T/rho**4,dN/T/rho**4,(r1-r0)/T/rho**5
f=lambda v:' '.join('% .5f'%float(q) for q in np.atleast_1d(v))
print('predicted     q:',f(qp),' N:',f(Np),' rho:',f(rp),'   (without the 5Y(N,N)N term q:',f(qpnoN),')')
prev=None
for rho in(.04,.02,.01,.005):
    R=[turn(rho,LD(p)) for p in np.arange(4)*np.pi/2]
    # each start phase separately: max error ; and mean over 4 phases
    err=[max(np.abs(np.asarray(r[k])-p).max() for r in R) for k,p in enumerate((qp,Np,rp))]
    M=[sum(np.asarray(r[k]) for r in R)/4 for k in range(3)]
    print('rho=%.4f  q:'%rho,f(M[0]),' N:',f(M[1]),' rho:',f(M[2]),'  max err over phases',f(np.array(err)),' ratio',f(np.array(prev)/np.array(err)) if prev else '')
    prev=err
