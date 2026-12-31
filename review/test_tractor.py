"""(a) Theorem A/A': random polynomial metrics, n=3,4, e=-1 (timelike) and e=+1 (spacelike / Riemannian).
Integrate (1); along the curve integrate, separately and from the same start, the tractor connection (2) on three
tractors AND the linear system (3) of SECTION1-NEW (u,mu).  Check that span(X,U,A) is parallel, det Gram=-e, (u,mu) agree."""
import numpy as np
from geom import *
rng=np.random.default_rng(1)
def rnd_metric(n,sig,amp=.25,deg=3):
    t={}
    for m in itertools.product(range(deg+1),repeat=n):
        if 1<=sum(m)<=deg:
            for i in range(n):
                for j in range(i,n): t[i,j,m]=amp*rng.normal()/(1+sum(m))
    return Metric(np.diag(sig),t,deg)
def run(n,sig,e):
    met=rnd_metric(n,sig); x=np.zeros(n,LD); g,I,G,L=geom2(met,x)
    ip=lambda g,a,b:np.einsum('i,ij,j',a,g,b)
    u=rng.normal(size=n)*.2; u[0 if e*sig[0]>0 else 1]+=1; u=u.astype(LD); assert ip(g,u,u)*e>0
    u/=np.sqrt(abs(ip(g,u,u))); a=rng.normal(size=n).astype(LD); a-=e*ip(g,a,u)*u
    XUA=lambda g,L,u,a:np.array([np.r_[LD(0),0*u,LD(1)],np.r_[LD(0),u,LD(0)],np.r_[LD(-e),a,-ip(L,u,u)]])
    T0=XUA(g,L,u,a); mu=np.outer(u,a)-np.outer(a,u)
    k=n+2; y=np.r_[x,u,a,T0.ravel(),u,mu.ravel()]
    def f(y):
        x,u,a=y[:n],y[n:2*n],y[2*n:3*n]; T=y[3*n:3*n+3*k].reshape(3,k); v=y[3*n+3*k:4*n+3*k]; m=y[4*n+3*k:].reshape(n,n)
        g,I,G,L=geom2(met,x); Lu=I@(L@u); D=np.einsum('kij,i->kj',G,u)
        # (1) literally, as printed for each sign
        da=(-(ip(g,a,a)+ip(L,u,u))*u+Lu) if e==1 else ((ip(g,a,a)-ip(L,u,u))*u-Lu)
        dT=[]
        for t in T:
            s,mm,r=t[0],t[1:-1],t[-1]
            dT.append(np.r_[u@(g@mm), -(D@mm)-u*r-Lu*s, u@(L@mm)])
        dv=-e*m@(g@u)-D@v; dm=e*(np.outer(v,Lu)-np.outer(Lu,v))-D@m-m@D.T
        return np.r_[u,a-D@u,da-D@a,np.array(dT).ravel(),dv,dm.ravel()]
    for _ in range(12): y=gbs(f,y,LD(.05))
    x,u,a=y[:n],y[n:2*n],y[2*n:3*n]; T=y[3*n:3*n+3*k].reshape(3,k); v=y[3*n+3*k:4*n+3*k]; m=y[4*n+3*k:].reshape(n,n)
    g,I,G,L=geom2(met,x); W=XUA(g,L,u,a)
    # least squares: W rows in span of T rows ?
    C,*_=np.linalg.lstsq(T.astype(float).T,W.astype(float).T,rcond=None); res=np.abs(T.astype(float).T@C-W.astype(float).T).max()
    H=np.zeros((k,k),LD); H[0,-1]=H[-1,0]=1; H[1:-1,1:-1]=g
    print('n=%d sig=%s e=%+d  span residual %.1e  det C-1 %.1e  det Gram %.12f  |u-v| %.1e |mu-u^a| %.1e  moved %.2f |L|=%.2f'%(n,sig,e,res,np.linalg.det(C)-1,det_ld(W@H@W.T),abs(u-v).max(),abs(m-np.outer(u,a)+np.outer(a,u)).max(),abs(x).max(),abs(L).max()))
for n,sig,e in((3,(-1,1,1),-1),(4,(-1,1,1,1),-1),(3,(-1,1,1),1),(4,(-1,1,1,1),1),(3,(1,1,1),1),(4,(1,1,1,1),1)):
    for _ in range(2): run(n,sig,e)
