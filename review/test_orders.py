"""Lemma 2: pointwise orders of c', N', rho' for g=delta+h3+h4+h5 (q=0, adapted), and phi'-1 ; and Lemma 3's zero-mean of the rho^3 term."""
import numpy as np
from geom import *
rng=np.random.default_rng(5); t={}
for m in itertools.product(range(6),repeat=3):
    if 3<=sum(m)<=5:
        for i in range(3):
            for j in range(i,3): t[i,j,m]=rng.normal()
met=Metric(np.eye(3),t,5); eps=LC(); cr=lambda a,b:np.einsum('ijk,j,k->i',eps,a,b)
A=np.linalg.qr(rng.normal(size=(3,3)))[0].astype(LD); E=A[:,0];F=A[:,1]; F=F-(F@E)*E; E/=np.sqrt(E@E); F/=np.sqrt(F@F); N=cr(E,F)
for rho in(LD('.04'),LD('.02'),LD('.01'),LD('.005')):
    out=[]; K=64
    for k in range(K):
        th=2*LD(np.pi)*k/K; pos=rho*(np.cos(th)*E+np.sin(th)*F); v=-np.sin(th)*E+np.cos(th)*F   # Euclid unit speed
        # flat third derivative from unparametrised equation: solve for w=dv/dl' with full nonlinear equation, by central differencing of state
        def euclid(y):               # Euclidean circle data of the state (x,u,e,rho_g) in g
            x,u,e,r=y[:3],y[3:6],y[6:9],y[9]; g,I,G,L=geom2(met,x); xdd=e/r-np.einsum('kij,i,j->k',G,u,u)
            s=np.sqrt(u@u); T=u/s; ac=(xdd-(xdd@T)*T)/s**2; kq=np.sqrt(ac@ac); return x+ac/kq**2, cr(T,ac/kq), 1/kq
        g,I,G,L=geom2(met,pos); s=1/np.sqrt(v@g@v); u=s*v
        # choose g-acceleration so that the Euclidean circle is the given one
        xdd=-pos/rho**2*s**2; a=xdd+np.einsum('kij,i,j->k',G,u,u); a-=(a@g@u)*u; kg=np.sqrt(a@g@a); e=a/kg; y=np.r_[pos,u,e,1/kg]
        Lu=I@(L@u); D=np.einsum('kij,i->kj',G,u); r=1/kg
        f=r*np.r_[u,e/r-D@u,-u/r-D@e+r*(Lu-(u@L@u)*u-(e@L@u)*e),-r*r*(e@L@u)]
        # derivative of the smooth map euclid() along f, complex-free 4th order difference
        h=LD('1e-4'); d=lambda i:(8*(np.asarray(euclid(y+h*f)[i])-np.asarray(euclid(y-h*f)[i]))-(np.asarray(euclid(y+2*h*f)[i])-np.asarray(euclid(y-2*h*f)[i])))/(12*h)
        dc,dN,dr=d(0),d(1),d(2); c0,N0,r0=euclid(y); assert abs(c0).max()<1e-15 and abs(r0-rho)<1e-16
        dphi=(f[:3]-dc)@v/rho
        out.append(np.r_[abs(dc).max()/rho**4,abs(dN).max()/rho**3,abs(dr)/rho**4,abs(dphi-1)/rho**2,dN/rho**3,dr/rho**4,dc/rho**4])
    out=np.array(out); mean=out[:,4:].mean(0)
    print('rho=%.3f max|c\'|/rho^4 %.3f  max|N\'|/rho^3 %.3f  max|rho\'|/rho^4 %.3f  max|phi\'-1|/rho^2 %.4f ; mean N\'/rho^3 %.4f mean rho\'/rho^4 %.4f mean c\'/rho^4 %.4f'%(rho,*out[:,:4].max(0),abs(mean[:3]).max(),abs(mean[3]),abs(mean[4:]).max()))
