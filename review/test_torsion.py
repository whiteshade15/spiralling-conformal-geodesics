"""Independent route to H: total torsion (action of Kruglikov-Matveev-Steneker / Marugame) of the small circle in an adapted metric, vs rho^3 Y(N,N)."""
import numpy as np
from geom import *
eps=LC(); K=64; th=2*LD(np.pi)*np.arange(K)/K
def fd(f):                                    # spectral derivative on the circle (long double sums)
    c=np.array([[np.exp(-1j*k*t) for t in th.astype(np.clongdouble)] for k in range(-12,13)])@f/K; ks=np.arange(-12,13)
    return (np.array([[1j*k*np.exp(1j*k*t) for k in ks] for t in th.astype(np.clongdouble)])@c).real
for seed in(1,2,3):
    rng=np.random.default_rng(seed)
    t={(i,j,m):rng.normal() for m in itertools.product(range(5),repeat=3) if 3<=sum(m)<=4 for i in range(3) for j in range(i,3)}
    met=Metric(np.eye(3),t,4); A=np.linalg.qr(rng.normal(size=(3,3)))[0].astype(LD); E,F=A[:,0],A[:,1]; F=F-(F@E)*E/(E@E); E/=np.sqrt(E@E); F/=np.sqrt(F@F); N=np.einsum('ijk,j,k->i',eps,E,F)
    YNN=N@cotton_york(met,np.zeros(3))[3]@N
    for rho in(LD('.02'),LD('.01'),LD('.005')):
        x=rho*(np.outer(np.cos(th),E)+np.outer(np.sin(th),F)); v=fd(x); g=[geom2(met,p) for p in x]
        D=lambda w:fd(w)+np.array([np.einsum('kij,i,j->k',q[2],a,b) for q,a,b in zip(g,v,w)])
        b=D(v); c=D(b); tot=0
        for q,vv,bb,cc in zip(g,v,b,c):
            w=np.einsum('ijk,i,j->k',eps,vv,bb)*np.sqrt(det_ld(q[0])); tau=(w@cc)/(w@q[1]@w); tot+=tau*np.sqrt(vv@q[0]@vv)*2*LD(np.pi)/K
        print(seed,float(rho),' (total torsion)/(2pi rho^3 Y(N,N)) = %.6f'%(tot/(2*LD(np.pi)*rho**3*YNN)))
