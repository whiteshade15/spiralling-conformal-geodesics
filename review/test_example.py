"""(c) conventions of Y (conformal weight, Nil); example of Section 6: Y, DY, lambda, B by finite differences of my own Z; long-time averaged ODE vs run_spiral output."""
import numpy as np, re, sys
from geom import *
from scipy.integrate import solve_ivp
rng=np.random.default_rng(3); z=(0,0,0)
# conformal weight
t={(i,j,m):.3*rng.normal() for m in itertools.product(range(5),repeat=3) if 1<=sum(m)<=4 for i in range(3) for j in range(i,3)}
M=Metric(np.eye(3)*1.3,t,4); G=M.jet(np.zeros(3),4); om={m:np.array(LD(rng.normal()*.4)) for m in G}; om[z]=np.array(LD(1.7))
G2=mul(mul(om,om,4,',->'),G,4,',ij->ij'); a=cotton_york(G,None); b=cotton_york(G2,None)
print('Y(Om^2 g)*Om - Y(g):',float(abs(b[3]*om[z]-a[3]).max()),' |L change|',float(abs(b[2]-a[2]).max()))
nil=Metric(np.eye(3),{(1,1,(2,0,0)):1,(1,2,(1,0,0)):-1},2); q=cotton_york(nil,np.zeros(3)); print('Nil Y at 0:',np.diag(q[3]).astype(float),' DY!=0:',float(abs(q[4]).max()))
# their example
src=open(sys.argv[1]).read(); TI=eval(re.search(r'TI\[NT\]\[5\]=(\{.*?\});',src,re.S)[1].replace('{','[').replace('}',']')); TC=eval(re.search(r'TC\[NT\]=(\{.*?\});',src,re.S)[1].replace('{','[').replace('}',']'))
met=Metric(np.eye(3),{(i,j,(k,l,m)):c for (i,j,k,l,m),c in zip(TI,TC)},5)
g,Ga,L,Y,DY=cotton_york(met,np.zeros(3)); print('Y(0)=\n',np.round(Y.astype(float),12)); print('D_k Y_33',DY[:,2,2].astype(float),'D_kY_13',np.round(DY[:,0,2].astype(float),12),'D_kY_23',np.round(DY[:,1,2].astype(float),12))
def Z(v):
    q=v[:3]; N=np.array([v[3],v[4],1.]); g,Ga,L,Y,DY=[w.astype(float) for w in cotton_york(met,q)]; I=np.linalg.inv(g); N/=np.sqrt(N@g@N); YN=I@Y@N; s=N@Y@N; gr=np.einsum('kij,i,j->k',DY,N,N)
    dq=-(2*YN-5*s*N)/8; dN=(I@gr-(gr@N)*N)/8-np.einsum('kij,i,j->k',Ga,dq,N)
    k=np.array([v[3],v[4],1.]); c=N[2]; return np.r_[dq,(dN[:2]-dN[2]*k[:2])/c,-(gr@N)/8]
h=1e-4; B=np.array([(Z(h*e)-Z(-h*e))[:5]/(2*h) for e in np.eye(5)]).T
print('8B (order x,y,z,n1,n2)=\n',np.round(8*B,5)); print('eig 8B',np.round(np.linalg.eigvals(8*B),5))
# averaged ODE in lnkappa; start from run_spiral's 2nd printed row, z tuned
if len(sys.argv)>2:
    rows=[[float(w) for w in re.findall(r'[-+]?\d+\.?\d*(?:e[-+]?\d+)?',l.replace('k^4-k0^4',''))][:7] for l in open(sys.argv[2]) if l.startswith('t=')]
    r0=rows[0]; f=lambda s,v:(lambda d:np.r_[d[:5]/-d[5],np.exp(4*s)/-d[5]])(Z(v[:5]))   # s=ln kappa: ds/dtau=-dlnrho/dtau
    def nn(r): c=np.sqrt(1-r[5]**2-r[6]**2); return r[5]/c,r[6]/c
    s0,s1=np.log(r0[1]),np.log(rows[-1][1]); ev=lambda s,v:abs(v[2])-.03
    ev.terminal=True
    lo,hi=-.02,.02
    for _ in range(30):
        mid=(lo+hi)/2; S=solve_ivp(f,(s0,s1),[r0[2],r0[3],mid,*nn(r0),r0[0]],rtol=1e-8,atol=1e-10,events=ev)
        if S.y[2,-1]>0: hi=mid
        else: lo=mid
    S=solve_ivp(f,(s0,s1),[r0[2],r0[3],mid,*nn(r0),r0[0]],rtol=1e-9,atol=1e-11,dense_output=True)
    for r in rows:
        v=S.sol(np.log(r[1])); c=1/np.sqrt(1+v[3]**2+v[4]**2)
        print('kappa %7.3f  full: c=(%.4f,%.4f,%.4f) N=(%.4f,%.4f) t=%.4g | averaged (my Y): c=(%.4f,%.4f,%.4f) N=(%.4f,%.4f) t=%.4g'%(r[1],*r[2:7],r[0],*v[:3],v[3]*c,v[4]*c,v[5]))
