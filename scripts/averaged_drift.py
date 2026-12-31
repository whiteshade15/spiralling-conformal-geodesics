#!/usr/bin/env python3
"""Exact check of the averaged drift (PROOF.md, Lemma 3), no randomness.
g = delta + h, h a monomial of degree 3 or 4 in one component: all 60 + 90 cases (the claim is linear in h).
Circle of radius r, centre 0, normal N = e3.  Expected last line: ALL 150 CASES OK ; ranks 5 12"""
import sympy as sp, sys
from multiprocessing import Pool
x=sp.symbols('x0:3'); r,t=sp.symbols('r t',positive=True); D=lambda f,i: sp.diff(f,x[i]); E3=range(3)
def cotton(h):
    G=[[[(D(h[k,j],i)+D(h[k,i],j)-D(h[i,j],k))/2 for j in E3] for i in E3] for k in E3]
    Ric=sp.Matrix(3,3,lambda i,j: sp.expand(sum(D(G[k][i][j],k)-D(G[k][i][k],j) for k in E3)))
    L=(Ric-sp.eye(3)*Ric.trace()/4).applyfunc(sp.expand)
    Y=sp.Matrix(3,3,lambda i,j: sp.expand(sum(sp.LeviCivita(j,k,l)*D(L[i,l],k) for k in E3 for l in E3)))
    return G,L,Y
w=lambda p,q: p*q.T-q*p.T
def mean_int(e):            # exact integral over [0,2pi] of a trigonometric polynomial
    z=sp.Symbol('z'); e=sp.expand(sp.sympify(e).subs({sp.cos(t):(z+1/z)/2,sp.sin(t):(z-1/z)/(2*sp.I)}))
    return sp.expand(2*sp.pi*e.coeff(z,0))
def case(arg):
    i0,j0,m=arg; h=sp.zeros(3); h[i0,j0]=h[j0,i0]=x[0]**m[0]*x[1]**m[1]*x[2]**m[2]
    G,L,Y=cotton(h); assert (Y-Y.T).applyfunc(sp.expand)==sp.zeros(3) and sp.expand(Y.trace())==0
    pos=sp.Matrix([r*sp.cos(t),r*sp.sin(t),0]); v=pos.diff(t)/r; a=-pos/r**2; kap=1/r
    on=lambda e: sp.sympify(e).subs(dict(zip(x,pos)),simultaneous=True)
    Go=[[[on(G[k][i][j]) for j in E3] for i in E3] for k in E3]; Lo=L.applyfunc(on); ho=h.applyfunc(on)
    mu=w(v,a); gvv=sp.Matrix([sum(Go[k][i][j]*v[i]*v[j] for i in E3 for j in E3) for k in E3])
    Gv=sp.Matrix(3,3,lambda k,j: sum(Go[k][i][j]*v[i] for i in E3))
    P=mu*(-sp.Rational(3,2)*(v.T*ho*v)[0])+w(v,gvv)
    dmu=w(v,Lo*v)-Gv*mu-mu*Gv.T-P.diff(t)/r          # rate of the flat bivector u^a
    q=dmu.T*v; dk=(a.T*q)[0]/kap; dc=q/kap**2-2*dk*a/kap**3
    J=lambda e: sp.expand(r*mean_int(e))
    got=[J(e) for e in dc]+[J(dk),J(dmu[1,2]),J(dmu[2,0])]   # dmu_23, dmu_31 = kappa*dN_1, kappa*dN_2
    y0=lambda e: sp.sympify(e).subs({s:0 for s in x}); c=sp.pi/4
    want=[-c*r**4*(2*y0(Y[i,2])-(5*y0(Y[2,2]) if i==2 else 0)) for i in E3]
    dY=[y0(D(Y[2,2],k)) for k in E3]; want+=[c*r**3*dY[2],c*r**3*dY[0],c*r**3*dY[1]]
    ok=all(sp.simplify(g-e)==0 for g,e in zip(got,want))
    jet=[y0(Y[i,j]) for i,j in((0,0),(0,1),(0,2),(1,1),(1,2),(2,2))]+[y0(D(Y[i,j],k)) for i,j in((0,0),(0,1),(0,2),(1,1),(1,2),(2,2)) for k in E3]
    return ok,sum(m),jet
if __name__=='__main__':
    A=[(i,j,(a,b,d-a-b)) for d in(3,4) for a in range(d+1) for b in range(d+1-a) for i in E3 for j in range(i,3)]
    with Pool() as p: R=p.map(case,A,chunksize=4)
    bad=[a for a,z in zip(A,R) if not z[0]]; print('bad',bad)
    k3=sp.Matrix([z[2][:6] for z in R if z[1]==3]).rank(); k4=sp.Matrix([z[2][6:] for z in R if z[1]==4]).rank()
    print('ALL %d CASES %s ; ranks %d %d'%(len(A),'FAIL' if bad else 'OK',k3,k4))
