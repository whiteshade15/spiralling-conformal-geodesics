# find polynomial h (deg 3,4,5) realising a prescribed 2-jet of the Cotton-York tensor; write C coefficient table
import sympy as sp, itertools
x=sp.symbols('x0:3'); D=lambda f,i: sp.diff(f,x[i])
mons=[(a,b,c) for d in(3,4,5) for a in range(d+1) for b in range(d+1-a) for c in [d-a-b]]
idx=[(0,0),(0,1),(0,2),(1,1),(1,2),(2,2)]
co={}; h=sp.zeros(3)
for (i,j) in idx:
    e=0
    for m in mons:
        s=sp.Symbol('c_%d%d_%d%d%d'%(i,j,*m)); co[s]=(i,j,m); e+=s*x[0]**m[0]*x[1]**m[1]*x[2]**m[2]
    h[i,j]=h[j,i]=e
tr=h.trace(); lap=lambda f: sum(D(D(f,k),k) for k in range(3))
div=[sum(D(h[i,k],k) for k in range(3)) for i in range(3)]
Ric=sp.Matrix(3,3,lambda i,j: sp.expand((D(div[i],j)+D(div[j],i)-lap(h[i,j])-D(D(tr,i),j))/2))
Y=sp.zeros(3)
R=Ric.trace(); L=(Ric-sp.eye(3)*R/4).applyfunc(sp.expand)
for i in range(3):
    for j in range(3): Y[i,j]=sp.expand(sum(sp.LeviCivita(j,k,l)*D(L[i,l],k) for k in range(3) for l in range(3)))
lam,beta,q=1,1,4
X,Yy,Z=x
T={(2,2):lam*Z+sp.Rational(q,2)*(X**2-Yy**2),(0,2):-sp.Rational(lam,2)*X,(1,2):-sp.Rational(lam,2)*Yy}
eqs=[]
for (i,j),t in T.items():
    p=sp.Poly(sp.expand(Y[i,j]-t),*x)
    for m,c in p.terms():
        if (sum(m)<=1) or (i,j)==(2,2): eqs.append(c)
for (i,j),v in {(0,0):beta,(1,1):-beta,(0,1):0}.items():
    eqs.append(Y[i,j].subs({s:0 for s in x})-v)
sy=list(co); A,b=sp.linear_eq_to_matrix(eqs,sy)
# sparse-ish minimum norm solution over Q
A2=[];b2=[]
AA=A*A.T; 
piv=A.T.rref()[1]; A=A[list(piv),:]; b=b[list(piv),:]
sol=A.T*((A*A.T).LUsolve(b))
res=[sp.simplify(e.subs(dict(zip(sy,sol)))) for e in eqs]; assert all(r==0 for r in res)
rows=[(co[s],v) for s,v in zip(sy,sol) if v!=0]
print(len(rows),max(abs(float(v)) for _,v in rows))
with open('coef.h','w') as f:
    f.write('#define NT %d\nstatic const int TI[NT][5]={%s};\n'%(len(rows),','.join('{%d,%d,%d,%d,%d}'%(i,j,*m) for (i,j,m),_ in rows)))
    f.write('static const double TC[NT]={%s};\n'%','.join('%d.0/%d.0'%(v.p,v.q) for _,v in rows))
