# Cotton-York of left-invariant metrics: orthonormal frame, de^1 = -a1 e2^e3 etc. (a1,a2,a3 structure constants)
import sympy as sp
a=sp.symbols('a1:4'); E=range(3); eps=sp.LeviCivita
c=lambda k,i,j: eps(i,j,k)*a[k]           # [e_i,e_j]=c^k_ij e_k
G=lambda k,i,j: sp.Rational(1,2)*(c(k,i,j)-c(i,j,k)+c(j,k,i))  # nabla_{e_i} e_j = G^k_ij e_k
def riem(l,k,i,j): # <R(ei,ej)ek,el>
    return sum(G(m,j,k)*G(l,i,m)-G(m,i,k)*G(l,j,m)-c(m,i,j)*G(l,m,k) for m in E)
Ric=sp.Matrix(3,3,lambda j,k: sp.factor(sum(riem(i,k,i,j) for i in E)))
L=Ric-sp.eye(3)*Ric.trace()/4
nab=lambda k,i,l: -sum(G(m,k,i)*L[m,l]+G(m,k,l)*L[i,m] for m in E)
Y=sp.Matrix(3,3,lambda i,j: sp.factor(sum(eps(j,k,l)*nab(k,i,l) for k in E for l in E)))
print(Ric.subs(a[2],0).subs(a[1],0)); print(sp.factor(Y.det())); print('Berger/Nil a2=a3:',Y.subs(a[2],a[1]).applyfunc(sp.factor)); print('Nil',Y.subs({a[1]:0,a[2]:0}))
print('Sol',Y.subs({a[2]:0,a[1]:-a[0]}).applyfunc(sp.factor))
