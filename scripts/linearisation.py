#!/usr/bin/env python3
"""Matrix 8B of PROOF.md (9) for the 2-jet of Section 6, its eigenvalues, and the linear prediction of Section 7."""
import sympy as sp, numpy as np
from scipy.linalg import expm
x,y,z,n1,n2,lam=sp.symbols('x y z n1 n2 lam'); X=[x,y,z]
Y=sp.Matrix([[1,0,-lam*x/2],[0,-1,-lam*y/2],[-lam*x/2,-lam*y/2,lam*z+2*(x**2-y**2)]])  # first-order terms of Y_11,Y_12,Y_22 do not enter 8B
N=sp.Matrix([n1,n2,1]); f=(N.T*Y*N)[0]; V=-(2*Y*N-5*f*N); W=sp.Matrix([sp.diff(f,t) for t in X])
F=[W[i]-(W.T*N)[0]*N[i] for i in(0,1)]; Z=[x,n1,y,n2,z]
B8=sp.Matrix([V[0],F[0],V[1],F[1],V[2]]).jacobian(Z).subs({t:0 for t in Z}); print(B8.tolist())
print(B8.subs(lam,1).eigenvals())
J=np.array(B8.subs(lam,1)[:4,:4],float); z0=[.05,.02,.03,-.03]
for k in(8,16): print('kappa',k,'(x,N1,y,N2) =',np.round(expm(J*np.log(k/4))@z0,4))
