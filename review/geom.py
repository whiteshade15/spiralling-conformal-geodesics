"""Independent referee tools: jets of polynomial metrics (any dimension / signature), geometry by truncated
power series.  Nothing is taken from ../scripts."""
import numpy as np, itertools
from math import comb
LD = np.longdouble

class Metric:
    """g_ij(x) = g0_ij + sum over monomials c * x^m"""
    def __init__(s, g0, terms, deg):
        n = len(g0); s.n = n; s.deg = deg
        s.ms = [m for m in itertools.product(range(deg + 1), repeat=n) if sum(m) <= deg]
        s.ix = {m: k for k, m in enumerate(s.ms)}
        s.C = np.zeros((len(s.ms), n, n), dtype=LD)
        s.C[s.ix[(0,) * n]] = np.array(g0, dtype=LD)
        for (i, j, m), c in terms.items():
            s.C[s.ix[m], i, j] += LD(c)
            if i != j: s.C[s.ix[m], j, i] += LD(c)
        s.M = np.array(s.ms)
        s.B = np.array([[comb(a, b) for b in range(deg + 1)] for a in range(deg + 1)], dtype=LD)
    def jet(s, x, order):
        """Taylor coefficients of g at x: dict multiindex -> matrix (coefficient of dx^m)"""
        n = s.n; x = np.asarray(x, dtype=LD)
        P = np.ones((n, s.deg + 1), dtype=LD)
        for k in range(1, s.deg + 1): P[:, k] = P[:, k - 1] * x
        out = {}
        for m in itertools.product(range(order + 1), repeat=n):
            if sum(m) > order: continue
            w = np.ones(len(s.ms), dtype=LD)
            for a in range(n):
                e = s.M[:, a] - m[a]
                w = w * np.where(e >= 0, s.B[s.M[:, a], min(m[a], s.deg)] * P[a][np.maximum(e, 0)], 0)
            out[m] = np.tensordot(w, s.C, axes=(0, 0))
        return out

# truncated power series with tensor coefficients: dict multiindex -> array
def mul(A, B, order, sub):
    R = {}
    for ma, a in A.items():
        for mb, b in B.items():
            if sum(ma) + sum(mb) <= order:
                m = tuple(p + q for p, q in zip(ma, mb)); v = np.einsum(sub, a, b)
                R[m] = R[m] + v if m in R else v
    return R
def add(*tt):
    R = {}
    for c, A in tt:
        for m, a in A.items(): R[m] = R[m] + c * a if m in R else c * a
    return R
def der(A, n):
    """new FIRST index = derivative"""
    R = {}
    for m, a in A.items():
        a = np.asarray(a)
        for k in range(n):
            if m[k]:
                mm = tuple(q - (i == k) for i, q in enumerate(m))
                if mm not in R: R[mm] = np.zeros((n,) + a.shape, dtype=LD)
                R[mm][k] += m[k] * a
    return R
def tr(A, sub): return {m: np.einsum(sub, a) for m, a in A.items()}
def inv_ld(M):
    M = np.array(M, dtype=LD); X = np.linalg.inv(M.astype(float)).astype(LD); I = np.eye(len(M), dtype=LD)
    for _ in range(3): X = X.dot(2 * I - M.dot(X))
    return X
def det_ld(M):
    M = np.array(M, dtype=LD); n = len(M)
    if n == 1: return M[0, 0]
    return sum((-1) ** j * M[0, j] * det_ld(np.delete(M[1:], j, 1)) for j in range(n))
def inverse_series(G, order, n):
    z = (0,) * n; I0 = inv_ld(G[z]); H = {m: a for m, a in G.items() if m != z and sum(m) <= order}
    R = {z: I0}; T = {z: I0}
    for k in range(order):                               # T -> -I0 H T
        T = mul({z: -I0}, mul(H, T, order, 'ij,jk->ik'), order, 'ij,jk->ik'); R = add((1, R), (1, T))
    return R
def connection(G, order, n):
    """Gamma[k,i,j], series up to order-1"""
    d = der(G, n)
    low = add((LD(.5), tr(d, 'ikj->kij')), (LD(.5), tr(d, 'jki->kij')), (LD(-.5), d))
    return mul(inverse_series(G, order, n), low, order - 1, 'kl,lij->kij')
def schouten(G, order, n):
    """lower Schouten tensor, series up to order-2"""
    Ga = connection(G, order, n); o = order - 2; d = der(Ga, n)
    Ric = add((1, tr(d, 'kkij->ij')), (-1, tr(d, 'jkik->ij')),
              (1, mul(Ga, Ga, o, 'kkl,lij->ij')), (-1, mul(Ga, Ga, o, 'kjl,lik->ij')))
    Ric = {m: a for m, a in Ric.items() if sum(m) <= o}
    I = inverse_series(G, o, n); S = mul(I, Ric, o, 'ij,ij->')
    return add((LD(1) / (n - 2), Ric), (-LD(1) / (2 * (n - 1) * (n - 2)), mul(S, G, o, ',ij->ij')))
def LC():
    e = np.zeros((3, 3, 3), dtype=LD)
    for p in itertools.permutations(range(3)): e[p] = round(np.linalg.det(np.eye(3)[list(p)]))
    return e
def cotton_york(met, x, orient=1):
    """g, Gamma, L, Y_ij = eps_j^{kl} D_k L_il, D_k Y_ij (k first) at x ; met: Metric or a jet dict of order 4"""
    n = 3; G = met if isinstance(met, dict) else met.jet(x, 4); z = (0, 0, 0)
    L = schouten(G, 4, n); Ga = connection(G, 4, n)
    cov = lambda T, o: {m: a for m, a in add((1, der(T, n)), (-1, mul(Ga, T, o, 'mki,mj->kij')), (-1, mul(Ga, T, o, 'mkj,im->kij'))).items() if sum(m) <= o}
    DL = cov(L, 1)                                       # DL[k,i,l]
    g0 = G[z]; I0 = inv_ld(g0); e = LC() * orient; d0 = det_ld(g0); dG = der(G, n)
    sd = {z: 1 / np.sqrt(d0)}
    for k in range(3):
        m = tuple(int(i == k) for i in range(3)); sd[m] = -LD(.5) * np.einsum('ij,ij->', I0, dG[z][k]) / np.sqrt(d0)
    eps = mul(sd, mul(G, {z: e}, 1, 'ja,akl->jkl'), 1, ',jkl->jkl')   # eps_j^{kl}
    Y = mul(eps, DL, 1, 'jkl,kil->ij')
    return g0, Ga[z], L[z], Y[z], cov(Y, 0)[z]

def geom2(met, x):
    """g, g^-1, Gamma, L (lower) at x from the 2-jet"""
    n = met.n; G = met.jet(x, 2); z = (0,) * n; g = G[z]; I = inv_ld(g)
    d1 = np.zeros((n, n, n), dtype=LD); d2 = np.zeros((n,) * 4, dtype=LD)
    for a in range(n):
        d1[a] = G[tuple(int(i == a) for i in range(n))]
        for b in range(n):
            d2[a, b] = G[tuple(int(i == a) + int(i == b) for i in range(n))] * (2 if a == b else 1)
    low = LD(.5) * (np.einsum('ikj->kij', d1) + np.einsum('jki->kij', d1) - d1)
    Gam = np.einsum('kl,lij->kij', I, low)
    dlow = LD(.5) * (np.einsum('mikj->mkij', d2) + np.einsum('mjki->mkij', d2) - d2)
    dI = -np.einsum('ka,mab,bl->mkl', I, d1, I)
    dG = np.einsum('mkl,lij->mkij', dI, low) + np.einsum('kl,mlij->mkij', I, dlow)
    Ric = np.einsum('kkij->ij', dG) - np.einsum('jkik->ij', dG) + np.einsum('kkl,lij->ij', Gam, Gam) - np.einsum('kjl,lik->ij', Gam, Gam)
    S = np.einsum('ij,ij->', I, Ric)
    return g, I, Gam, (Ric - S * g / (2 * (n - 1))) / (n - 2)

def gbs(f, y, H, kmax=8):
    """one Gragg-Bulirsch-Stoer step (extrapolated midpoint), order 2*kmax"""
    T = []; ns = [2 * (k + 1) for k in range(kmax)]; f0 = f(y)
    for k, nn in enumerate(ns):
        h = H / nn; a = y; b = y + h * f0
        for _ in range(nn - 1): a, b = b, a + 2 * h * f(b)
        row = [LD(.5) * (a + b + h * f(b))]
        for j in range(k): row.append(row[j] + (row[j] - T[k - 1][j]) / ((LD(nn) / ns[k - 1 - j]) ** 2 - 1))
        T.append(row)
    return T[-1][-1]
