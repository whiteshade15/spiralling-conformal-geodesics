# Spiralling conformal geodesics: none in the timelike case, robust in dimension three

Cyrus White (whiteshade15), 31 December 2026.

Status tags: [P] proved here, [C] quoted from a source that was read, [S] quoted without access to the source, [R] remark, not used.

## 0. Setting and results

`L` is the Schouten tensor, `L = (Ric - R g/(2(n-1)))/(n-2)`, n >= 3; `L^` is L with one index raised. A (non-null) conformal geodesic, in a proper-time or arc-length parameter s, with unit velocity u, u.u = e (the scalar e is +1 or -1), a = D_u u, u.a = 0, solves

    D_u a = - e (a.a + L(u,u)) u + L^u        (e = +1)
    D_u a = (a.a - L(u,u)) u - L^u            (e = -1, signature -+...+)          (1)

(Tod, arXiv:1204.6151, eqs (11) and (14); Kaminski, arXiv:2509.00606, eq. (2)) [C]. These curves depend only on the conformal class, up to parametrisation. If g is of class C^{2,1} (so that L is Lipschitz) the solution is determined by (x,u,a) at one point.

Let g be a smooth metric and c:[0,S) -> M a solution of (1), maximal to the future. We say that c **spirals to p** if c(s) -> p as s -> S but c does not extend smoothly through p as a conformal geodesic. By Picard's theorem this means that (u,a) has no finite limit.

Friedrich asked (quoted in Tod's paper): if a conformal geodesic enters every neighbourhood of a point p, does it pass through p with finite limiting velocity and acceleration? Kaminski gave a Riemannian counterexample in dimension 3; his metric is flat to infinite order at p. He states, as a private communication of Tod and Dunajski and without details, that similar constructions give real-analytic metrics and work in every dimension. This corrected the paper of Cameron, Dunajski and Tod, J. Differential Geom. 128 (2024) 557, whose erratum (arXiv:2601.21201) speaks of a missing assumption of real-analyticity. Kaminski asked whether spirals are generic, whether an effective criterion in terms of a conformal invariant excludes them, and what happens in Lorentzian signature.

**Theorem A (timelike case, n >= 3).** Let (M,g) be Lorentzian, g of class C^{2,1}. A timelike conformal geodesic never spirals. More precisely, if it converges to a point p, then (u,a) converge to finite limits and the curve extends through p. If (M,g) is strongly causal, Friedrich's question has answer *yes* for timelike curves: a timelike conformal geodesic that enters every neighbourhood of p passes through p with finite velocity and acceleration; and a maximal one leaves every compact set.

**Theorem A' (any signature).** Let g be of class C^{2,1}. If a non-null conformal geodesic converges to p and has finite length with respect to some (then any) auxiliary Riemannian metric near p, it extends through p.

From now on n = 3, g is Riemannian and smooth. Let `Y_ij = eps_j^{kl} D_k L_il` be the Cotton-York tensor (symmetric, trace-free, divergence-free; its vanishing is conformal flatness). All conditions below are conformally invariant (Section 3.4).

**Theorem B (criterion).** If a conformal geodesic spirals to p, then there is a unit vector N at p with `Y(p)N = 0`. In particular det Y(p) = 0. If moreover Y(p) != 0, then N is the limit of u x a/|a| along the curve up to sign, `(D_X Y)(N,N) = 0` for all X orthogonal to N, and `(D_N Y)(N,N) >= 0` when N is that limit itself. (This last inequality only fixes the orientation; it is not a condition on p.)

**Theorem C (existence and robustness).** Let `Y(p)N = 0`, `(D_X Y)(N,N) = lambda <X,N>` for all X, `lambda != 0`, and suppose that the 5x5 matrix B of (9) (the linearisation at (p,N) of the averaged equations) has no eigenvalue on the imaginary axis. Then conformal geodesics spiral to p. The hypothesis persists, with p moving slightly, under perturbations of g small in C^5.

**Theorem D (density).** On any smooth 3-manifold, the metrics that satisfy the hypothesis of Theorem C at some point are dense in the C^2 topology (on compact sets) and open in the C^5 topology. There are explicit such metrics with polynomial coefficients near p. (So real-analyticity does not exclude spirals, as announced in Kaminski's paper.)

So spirals in dimension 3 are neither excluded by generic perturbation nor tied to flatness to infinite order; and they can only end at points where det Y = 0. For instance none exists for the left-invariant metrics on Nil or for Berger spheres that are not round, where Y is non-degenerate at every point [P, `scripts/homogeneous.py`]; Tod found no spirals there by integrating or bounding the equations.

## 1. Proof of Theorems A and A'

Write L^u for L(u,.) with index raised, and mu = u^a = u⊗a - a⊗u. Both forms of (1) read

    D_u a = - e (a.a) u - L(u,u) u + e L^u,      u.u = e, u.a = 0.

For e = 1, D_u mu = u ^ L^u is Lemma 1 of Kaminski's paper [C]; the point here is to read it, together with D_u u, as a linear system. Contracting mu with u gives mu(.,u) = u (a.u) - a (u.u) = - e a. So

    D_u u  = a = - e mu(., u),
    D_u mu = u ^ D_u a = e u ^ L^u.                                   (2)

Write the *last* u in each line as dx/ds, and multiply by ds:

    D u = - e mu(., dx),     D mu = e u ^ L^(dx).                      (3)

For a given curve x(.), this is a linear system for the pair (u,mu), whose coefficients (g, the Christoffel symbols and L, with one factor dx) are bounded near p by a constant times |dx|. [R: (u,mu) are the two non-zero components of the 3-tractor X^U^A, which is parallel along conformal geodesics, and (3) is the tractor connection on them. Tractors along timelike conformal geodesics were already used by Lübbe and Tod, arXiv:0710.5552, for a different purpose: extending a space-time beyond the end of an incomplete curve.]

*Finite length implies extension.* If the curve converges to p with finite coordinate length, the linear system (3), parametrised by coordinate length l in [0,l*), has bounded coefficients (for this g of class C^2 is enough). By Gronwall (u,mu) is bounded, hence Lipschitz in l, hence convergent: u -> u*, mu -> mu*. By continuity u*.u* = e, so u* is not 0, and a = - e mu(.,u) converges too. As u -> u* is not 0 and the length is finite, s stays finite; by Picard's theorem (g is C^{2,1}) the solution extends through p. This proves A'. []

The analytic core of this argument is verified in Lean 4, in coordinates: `lean/Spiral/Timelike.lean`, theorems `velocity_acceleration_converge` (A') and `timelike_no_spiral`. Hypotheses: g, the Christoffel symbols and L bounded along the curve; g convergent along it; coordinate speed dominated by the derivative of a function bounded above (this is the finite length) or, in the timelike case, |u_i| <= K u_0 with bounded time coordinate; u.u = e, u.a = 0 and equation (1). Conclusion: (u,a) converges, and u*.u* = e. Not formalised: that s stays finite, the extension by Picard's theorem, the choice of coordinates near p, and the strongly causal case.

*Timelike curves have finite length.* Suppose c is timelike and c(s) -> p. Choose coordinates (t,y) near p in which g(p) is Minkowski. In a small neighbourhood every causal vector satisfies |dy| <= 2|dt| with dt != 0. So t is monotone along c for s near S, converges to t(p), and the coordinate length is at most 3|t(p)-t(s0)|, finite. A' applies. []

*Strongly causal case.* A future-inextendible causal curve cannot be totally or partially imprisoned in a compact set of a strongly causal space-time (Hawking-Ellis, Prop. 6.4.7) [cited from memory of the standard statement, S]. Suppose c is maximal and imprisoned, totally or partially, in a compact set. Then c is not future-inextendible, that is c(s) -> p for some p, and by the first part it extends as a solution of (1): contradiction with maximality. If c enters every neighbourhood of p, then p is in the closure of c. By strong causality p has arbitrarily small neighbourhoods that c meets in one connected piece only; so either p lies on c, or c(s) -> p at one end, where the extension goes through p. []

[R] Strong causality is needed for the second statement: in a flat Lorentzian torus a dense timelike straight line is a conformal geodesic, enters every neighbourhood and misses most points.

[R] *The causal character is essential.* On R^4 take `-dT^2 + g_h`, where g_h is Kaminski's metric (his eq. (25)) with h = -k instead of -k/2. The slice T=0 is totally geodesic, the Ricci tensor of the product is that of g_h, and in dimension 4 the trace-free part of L is half that of Ric; so v^L^v = (1/2) v^Ric^v = k v^M^v on the plane z=0, and Kaminski's curve is a *spacelike* spiralling conformal geodesic. Its length is infinite, in accordance with A'.

## 2. Spirals are shrinking circles (Riemannian case)

**Lemma 1.** If c spirals to p in a Riemannian metric, then S = infinity, kappa = |a| -> infinity, and the length is infinite.
*Proof.* (1) gives d kappa/ds = L(u,e), e = a/|a| (Tod) [C]; it is bounded near p. If S were finite, c would have finite length and would extend by A'. So S = infinity. If kappa(s_n) stayed bounded along some s_n -> infinity, a subsequence of (c,u,a)(s_n) would converge to (p,u0,a0); by continuous dependence c(s_n + s) would converge, for small s, to a non-constant curve, but c(s_n+s) -> p. []

## 3. Averaging (n = 3)

### 3.1 Variables
Put rho = 1/kappa, conformal time dt = kappa ds, e = a/kappa, N = u x e. From here on the letter e is this vector. Along the curve (covariant derivatives of vectors)

    x' = rho u,  u' = e,  e' = -u + rho^2 L(u,N) N,  N' = - rho^2 L(u,N) e,  rho' = - rho^3 L(u,e).     (4)

(Here D_u u = a gives u' = e; D_u e follows from (1).) The right-hand side is smooth on F x [0,rho0), F the orthonormal frame bundle, including rho = 0, where it is the rotation of (u,e).

### 3.2 Adapted scales
In dimension 3, Riem is determined by L. For each q choose `g_q = exp(2 f_q) g` with f_q(q)=0, df_q(q)=0, Hess f_q(q) = L(q), smoothly in q. As `L_new = L - Hess f + df⊗df - |df|^2 g/2`, L of g_q vanishes at q, so Riem(g_q) vanishes at q, and in g_q-normal coordinates y at q

    g_q = delta + h_3 + h_4 + O(|y|^5),  h_k homogeneous of degree k.        (5)

### 3.3 The centre of a small circle
Given a state (x,u,a), i.e. the 2-jet of a curve, take its osculating Euclidean circle in the coordinates y of g_q: it has a centre c_q in R^3, a unit normal N_q and a curvature kappa_q. We have c_q = y_q(x) + rho e + O(rho^2), smooth in all variables. By the implicit function theorem, for rho small there is a unique q near x with c_q = 0. This defines smooth functions q, N (at q), rho_q = 1/kappa_q (all in the scale g_q, which agrees with g at q to first order), and a phase phi. For rho small, (q,N,phi,rho_q) is a chart on F x [0,rho0), with q = x + O(rho). We write rho for rho_q from now on.

**Lemma 2.** In this chart
    q' = O(rho^4),  DN/dt = O(rho^3),  rho' = O(rho^4),  phi' = 1 + O(rho^2).
*Proof.* Work in coordinates y of g_q for the current q. The curve is at |y| = O(rho). By (5), L = O(rho), Christoffel symbols are O(rho^2), h = O(rho^3). For a Euclidean circle c_q, N_q, kappa_q are constant. The unparametrised equation in the metric g_q differs from the flat one by a third-order term; inserting the above orders, d mu/ds = O(rho) for the flat bivector mu = u^a of the curve, whose size is 1/rho, up to the derivative of terms of size O(rho^2) (see (7)). Per unit t (ds = rho dt) mu changes by O(rho^2), which is O(rho^3) relative to its size. This gives N' = O(rho^3), kappa'/kappa = O(rho^3), so rho' = O(rho^4), and c_q' (q fixed) = O(rho^4). It remains to let q move. Since c_q = 0 is kept, `(d_q c_q) q' = - (c_q)'|_{q fixed}`, and d_q c_q = -1 + O(rho). So q' = O(rho^4) and to leading order q' = c_q'|_{q fixed}. Let N be transported by the connection of g_q at q: moving q by xi changes coordinates by a field W with L_W delta = 2 omega delta + O(|xi| |y|^2). Here omega(0) = 0 and d omega(0) = 0: f_{q'} relative to the base metric g_q has zero differential at q', and Hessian L_{g_q}(q') = O(|q'-q|), so its differential at q is O(|q'-q|^2). So W is -xi plus an infinitesimal rotation plus O(|y|^3)|xi|. With parallel frames the rotation is zero. So the change of gauge alters N and log rho by O(rho)|xi| = O(rho^5), and c by O(rho)|xi| as well.

For the phase: f_q = O(|y|^2) and df_q = O(|y|), so kappa ds is the same for g and g_q up to a factor 1 + O(rho^2). In g_q, (4) with L = O(rho) shows that (u,e) turns at the rate 1 + O(rho^3) relative to frames whose own rotation (Christoffel symbols times rho) is O(rho^3), and replacing g_q by delta costs O(rho^3). So phi' = 1 + O(rho^2). []

### 3.4 The averaged equations
Integrate the rates over one turn. The pointwise rates of N and ln rho are O(rho^3) and the result will be O(rho^4), so errors must be counted in absolute size. For the rates of N and ln rho, replacing the true rate by the first-order effect of h_3 + h_4 along the fixed circle of centre 0, radius rho, normal N, traversed with phi' = 1, costs:
- freezing the variables during a turn: O(rho^3).O(rho^3) = O(rho^6);
- the terms h_5 and higher: O(rho^5); terms quadratic in h: O(rho^6);
- phi' - 1 = O(rho^2) times O(rho^3): O(rho^5);
- the motion of the gauge: O(rho^5).

All are O(rho^5). For q the rate is O(rho^4), and the errors are O(rho^5), the largest coming from h_5 and from d_q c_q = -1 + O(rho).

**Lemma 3 (exact computation, `scripts/averaged_drift.py`).** For g = delta + h_3 + h_4 and the circle of radius r, centre 0, normal N, the change over one turn at first order in h is

    Delta c = -(pi/4) r^4 (2 Y N - 5 Y(N,N) N),
    kappa Delta N = (pi/4) r^3 [grad Y(N,N)]^T,
    Delta kappa = (pi/4) r^3 (D_N Y)(N,N),                      (6)

with Y and DY at 0, N constant in the gradient, and T the part orthogonal to N.
*Proof.* Both sides are linear in h and rotation-covariant, so it suffices to take N = e_3 and h a monomial of degree 3 or 4 in one component: 60 + 90 cases, each an integral of a trigonometric polynomial, done exactly. The first-order equation: from Kaminski's form of the equation for unparametrised curves, D_v (v^b/|v|^3) = v^L^v/|v| with v = dx/dl, b = D_v v; for a curve parametrised by Euclidean length, with mu the Euclidean bivector,

    d/dl [ mu (1 - (3/2) h(v,v)) + v ^ Gamma(v,v) ] + Gamma(v).mu = v ^ L^v + O(h^2),       (7)

from which mu' is read off; then kappa' = a.q/kappa and c' = q/kappa^2 - 2 kappa' a/kappa^3, where mu' = v^q, q.v = 0, c = x + a/kappa^2. []

In terms of the rates per unit t this says that the averages are

    <q'> = -(rho^4/8)(2 Y N - 5 Y(N,N) N) + O(rho^5),
    <DN/dt> = (rho^4/8) [grad Y(N,N)]^T + O(rho^5),
    <rho'> = -(rho^5/8) (D_N Y)(N,N) + O(rho^6).                 (8)

These are, up to the errors, the equations of motion of the Hamiltonian H(x,p) = -(1/8) Y(p,p)/|p|^5 on T*M, p = kappa N, in the time t. H is conformally invariant. A Hamiltonian is to be expected: in dimension 3 conformal geodesics are the extremals of the total torsion (Kruglikov, Matveev, Steneker, arXiv:2412.04890, Theorem 1) [C]; numerically the total torsion of a small circle is -2 pi H to leading order (`review/test_torsion.py`) [R]. As g_q and g agree at q to first order and Y is a conformally covariant tensor in dimension 3, Y and DY may be computed in g itself. In particular the conditions in Theorems B and C are conformally invariant once Y(p)N = 0. So is the hyperbolicity of B: H is an invariant function on T*M, so its flow on the space of rays is invariant up to a positive change of time, which multiplies the linearisation at a zero by a positive constant.

**Lemma 4 (one averaging step).** There is a change of variables, N~ = N + O(rho^3), rho~ = rho + O(rho^4), q~ = q + O(rho^4), smooth down to rho = 0, after which q, N, rho satisfy (8) pointwise and not only on average.
*Proof.* Write z' = rho^3 a_3(phi,z) + rho^4 a_4(phi,z) + O(rho^5) for z = (q,N), and rho'/rho the same way. The mean of a_3 over phi is zero, because by Lemma 3 the change over one turn has no rho^3 term. Subtract rho^3 A_3 + rho^4 A_4, with dA_3/dphi = a_3 and dA_4/dphi = a_4 - <a_4>. The new errors are rho^3 dA_3/dphi (phi' - 1) = O(rho^5) and rho^3 d_z A_3 z', (rho^3)' A_3 = O(rho^6). []

## 4. Proof of Theorem B
By Lemma 1 rho -> 0, so the variables of Section 3 can be used for large t, and q -> p. From (8) |rho'| <= C rho^5, so rho^-4 grows at most linearly in t and tau = integral of rho^4 dt diverges. In the time tau, dz/dtau = Z(z) + O(rho), z = (q,N) in the unit tangent bundle, Z the field in (8). Take tau_n -> infinity; by compactness a subsequence of z(tau_n + .) converges locally uniformly to a solution z* of dz/dtau = Z(z), and q* = p constant. So 2 Y N* - 5 Y(N*,N*) N* = 0 for all tau. The scalar product with N* gives Y(N*,N*) = 0, so Y(p)N* = 0.

If Y(p) != 0, its kernel is a line, because Y is trace-free; so N* is constant, so [grad Y(N*,N*)]^T = 0. The limit set of N(tau) is connected and contained in {N0,-N0}, so N -> N* . Then d ln rho/dtau -> -(1/8)(D_N Y)(N,N) at (p,N*); as rho -> 0, this number is <= 0. []

## 5. Proof of Theorem C
Replacing N by -N changes the sign of lambda (Y(p,p)/|p|^5 is even in p, and D_N odd), and corresponds to running the curve backwards. So let lambda > 0. The point z0 = (p,N) is a zero of Z. Let coordinates z in R^5 be centred there:

    dz/dtau = B z + O(|z|^2) + O(rho),   d ln rho/dtau = -lambda/8 + O(|z|) + O(rho),  B = DZ(z0).    (9)

phi and z, rho form a smooth non-autonomous system, all estimates uniform in phi. B is hyperbolic. Split z = (s,w) into stable and unstable parts with adapted norms: for some b > 0, d|s|/dtau <= -b|s| + C(|z|^2+rho) and d|w|/dtau >= b|w| - C(|z|^2+rho). Fix eta small, then rho0 << eta. In the box |s| <= eta, |w| <= eta, 0 < rho <= rho0: rho decreases, at least like exp(-lambda tau/16); where |s| = eta the flow points inward; where |w| = eta strictly outward. Fix s(0), rho(0) = rho0, phi(0). If every w(0) in the closed ball |w| <= eta led to an exit, the exit point (always on |w| = eta, transversal, so continuous in w(0)) would define a retraction of the ball on its boundary sphere: impossible. (If the unstable space were 0 there is nothing to prove; here it is not, see below.) So some solution stays in the box for ever. Along it rho -> 0. Its limit set, as in Section 4, consists of complete solutions of dz/dtau = Z(z) in the small box, and by hyperbolicity the only one is z = 0. So q -> p, N -> N0, rho -> 0, and x = q + O(rho) -> p. In the time s the curve exists for ever, since ds = rho dt = rho^-3 dtau; kappa -> infinity, so it does not extend through p: it spirals.

*Persistence.* z0 is a non-degenerate zero of Z, which depends on 4 derivatives of the metric; B depends on 5. If g moves little in C^5, Z moves little in C^1, the zero persists (as a zero of Z: YN = 0 and [grad Y(N,N)]^T = 0) with hyperbolic B and lambda > 0. []

*Structure of B* [P; the example is computed in `scripts/linearisation.py`]. d Y(N,N) = lambda N.dx at z0, and Y(N,N) = 0 is invariant, with transverse eigenvalue 3 lambda/8 > 0. On the contact plane N.dx = 0 the canonical 2-form is multiplied at the rate -lambda/8, so the other four eigenvalues form two pairs of sum -lambda/8. So there are always at least two stable directions. [R] If the four have negative real part, only one parameter has to be tuned for each choice of the others; that the spirals then form a hypersurface would need a centre-stable manifold theorem, not proved here.

## 6. Proof of Theorem D
*Jets.* The map h_3 -> Y(0) has rank 5 (all symmetric trace-free tensors) and h_4 -> DY(0) has rank 12 (all trace-free, divergence-free ones) [exact ranks in `averaged_drift.py`].

*Example.* `scripts/jet.py` finds, by exact linear algebra over Q, a polynomial h of degrees 3 to 5 whose linearised Cotton-York tensor satisfies, with (x,y,z) coordinates,

    Y_33 = z + 2(x^2-y^2) + O(3),  Y_13 = -x/2 + O(2),  Y_23 = -y/2 + O(2),  Y(0) = diag(1,-1,0).

Terms quadratic in h enter Y at order |x|^3 only. So for g = delta + h the hypothesis holds at p = 0, N = e_3, lambda = 1. In units of tau/8, B is the direct sum of [[1,-2],[4,-2]] and [[1,2],[-4,-2]] on (x,N_1), (y,N_2), and of (3) on z. Eigenvalues: -1/2 ± i sqrt(23)/2, twice, and 3. All conditions hold.

*Density.* Let (M,g) and a point p be given. In coordinates y of g_p (Section 3.2), g_p = delta + k, k = O(|y|^3) smooth. Put g_p' = delta + k + chi(y/eps)(h - k), chi a cut-off equal to 1 near 0. The difference is O(|y|^3) with derivatives of order j of size O(eps^(3-j)), so it is O(eps) in C^2, and near p the metric is delta + h. Undo the conformal factor. Openness in C^5 is Theorem C. []

## 7. Numerical illustration (not used in the proofs)
`scripts/run_spiral.sh` integrates the full non-linear equations for the metric of Section 6 (DOP853 tableau, fixed step) and finds the one free parameter by bisection. Predicted: kappa^4 grows at the rate lambda/2 = 0.5 per unit t. Found: 0.4996 from kappa = 4 to 16. The averaged linear system predicts, at kappa = 16, centre (x,y) = (-0.0259,-0.0142), N = (-0.0163,0.0176); the integration gives (-0.0259,-0.0140), (-0.0162,0.0177). The range is only a factor 4 in kappa; the limit is given by the proof, not by the computation.

## 8. What is not covered
- Dimension >= 4, Riemannian or spacelike: the Weyl tensor acts at lower order. Only A' applies.
- Spacelike curves in Lorentzian dimension 3.
- Points with lambda = 0, or B not hyperbolic, or Y(p) = 0: Theorem B gives a necessary condition only. (Kaminski's example has Y(p) = 0.)
- Density in C^3 or finer topologies, and whether every metric with det Y of both signs has spirals.
