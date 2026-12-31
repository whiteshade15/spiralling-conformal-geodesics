# Referee report on PROOF.md and SECTION1-NEW.md (31 December 2026)

**Verdict.** No blocking error found. Theorems A, A', B, C, D stand, with the small corrections below. The new Section 1 stands in both signatures and should replace the tractor version.

| Statement | Proof stands? | Remark |
|---|---|---|
| A (timelike) | yes | regularity: C^2 is enough for existence (Peano), not for Picard/uniqueness (F1) |
| A' (any signature) | yes, by both proofs | same remark |
| B (criterion) | yes | the sign clause has no content as written (F3); "kernel is a line" is the same as Y(p) != 0 |
| C (existence, persistence) | yes | depends on (8), confirmed independently |
| D (density C^2, openness C^5) | yes | the claim around real-analytic examples needs credit (F2) |

## 1. Errors

### Blocking
None.

### To fix
- **F1. Regularity (Section 0, Theorem A, end of "Finite length implies extension"; also SECTION1-NEW last lines).** For g of class C^2, L is only continuous in x, so (1) is not Lipschitz: Picard does not apply and "the solution is determined by (x,u,a)" is false in general. Fix: assume g in C^{2,1} (or C^3); or keep C^2, replace Picard by Peano, and say "extends as a solution, perhaps not uniquely".
- **F2. Missing credit (Section 0 paragraph on Kaminski; sentence after Theorem D; "hence real-analytic ones").** Kaminski writes (abstract, p. 1, end of Section 1, footnotes 1 and 2) that his example can be modified into a *real-analytic* one, and similar ones in arbitrary dimension, by private communication of Tod (and Dunajski), without proof. PROOF.md only says "not real-analytic", and presents independence from infinite flatness as new. Fix: quote this, and claim only a proof, explicit polynomial metrics and robustness. Cite also the erratum of Cameron-Dunajski-Tod (arXiv:2601.21201), which mentions a "missing assumption of real-analyticity": the analytic examples here show that this assumption alone would not save the theorem.
- **F3. Theorem B, "(D_N Y)(N,N) >= 0 for the N of the correct sign".** The expression is odd in N, so one of N, -N always satisfies it: no necessary condition on p. Fix: "and (D_N Y)(N,N) >= 0 where N = lim u x e is the limit normal of the spiral; so if this number is not 0 it fixes the orientation". Since Y is trace-free, a kernel of dimension 2 is impossible: replace "if the kernel is a line" by "if Y(p) != 0".
- **F4. Section 3.4, error budget.** "Frozen up to O(rho^3); so up to relative errors O(rho)" does not suffice as written: the pointwise rate of N is rho^3 and the answer is rho^4, so a relative error O(rho) *of the rate* would be as large as the answer. The conclusion is right, because the errors are absolute: in N' they are rho^6 (freezing), rho^5 (h_5), rho^6 (quadratic in h), rho^5 (phi' - 1 = O(rho^2) times rho^3), rho^5 or less (moving gauge). Write this list; in ln rho the same, in q one power less is needed.
- **F5. Lemma 2, phi' = 1 + O(rho^2) is stated and used in Lemma 4, but not proved.** An error O(rho) there would spoil Lemma 4. Proof to add: f_q = O(|y|^2), df_q = O(|y|), so kappa_g ds_g = kappa_{g_q} ds_{g_q} (1 + O(rho^2)); h and Gamma contribute O(rho^3); the reference frame turns at the rate O(rho^3).
- **F6. Structure of B, tag "[P, by the script for the example]".** No script in `scripts/` computes B, its eigenvalues, or the linear prediction of Section 7. The values are correct (hand computation, and `relecture/test_example.py`). Fix: add a script or drop the words. The general argument given there is a complete proof, except the last sentence ("codimension one"), which needs a centre-stable manifold theorem; the retraction only gives, for each (s(0),rho(0),phi(0)), at least one w(0).
- **F7. Unquoted related result.** Unparametrised conformal geodesics in dimension 3 are the extremals of the total torsion (Kruglikov-Matveev-Steneker arXiv:2412.04890, Theorem 1; Marugame, quoted there; Kaminski cites the first). This explains the Hamiltonian: I find numerically, to 6 digits, (total torsion of the small circle) = 2 pi rho^3 Y(N,N)/8 = -2 pi H. It is an independent check of Lemma 3 and must be cited.
- **F8. Bivector form.** D_u(u^a) = u^L^u is Lemma 1 of Kaminski (Riemannian case). Cite it in SECTION1-NEW, formula (2).

### Cosmetic
- Section 0: Tod's equations are (11) and (14), not (11)-(14). The letter e is both the sign u.u and the vector a/|a|.
- Section 1: the tag [S] is not defined. Hawking-Ellis 6.4.7 is stated correctly as far as I remember; I had no copy.
- SECTION1-NEW, [R]: (3) is the tractor connection only on the two slots that do not vanish, because dx is parallel to u; for arbitrary (u,mu) there are other slots. Say "the two non-zero components".
- Lemma 1: S = infinity and "infinite length" are the same statement; Tod already has it (text after his Theorem 1.1).
- 3.3: L_W delta = 2 omega delta + O(|xi| |y|^2) (factor |xi| missing).
- Lemma 4: omitted error (rho^3)' A_3 = O(rho^6); harmless. "all other effects being O(rho^5)": except rho^4 <a_4>.
- Section 6: polynomial metric "near 0" (delta + h need not be positive on all of R^3).
- Section 7: from the start values 4, (0.05,0.03), (0.02,-0.03), the linear system gives (-0.0259,-0.0142), (-0.0163,0.0176); PROOF.md has -0.0141 and -0.0162.
- Section 8: spacelike curves in Lorentzian dimension 3 are not covered either.
- `averaged_drift.py`, docstring: "Lemma 5" should be "Lemma 3".

## 2. SECTION1-NEW.md
Checked by hand for e = +1 and e = -1.
- Both forms of (1) are D_u a = -e(a.a)u - L(u,u)u + eL^u: yes.
- mu(.,u) = u(a.u) - a(u.u) = -e a, so a = -e mu(.,u): yes, e^2 = 1.
- D_u mu = a^a + u^D_u a = e u^L^u: yes.
- (3) is linear in (u,mu) for a given curve, with bounded coefficients in the parameter l. Gronwall, Lipschitz, convergence, u*.u* = g(p)(u*,u*) = e, a -> -e mu*(.,u*), and s finite because |u| is bounded below: all correct.
It stands, for all n >= 3, with F1 and F8. Numerically (u,mu) from (3) agrees with (u,u^a) from (1) to 1e-15, n = 3, 4, timelike, spacelike and Riemannian.
The tractor proof is also correct: signs of (2), metric property, D_u A in span(U,X), Gram determinant -e, closure of X^Sigma = 0, sign of u by continuity.

The part on timelike curves (|dy| <= 2|dt|) and the strongly causal part are correct; the torus remark too.

The dimension 4 remark is correct: v^L^v = (1/2) v^Ric^v = -h v^M^v, so h = -k; h is still flat to infinite order, so the metric is smooth.

## 3. Sections 2 to 6, re-derived
- (4), L_new, (5): correct. Lemma 1: correct.
- Lemma 2: nothing of order rho^3 or less is left in q', of order rho^2 or less in N', or of order rho^3 or less in rho'. Moving gauge: the fields W are Killing up to O(|xi||y|^3), better than what is used.
- Lemma 3: (7) follows from Kaminski's Lemma 2. The script computes what the lemma says: q = mu'(.)v, N_1 = mu_23, N_2 = mu_31, epsilon index on j, N = u x e. Run on a copy: 150 cases OK, ranks 5 and 12.
- (8) is the flow of H = -Y(p,p)/(8|p|^5): signs checked. H is conformally invariant (Y -> Y/Omega).
- Theorem B: rho^-4 grows at most linearly, limits are complete solutions with q = p, -3Y(N,N) = 0, so YN = 0; connected limit set; sign: correct.
- Theorem C: inward/outward boundary, continuity of the exit point, no retraction (also when dim w = 1), rho stays positive and tends to 0, the only bounded complete solution near 0 is 0: correct. Persistence with 5 derivatives: correct.
- 3 lambda/8 and pair sums -lambda/8: correct (conservation of rho^3 Y(N,N), and of p.dx on H = 0).
- Theorem D: the cut-off is O(eps) in C^2 and only O(1) in C^3, so C^2 is the right claim. Quadratic terms enter Y at order 3: correct.

## 4. Own programs (`relecture/`, no code shared with `scripts/`)
- `geom.py`: geometry by truncated power series, long double, extrapolated midpoint integrator.
- `test_tractor.py`: span(X,U,A) parallel (residual below 1e-14), Gram determinant -e to 12 digits, system (3); 12 random metrics.
- `test_drift.py SEED`: full nonlinear equations, random polynomial metric with all terms of degree 1 to 5 (Gamma, L, Riem not 0 at the centre), one turn, 4 start phases, 4 seeds, rho = 0.04 to 0.005. The drifts of q, N, rho converge to (8), all signs and the 5Y(N,N)N term included. Example, seed 1, q-drift: predicted (0.4007,-0.0349,0.2581), found (0.4007,-0.0349,0.2581), without the 5Y(N,N)N term (-0.306,-0.045,-0.036). The error is divided by 4.0 when rho is halved: relative error O(rho^2), better than the O(rho) claimed.
- `test_orders.py`: pointwise c'/rho^4, N'/rho^3, rho'/rho^4 bounded; the means of N'/rho^3 and rho'/rho^4 tend to 0 like rho.
- `test_example.py`: Omega Y(Omega^2 g) = Y(g) to 1e-18; Nil gives diag(1/2,1/2,-1), as in `homogeneous.py` up to orientation and order; the example has the stated Y, DY; 8B and its eigenvalues as stated; the nonlinear averaged flow with my own Y agrees with the output of `run_spiral.sh` from kappa = 4 to 16 to about 2e-4 (t up to 1.3e5).
- `test_torsion.py`: F7.
Not done: search of the literature beyond the texts supplied; a long run in a non-adapted gauge.

## 5. Is A or B already in Kaminski or Tod?
No. Kaminski leaves the Lorentzian case and the criterion open (his Section 3). Tod has for timelike curves only: "either the velocity or the acceleration diverges", and "it seems likely" that there is no spiral in Lorentzian Einstein spaces. But A' and A follow in a few lines from Kaminski's Lemma 1, once written as a linear system; a specialist may call them easy. Do not oversell A. B, C are not suggested in either text.
The other wording about Friedrich's question, Kaminski's three questions, and Tod's Nil and Berger results is faithful.

## 6. Most fragile point
Section 3.4 and Lemma 4: everything in B and C rests on the rho^3 term of N' and rho'/rho having mean zero and on all neglected effects being O(rho^5) absolutely. This is true, and confirmed in a generic gauge, but the text argues it with relative errors (F4) and an unproved phi' estimate (F5). For novelty, the fragile point is F2.
