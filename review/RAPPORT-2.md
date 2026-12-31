# Second referee report (31 December 2026)
Text read: PROOF.md of 22:42, scripts/linearisation.py, lean/Spiral/Timelike.lean, depot/README.md.

**Verdict.** Nothing in the mathematics blocks publication. A, A', B, C, D stand. Four statements about the text or the package are inaccurate and should be corrected before publishing (G1-G4, wording only).

## 1. Corrections F1-F8
| | Right? | Remark |
|---|---|---|
| F1 regularity C^{2,1} | yes | "C^2 is enough" is correct for the convergence part |
| F2 credit to Kaminski, Tod, Dunajski; erratum | yes | faithful to both texts |
| F3 Theorem B | yes | Y(p) != 0 gives a kernel of dimension at most 1; orientation sentence correct |
| F4 error list in 3.4 | yes | each order checked. For q the O(rho^5) comes from d_q c_q = -1 + O(rho); h_5 alone gives O(rho^6) |
| F5 phi' = 1 + O(rho^2) | yes | scale factor 1 + O(rho^2); (4) in g_q, Christoffel symbols and delta against g_q each cost O(rho^3) |
| F6 linearisation.py | yes | run on a copy: 8B, eigenvalues and the Section 7 numbers agree with the text and with my own program. The first-order terms of Y_11, Y_12, Y_22 indeed do not enter |
| F7 total torsion | yes | sign -2 pi H correct |
| F8 Kaminski's Lemma 1 | yes | |
The cosmetic corrections are right. No new mathematical error found.

## 2. Lean
Compiled again from the project file (Lean 4.37.1, Mathlib): no error, no `sorry`; both theorems depend only on propext, Classical.choice, Quot.sound.

*Equation (1).* `du` is D_u u = a in components. `da` in `velocity_acceleration_converge` is D_u a = -e(a.a)u - L(u,u)u + eL^u, with L k j = L^k_j and L(u,u) = g_ij L^j_m u^i u^m: this is (1) for both signs. In `timelike_no_spiral` it is (a.a - L(u,u))u - L^u, with u.u = -1: (1) for e = -1. Faithful.

*Hypotheses.* Not contradictory: `relecture/NonVacuous.lean` (compiles) applies each theorem to a curve with a != 0, the hyperbola (cosh, sinh) in the Minkowski plane and the unit circle in the Euclidean plane, on (0,1). They are weaker than the geometric situation (g, G, L need not be related), so the theorems are more general, not less. `atTop` on the subtype I is the limit s -> sup I, because I is open.

*What is not in Lean:* that s stays finite, the extension through p (Picard), the choice of coordinates giving the cone bound, the strongly causal part. The name `timelike_no_spiral` says more than the statement, which is the convergence of (u,a) (and g(p)(u*,u*) = e).

## 3. To correct before publishing
- **G1. PROOF.md, Section 1, Lean paragraph.** "This argument ... is verified ... `velocity_acceleration_converge` (A')" is too strong, and the finite-length hypothesis is not listed. Proposed text: "The convergence part of this argument, in coordinates, is verified in Lean 4: ... Hypotheses: an open parameter interval; g, Christoffel symbols and L bounded along the curve; convergent metric components; coordinate speed dominated by the derivative of a function bounded above (finite length), or, in the timelike case, |u_i| <= K u_0 with time coordinate bounded above. Conclusion: (u,a) converges and u*.u* = e. Finiteness of s, the extension by Picard's theorem and the choice of coordinates are not formalised."
- **G2. Path `review/test_torsion.py` (3.4, and README).** In the project the folder is `relecture/`. Rename it in the package, or change the path. `test_example.py` needs `coef.h` (written by jet.py) as argument: say so.
- **G3. lean/axioms.txt.** Truncated: the line for `timelike_no_spiral` is missing. Replace by the output:
  `'Spiral.timelike_no_spiral' depends on axioms: [propext, Classical.choice, Quot.sound]` and the same for `velocity_acceleration_converge`.
- **G4. depot/README.md.** "No random numbers are used" is false for `review/` (seeded random metrics): write "in `scripts/`". Result D: write "Metrics satisfying the hypotheses of C are dense ... and form a C^5-open set"; openness is not proved for all metrics that have a spiral.

## 4. Cosmetic
- Section 0: "He asked whether spirals are generic" now follows a sentence about Cameron, Dunajski and Tod: write "Kaminski asked".
- 3.4, last line of the list: replace "the same list, with one power less needed" by "the largest error is the factor d_q c_q = -1 + O(rho)".
- 3.4: the invariance of the hyperbolicity of B is not justified. One sentence: p = kappa N as a covector is invariant to leading order and H is invariant, so B is conjugated and multiplied by a positive factor.
- SECTION1-NEW.md and ETAT.md are working notes (ETAT still says C^2): leave them out of the package.

## 5. Limits of this review
Same as in RAPPORT.md: no literature search by me, so I do not vouch for the README sentence on prior work; Hawking-Ellis 6.4.7 not checked against the book. Both reports come from one AI agent, not from a specialist; the README says so and must keep saying so.
