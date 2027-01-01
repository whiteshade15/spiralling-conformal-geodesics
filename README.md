# Spiralling conformal geodesics

**None in the timelike case; robust in dimension three.**

Conformal geodesics (conformal circles) are the curves used by Friedrich and Schmidt to build good coordinates in general relativity. Friedrich asked whether such a curve can be trapped in every neighbourhood of a point without passing through it, that is, whether it can spiral. Tod studied the question ([arXiv:1204.6151](https://arxiv.org/abs/1204.6151)). In 2025 W. Kamiński built the first Riemannian spiral ([arXiv:2509.00606](https://arxiv.org/abs/2509.00606)) and left three questions: are spirals generic, is there a criterion that excludes them, and what happens in Lorentzian signature?

## Results (full proofs in [PROOF.md](PROOF.md))

- **A. Timelike curves never spiral**, in any dimension n ≥ 3 and for any metric with Lipschitz curvature. If a timelike conformal geodesic converges to a point, its velocity and acceleration have finite limits and it passes through. In a strongly causal space-time Friedrich's question has a positive answer for timelike curves.
- **B. Criterion in dimension 3 (Riemannian).** A spiral can end at p only if the Cotton-York tensor Y satisfies Y(p)N = 0 for some unit vector N; so det Y(p) = 0.
- **C. Existence and robustness.** If in addition the derivative of Y(N,N) at p is a non-zero multiple of N, and an explicit 5×5 matrix is hyperbolic, spirals to p exist, and they survive small perturbations of the metric.
- **D. Density.** The metrics that satisfy the hypotheses of C at some point are dense in the C² topology and form a C⁵-open set.

The idea behind B–D: a spiral is a shrinking, slowly drifting circle, and the averaged drift is the Hamiltonian flow of H(x,p) = −Y(p,p)/(8|p|⁵).

## Status

- Human-readable proof: complete. It was refereed twice by a separate AI agent, which wrote its own programs ([review/](review/)). It has **not** been read by a specialist.
- Lean 4: the core of Theorem A, in coordinates (convergence of velocity and acceleration), is checked without `sorry` ([lean/](lean/)). Theorems B, C and D are **not** formalised.
- Computer-assisted step: the averaged drift is an exact symbolic computation on 150 cases (`scripts/averaged_drift.py`).
- One textbook statement (Hawking-Ellis, Prop. 6.4.7) is quoted without access to the book.
- That real-analytic spirals exist was already announced, without details, in Kamiński's paper (private communication of Tod and Dunajski).
- Prior work was searched again on 1 January 2027; nothing covering these results was found, which does not prove novelty. The full text of Friedrich and Schmidt (1987) was not read. Places searched, places not searched and closest texts: [PRIOR-WORK.md](PRIOR-WORK.md).

Not covered: dimension ≥ 4 for Riemannian or spacelike curves; spacelike curves in Lorentzian dimension 3; degenerate points; density in finer topologies.

## Reproduce

```
pip install sympy numpy scipy
python3 scripts/averaged_drift.py   # a few seconds; last line: ALL 150 CASES OK ; ranks 5 12
python3 scripts/linearisation.py    # eigenvalues -1/2 +- i sqrt(23)/2 (twice) and 3
python3 scripts/homogeneous.py      # Cotton-York tensor of left-invariant metrics
sh scripts/run_spiral.sh            # about 30 s, needs gcc: follows one spiral
cd lean && lake exe cache get && lake build
```

The programs in `scripts/` use no random numbers; those in `review/` use random metrics with fixed seeds, and `review/test_example.py` needs the file `coef.h` written by `scripts/jet.py`. Licence: text CC BY 4.0, code MIT.

Cyrus White (whiteshade15), with AI assistance (Claude), 31 December 2026.
