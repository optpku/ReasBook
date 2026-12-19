# On the nonconvergence of the DFP method

**Adaptive polar proof (20251218)** · [Interactive theorem map](https://optpku.github.io/ReasBook/versions/v4.32.0/theorem-maps/papers/dfp_wolfe_local/?view=paper) · [Lean graph](https://optpku.github.io/ReasBook/versions/v4.32.0/theorem-maps/papers/dfp_wolfe_local/?view=lean#strongWolfeCounterexample) · [Docs](https://optpku.github.io/ReasBook/versions/v4.32.0/docs/ReasBook/DFPWolfe/MP20251218/Paper.html) · [Verso](https://optpku.github.io/ReasBook/versions/v4.32.0/papers/dfp_wolfe_local/sections/mp20251218-guide/) · [Lean entry](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Papers/DFP_wolfe_local/DFPWolfe/MP20251218/Paper.lean)

The authors are Benqi Liu, Zichen Wang, Zaiwen Wen, Yaxiang Yuan and Liwei Zhang.
[Zichen Wang](https://github.com/imathwy) contributed the Lean formalization
under the Apache License, Version 2.0. The [catalog](../../../README.md#papers)
records project credit. Each Lean file lists its code authors.

**[Open the source on `v4.32.0`](https://github.com/optpku/ReasBook/tree/v4.32.0/ReasBook/Papers/DFP_wolfe_local/)**

## December 18 manuscript

For any admissible strong Wolfe parameters and any exponent 0 < β < 1,
Theorem 1 constructs a strongly convex objective with a β-Hölder Hessian.
The gradient norms tend to one and the iterates accumulate on a circle.
In the plane, Theorem 2 proves convergence for strongly convex objectives
with a locally Lipschitz Hessian near the initial level set, even under weak Wolfe.

### Theorem index

Select a result to open its Lean statement and proof in the [source snapshot](https://github.com/optpku/ReasBook/tree/9ee47d96ec0cdc4d935fa65c2be2e3a71ee166c1/ReasBook/Papers/DFP_wolfe_local/DFPWolfe/MP20251218/).

| Result | Statement |
| --- | --- |
| [Theorem 1](https://github.com/optpku/ReasBook/blob/9ee47d96ec0cdc4d935fa65c2be2e3a71ee166c1/ReasBook/Papers/DFP_wolfe_local/DFPWolfe/MP20251218/Counterexample.lean#L437-L446 "strongWolfeCounterexample") | Strong Wolfe counterexamples in every dimension ≥ 2, with a sharp Hessian Hölder exponent. |
| [Theorem 2](https://github.com/optpku/ReasBook/blob/9ee47d96ec0cdc4d935fa65c2be2e3a71ee166c1/ReasBook/Papers/DFP_wolfe_local/DFPWolfe/MP20251218/Convergence/Planar.lean#L497-L514 "planarConvergenceOfStrongConvex") | Planar convergence under strong convexity, weak Wolfe and a locally Lipschitz Hessian near the initial level set. |
| [Lemma 3](https://github.com/optpku/ReasBook/blob/9ee47d96ec0cdc4d935fa65c2be2e3a71ee166c1/ReasBook/Papers/DFP_wolfe_local/DFPWolfe/MP20251218/Polar/Step.lean#L30-L49 "uniquePolarStep_iff") | The [polar step formula (i)](https://github.com/optpku/ReasBook/blob/9ee47d96ec0cdc4d935fa65c2be2e3a71ee166c1/ReasBook/Papers/DFP_wolfe_local/DFPWolfe/MP20251218/Polar/Step.lean#L58-L78 "polarStepFormula") and the [inverse Hessian update (ii)](https://github.com/optpku/ReasBook/blob/9ee47d96ec0cdc4d935fa65c2be2e3a71ee166c1/ReasBook/Papers/DFP_wolfe_local/DFPWolfe/MP20251218/Polar/Step.lean#L145-L174 "polarInverseUpdate_iff"). |
| [Lemma 4](https://github.com/optpku/ReasBook/blob/9ee47d96ec0cdc4d935fa65c2be2e3a71ee166c1/ReasBook/Papers/DFP_wolfe_local/DFPWolfe/MP20251218/Polar/Entries.lean#L388-L433 "concreteEntryContinuation") | Uniform odd and even matrix estimates and reciprocal scale bounds. |
| [Lemma 5](https://github.com/optpku/ReasBook/blob/9ee47d96ec0cdc4d935fa65c2be2e3a71ee166c1/ReasBook/Papers/DFP_wolfe_local/DFPWolfe/MP20251218/Counterexample.lean#L336-L361 "Example.concreteGeometry") | Radial products, separation of iterates and Wolfe ratios. |
| [Lemma 6](https://github.com/optpku/ReasBook/blob/9ee47d96ec0cdc4d935fa65c2be2e3a71ee166c1/ReasBook/Papers/DFP_wolfe_local/DFPWolfe/MP20251218/Counterexample.lean#L367-L388 "Example.concreteRealization") | Interpolation with a 1/2-Hölder Hessian. |
| [Theorem 7](https://github.com/optpku/ReasBook/blob/9ee47d96ec0cdc4d935fa65c2be2e3a71ee166c1/ReasBook/Papers/DFP_wolfe_local/DFPWolfe/MP20251218/Construction/Wolfe.lean#L616-L621 "Example.concreteCounterexample") | An explicit planar example with strong Wolfe parameters 1/4 and 1/2. |
| [Corollary 8](https://github.com/optpku/ReasBook/blob/9ee47d96ec0cdc4d935fa65c2be2e3a71ee166c1/ReasBook/Papers/DFP_wolfe_local/DFPWolfe/MP20251218/Counterexample.lean#L450-L464 "identityInitialization") | A counterexample starting from the identity inverse Hessian approximation. |
| [Lemma 9](https://github.com/optpku/ReasBook/blob/9ee47d96ec0cdc4d935fa65c2be2e3a71ee166c1/ReasBook/Papers/DFP_wolfe_local/DFPWolfe/MP20251218/Convergence/Degeneration.lean#L664-L680 "planarDegeneration") | Vanishing projected distance and smallest eigenvalue under planar nonconvergence. |

**Lemma 4.** The bounds for $\tau_j^{-3/2}$ use the fixed rates 1/2 and 3/2.
The odd expansion starts at $j = 0$. The even expansion starts at $j = 1$,
with the initial matrix $Z_0$ given separately.

### Proof dependencies

The [interactive theorem map](https://optpku.github.io/ReasBook/versions/v4.32.0/theorem-maps/papers/dfp_wolfe_local/?view=paper) shows all nine numbered results and
the 13 dependencies in the paper. Select [Lemma 4](https://optpku.github.io/ReasBook/versions/v4.32.0/theorem-maps/papers/dfp_wolfe_local/?view=paper#mp18-lemma-4) to read the
matrix estimates alongside the Lean proof. The two views use the same
[ReasBook theorem graph reader](../../../sdk/theorem_graph/) as the other papers.

The [Lean graph](https://optpku.github.io/ReasBook/versions/v4.32.0/theorem-maps/papers/dfp_wolfe_local/?view=lean#strongWolfeCounterexample) covers 313 public results and 651 dependencies.
Choose **Neighborhood** to trace a single proof, or **Full graph** to
explore all declarations. **Stmt** and **Proof** filter the edges by origin.

### Verso reading order

Start with the [reading guide](https://optpku.github.io/ReasBook/versions/v4.32.0/papers/dfp_wolfe_local/sections/mp20251218-guide/) or use the
[API index](https://optpku.github.io/ReasBook/versions/v4.32.0/docs/ReasBook/DFPWolfe/MP20251218/Paper.html) to find a declaration. Each section links to its Lean source.

| Topic | Sections |
| --- | --- |
| Main results | [Reading guide](https://optpku.github.io/ReasBook/versions/v4.32.0/papers/dfp_wolfe_local/sections/mp20251218-guide/) · [Counterexample and identity initialization](https://optpku.github.io/ReasBook/versions/v4.32.0/papers/dfp_wolfe_local/sections/mp20251218-counterexample/) · [Planar convergence](https://optpku.github.io/ReasBook/versions/v4.32.0/papers/dfp_wolfe_local/sections/mp20251218-planar/) |
| Polar recurrence | [Polar step](https://optpku.github.io/ReasBook/versions/v4.32.0/papers/dfp_wolfe_local/sections/mp20251218-step/) · [First two updates](https://optpku.github.io/ReasBook/versions/v4.32.0/papers/dfp_wolfe_local/sections/mp20251218-worked-cycle/) · [Continuation](https://optpku.github.io/ReasBook/versions/v4.32.0/papers/dfp_wolfe_local/sections/mp20251218-cycles/) · [Matrix entries](https://optpku.github.io/ReasBook/versions/v4.32.0/papers/dfp_wolfe_local/sections/mp20251218-entries/) |
| Construction | [Orbit geometry and interpolation](https://optpku.github.io/ReasBook/versions/v4.32.0/papers/dfp_wolfe_local/sections/mp20251218-trajectory/) · [Explicit example](https://optpku.github.io/ReasBook/versions/v4.32.0/papers/dfp_wolfe_local/sections/mp20251218-wolfe/) · [General parameters](https://optpku.github.io/ReasBook/versions/v4.32.0/papers/dfp_wolfe_local/sections/mp20251218-parameters/) |
| Convergence | [Secant degeneration](https://optpku.github.io/ReasBook/versions/v4.32.0/papers/dfp_wolfe_local/sections/mp20251218-degeneration/) |
| Asymptotics | [Projection](https://optpku.github.io/ReasBook/versions/v4.32.0/papers/dfp_wolfe_local/sections/mp20251218-projection/) · [Spectrum](https://optpku.github.io/ReasBook/versions/v4.32.0/papers/dfp_wolfe_local/sections/mp20251218-spectrum/) · [Orbit asymptotics](https://optpku.github.io/ReasBook/versions/v4.32.0/papers/dfp_wolfe_local/sections/mp20251218-orbit/) |
| Section 5 | [Cutoff](https://optpku.github.io/ReasBook/versions/v4.32.0/papers/dfp_wolfe_local/sections/mp20251218-cutoff/) · [Finite interpolant](https://optpku.github.io/ReasBook/versions/v4.32.0/papers/dfp_wolfe_local/sections/mp20251218-interpolant/) · [Adaptive turns and data conditions](https://optpku.github.io/ReasBook/versions/v4.32.0/papers/dfp_wolfe_local/sections/mp20251218-prescription/) |

Section 5 proves conditional certificates. The Wolfe ratio tests and the
coefficient bound are hypotheses on the data. The
[data checker](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Papers/DFP_wolfe_local/tools/check_mp20251218_data.py) verifies them separately.

### Lean verification

All 462 theorems and lemmas in the 17 modules of `DFPWolfe.MP20251218`
are proved with `leanprover/lean4:v4.32.0`. The kernel audit of the 313 public
results found only `propext`, `Classical.choice` and `Quot.sound`.
