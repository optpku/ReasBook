# On the nonconvergence of the DFP method

**Adaptive polar proof** · [Lean entry](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Papers/DFP_wolfe_local/DFPWolfe/MP20251218/Paper.lean) · [Theorem index](#theorem-index) · [Dependency graph](#proof-dependencies) · [Verso sources](#verso-reading-order)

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

Select a result to see its Lean statement and proof in the [source snapshot](https://github.com/optpku/ReasBook/tree/9ee47d96ec0cdc4d935fa65c2be2e3a71ee166c1/ReasBook/Papers/DFP_wolfe_local/DFPWolfe/MP20251218/).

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

The numbers match the [theorem index](#theorem-index). Each arrow points
from a result to one that uses it in the manuscript. Lemma 9 is used only
in the planar convergence proof.

```mermaid
flowchart TD
    L9["9 · Degeneration"] --> T2["2 · Convergence"]
    L3["3 · Polar step"] --> L4["4 · Matrix bounds"]
    L4 --> L5["5 · Orbit geometry"]
    L5 --> L6["6 · Interpolation"]
    L6 --> T7["7 · Planar example"]
    L5 --> T7
    L4 --> T7
    L3 --> T7
    L3 --> T1["1 · General case"]
    L4 --> T1
    L5 --> T1
    L6 --> T1
    T1 --> C8["8 · Identity start"]
    classDef result fill:#e4f2ff,stroke:#3174ab,color:#123c61
    classDef lemma fill:#e6f5ef,stroke:#33856b,color:#13503e
    class T1,T2,T7,C8 result
    class L3,L4,L5,L6,L9 lemma
```

The [paper graph](https://github.com/optpku/ReasBook/blob/4274e5012e2a9ba57ab6b2fba7eccf94797ecda1/ReasBook/Papers/DFP_wolfe_local/theorem-map/mp20251218/overview-data.json) records all 13 arrows.
The [Lean graph](https://github.com/optpku/ReasBook/blob/4274e5012e2a9ba57ab6b2fba7eccf94797ecda1/ReasBook/Papers/DFP_wolfe_local/theorem-map/mp20251218/data.json) tracks 313 public results and 651 dependencies.

### Verso reading order

The 17 links below open the Lean sources in [Verso order](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Papers/DFP_wolfe_local/tools/verso_modules.json).
The hosted Docs, Verso and interactive maps still cover the [earlier proofs](#published-reading).

| Topic | Sections |
| --- | --- |
| Main results | [Reading guide](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Papers/DFP_wolfe_local/DFPWolfe/MP20251218/Paper.lean) · [Counterexample and identity initialization](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Papers/DFP_wolfe_local/DFPWolfe/MP20251218/Counterexample.lean) · [Planar convergence](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Papers/DFP_wolfe_local/DFPWolfe/MP20251218/Convergence/Planar.lean) |
| Polar recurrence | [Polar step](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Papers/DFP_wolfe_local/DFPWolfe/MP20251218/Polar/Step.lean) · [First two updates](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Papers/DFP_wolfe_local/DFPWolfe/MP20251218/Polar/WorkedCycle.lean) · [Continuation](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Papers/DFP_wolfe_local/DFPWolfe/MP20251218/Polar/Cycles.lean) · [Matrix entries](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Papers/DFP_wolfe_local/DFPWolfe/MP20251218/Polar/Entries.lean) |
| Construction | [Orbit geometry and interpolation](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Papers/DFP_wolfe_local/DFPWolfe/MP20251218/Construction/Trajectory.lean) · [Explicit example](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Papers/DFP_wolfe_local/DFPWolfe/MP20251218/Construction/Wolfe.lean) · [General parameters](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Papers/DFP_wolfe_local/DFPWolfe/MP20251218/Construction/Parameters.lean) |
| Convergence | [Secant degeneration](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Papers/DFP_wolfe_local/DFPWolfe/MP20251218/Convergence/Degeneration.lean) |
| Asymptotics | [Projection](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Papers/DFP_wolfe_local/DFPWolfe/MP20251218/Asymptotics/Projection.lean) · [Spectrum](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Papers/DFP_wolfe_local/DFPWolfe/MP20251218/Asymptotics/Spectrum.lean) · [Orbit asymptotics](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Papers/DFP_wolfe_local/DFPWolfe/MP20251218/Asymptotics/Orbit.lean) |
| Section 5 | [Cutoff](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Papers/DFP_wolfe_local/DFPWolfe/MP20251218/Finite/Cutoff.lean) · [Finite interpolant](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Papers/DFP_wolfe_local/DFPWolfe/MP20251218/Finite/Interpolant.lean) · [Adaptive turns and data conditions](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Papers/DFP_wolfe_local/DFPWolfe/MP20251218/Finite/Prescription.lean) |

Section 5 proves conditional certificates. The Wolfe ratio tests and the
coefficient bound are hypotheses on the data. The
[data checker](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Papers/DFP_wolfe_local/tools/check_mp20251218_data.py) verifies them separately.

The DFP project has 570 Lean files and 175,073 lines on
`leanprover/lean4:v4.32.0`. All 462 theorems and lemmas in the 17 new modules
are proved. The 313 public results use only `propext`, `Classical.choice` and
`Quot.sound` in the kernel audit.

## Published reading

The [earlier arXiv version](https://arxiv.org/html/2608.21708v1) and the
October 9, 2026 v21 submission predate the December update.

[Verso](https://optpku.github.io/ReasBook/versions/v4.32.0/papers/dfp_wolfe_local/) · [Documentation](https://optpku.github.io/ReasBook/versions/v4.32.0/docs/ReasBook/DFP_wolfe_local/Paper.html) · [Theorem map](https://optpku.github.io/ReasBook/versions/v4.32.0/theorem-maps/papers/dfp_wolfe_local/)

[Center-manifold statements](https://optpku.github.io/ReasBook/versions/v4.32.0/docs/ReasBook/DFPWolfe/Paper.html) · [v21 statements](https://optpku.github.io/ReasBook/versions/v4.32.0/docs/ReasBook/DFPWolfe/V21/Paper.html) · [v21 theorem map](https://optpku.github.io/ReasBook/versions/v4.32.0/theorem-maps/papers/dfp_wolfe_local/v21/?view=paper)

[Reviewer: deployed center-manifold snapshot](https://reasbook.reaslab.io/review/books/dfp_wolfe_local/)

## Proof versions

| Version | Source | Coverage |
| --- | --- | --- |
| Original center-manifold construction | [Original entry](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Papers/DFP_wolfe_local/DFPWolfe/Paper.lean) | Complete counterexample, identity initialization, sharp Hölder regularity and planar convergence. |
| October 9, 2026 v21 polar construction | [v21 entry](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Papers/DFP_wolfe_local/DFPWolfe/V21/Paper.lean) · [Correspondence](https://github.com/optpku/ReasBook/tree/v4.32.0/ReasBook/Papers/DFP_wolfe_local/DFPWolfe/V21/) | Complete numbered results 1–8, quantitative identity initialization, same-witness sequence comparisons and complete-turn geometry. |
| November 17 general polar proof | [20251117 entry](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Papers/DFP_wolfe_local/DFPWolfe/Latest/Paper.lean) | General polar construction and planar convergence. |
| November 24 polar proof | [20251124 entry](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Papers/DFP_wolfe_local/DFPWolfe/MP20251124/Paper.lean) | Historical fixed recurrence with a partial Theorem 4. |
| December 18 adaptive polar proof | [20251218 entry](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Papers/DFP_wolfe_local/DFPWolfe/MP20251218/Paper.lean) | All nine numbered results and conditional finite-data certificates. |

The v21 counterexample retains the source polar recurrence and explicit cutoff
interpolation. Its independent Proposition 8 follows graph-transform iterate
bounds and Arzelà–Ascoli. The separate Section 6 interpolation retains the
manuscript's disjoint-open-ball premise and eventual support-radius orders;
it does not assert a hatted Wolfe counterexample.

The [v21 graph source](https://github.com/optpku/ReasBook/tree/v4.32.0/ReasBook/Papers/DFP_wolfe_local/theorem-map/v21/)
has an eight-node paper-numbered view and a detailed compiled-declaration view.
Numbered nodes quote the exact manuscript statement above the corresponding
Lean code; all projected edges retain compiled witness paths and immutable
GitHub source links. The original proof's graph and quoted statements remain
available separately.

The earlier two-route snapshot had 502 Lean files, 144,521 physical lines and 5,550
declaration heads, with no `sorry`, `admit` or custom axioms. The final v21 audit
checked 182 kernel axiom reports using only `propext`, `Classical.choice` and
`Quot.sound`. Comparator has not been rerun for this route.

The historical Docs source plan covered 498 reachable modules. The 21-route Verso manifest
preserves all original reading URLs and adds the complete v21 results. Docs,
Verso and both dependency maps are published in
[site-20261105T034713Z-fe8615a941bf](https://github.com/optpku/ReasBook/releases/tag/reasbook-site-20261105T034713Z-fe8615a941bf).
Both maps provide paper-numbered and Lean-declaration views. The published
resources use the immutable source snapshot
[`dac77d53`](https://github.com/optpku/ReasBook/commit/dac77d532d2d28352c5a2af2f9a3a3a1256be1a6).
