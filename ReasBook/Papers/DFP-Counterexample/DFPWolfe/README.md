# On the nonconvergence of the DFP method

[Paper interface](Paper.lean) · [Proof modules](AdaptivePolar/) · [Theorem index](../README.md#theorem-index) · [Comparator verification](../comparator-verification.md)

Names in the table are relative to `DFPWolfe.AdaptivePolar`.

| Result | Mathematical content | Lean declarations |
| --- | --- | --- |
| Theorem 1 | Strong Wolfe counterexample and sharp Hölder exponent | [`strongWolfeCounterexample`](AdaptivePolar/Counterexample.lean) |
| Theorem 2 | Global planar convergence under weak Wolfe | [`planarConvergenceOfStrongConvex`, `planarConvergence`](AdaptivePolar/Convergence/Planar.lean) |
| Lemma 3 | Polar step and inverse update | [`uniquePolarStep_iff`, `polarInverseUpdate_iff`](AdaptivePolar/Polar/Step.lean) |
| Lemma 4 | Feasibility, entry expansions and fixed growth rates | [`concreteEntryContinuation`, `EntryBounds`](AdaptivePolar/Polar/Entries.lean), [`Reference.rawCycle`, `concreteScaleAsymptotics`](AdaptivePolar/Polar/Cycles.lean) |
| Lemma 5 | Radial products, separation and both Wolfe ratios | [`Example.concreteGeometry`](AdaptivePolar/Counterexample.lean) |
| Lemma 6 | Interpolation and the uniform half-Hölder bound | [`Example.concreteRealization`](AdaptivePolar/Counterexample.lean), [`realizeSeparatedData`](AdaptivePolar/Construction/Trajectory.lean) |
| Theorem 7 | Planar example for parameters `(1/4, 1/2)` | [`Example.concreteCounterexample`](AdaptivePolar/Construction/Wolfe.lean) |
| Corollary 8 | Identity initial inverse Hessian | [`identityInitialization`](AdaptivePolar/Counterexample.lean) |
| Lemma 9 | Degeneration and the projected distance | [`planarDegeneration`](AdaptivePolar/Convergence/Degeneration.lean) |

[Support](Support/) contains auxiliary results on interpolation, polar orbits and planar convergence.
