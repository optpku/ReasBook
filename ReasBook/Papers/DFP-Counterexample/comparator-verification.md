# DFP Comparator verification

**All 13 declarations passed on 22 December 2026.** The check covers the
[nine numbered results](README.md#theorem-index). Theorem 2 has two formulations,
Lemma 3 has three declarations for the polar step and inverse update, and
Lemma 4 includes a separate result on scale asymptotics.

## Checked declarations

Each link opens the declaration in the checked source. Names are relative to
`DFPWolfe.AdaptivePolar`.

| Paper result | Lean declarations |
| --- | --- |
| Theorem 1 | [`strongWolfeCounterexample`](https://github.com/optpku/ReasBook/blob/b9243aa516229b16571f949a301f5f971ad085db/ReasBook/Papers/DFP-Counterexample/DFPWolfe/AdaptivePolar/Counterexample.lean#L437) |
| Theorem 2 | [`planarConvergence`](https://github.com/optpku/ReasBook/blob/b9243aa516229b16571f949a301f5f971ad085db/ReasBook/Papers/DFP-Counterexample/DFPWolfe/AdaptivePolar/Convergence/Planar.lean#L466), [`planarConvergenceOfStrongConvex`](https://github.com/optpku/ReasBook/blob/b9243aa516229b16571f949a301f5f971ad085db/ReasBook/Papers/DFP-Counterexample/DFPWolfe/AdaptivePolar/Convergence/Planar.lean#L497) |
| Lemma 3 | [`uniquePolarStep_iff`](https://github.com/optpku/ReasBook/blob/b9243aa516229b16571f949a301f5f971ad085db/ReasBook/Papers/DFP-Counterexample/DFPWolfe/AdaptivePolar/Polar/Step.lean#L30), [`polarStepFormula`](https://github.com/optpku/ReasBook/blob/b9243aa516229b16571f949a301f5f971ad085db/ReasBook/Papers/DFP-Counterexample/DFPWolfe/AdaptivePolar/Polar/Step.lean#L58), [`polarInverseUpdate_iff`](https://github.com/optpku/ReasBook/blob/b9243aa516229b16571f949a301f5f971ad085db/ReasBook/Papers/DFP-Counterexample/DFPWolfe/AdaptivePolar/Polar/Step.lean#L145) |
| Lemma 4 | [`concreteEntryContinuation`](https://github.com/optpku/ReasBook/blob/b9243aa516229b16571f949a301f5f971ad085db/ReasBook/Papers/DFP-Counterexample/DFPWolfe/AdaptivePolar/Polar/Entries.lean#L388), [`concreteScaleAsymptotics`](https://github.com/optpku/ReasBook/blob/b9243aa516229b16571f949a301f5f971ad085db/ReasBook/Papers/DFP-Counterexample/DFPWolfe/AdaptivePolar/Polar/Cycles.lean#L1213) |
| Lemma 5 | [`Example.concreteGeometry`](https://github.com/optpku/ReasBook/blob/b9243aa516229b16571f949a301f5f971ad085db/ReasBook/Papers/DFP-Counterexample/DFPWolfe/AdaptivePolar/Counterexample.lean#L336) |
| Lemma 6 | [`Example.concreteRealization`](https://github.com/optpku/ReasBook/blob/b9243aa516229b16571f949a301f5f971ad085db/ReasBook/Papers/DFP-Counterexample/DFPWolfe/AdaptivePolar/Counterexample.lean#L367) |
| Theorem 7 | [`Example.concreteCounterexample`](https://github.com/optpku/ReasBook/blob/b9243aa516229b16571f949a301f5f971ad085db/ReasBook/Papers/DFP-Counterexample/DFPWolfe/AdaptivePolar/Construction/Wolfe.lean#L616) |
| Corollary 8 | [`identityInitialization`](https://github.com/optpku/ReasBook/blob/b9243aa516229b16571f949a301f5f971ad085db/ReasBook/Papers/DFP-Counterexample/DFPWolfe/AdaptivePolar/Counterexample.lean#L450) |
| Lemma 9 | [`planarDegeneration`](https://github.com/optpku/ReasBook/blob/b9243aa516229b16571f949a301f5f971ad085db/ReasBook/Papers/DFP-Counterexample/DFPWolfe/AdaptivePolar/Convergence/Degeneration.lean#L664) |

## Scope and method

The [reference](https://github.com/optpku/ReasBook/commit/19f6e327adebbf97a9845d3d00a6ec288283dab7) and
[solution](https://github.com/optpku/ReasBook/tree/b9243aa516229b16571f949a301f5f971ad085db/ReasBook/Papers/DFP-Counterexample) are
ReasBook snapshots from before and after the directory rename. All 572 Lean
files had identical contents at corresponding paths. The reference used a
separate build of the 17 adaptive polar modules with cached dependencies.
Both builds exported `DFPWolfe.AdaptivePolar.Paper` from separate directories.

[Comparator's `verifyMatch`](https://github.com/leanprover/comparator/blob/07bc4ea40f2266dcb861820a2ec1fa3244ed307f/Main.lean)
compared the statements and the definitions they use, checked the axiom
allowlist, and replayed the solution in Lean 4.32.0's default kernel.
The run used [lean4export](https://github.com/leanprover/lean4export/tree/4e7915201d3f9f04470d9eae002fa695f7cdc589)
and [Lean4Checker](https://github.com/leanprover/lean4checker/tree/b7398199245524275543dec6113229c9bb4902e5).
It called the comparison API directly on the exports, without the Landrun
build sandbox or Nanoda. Agreement with the mathematical manuscript still
requires review of the statements.

## Kernel output

```text
Comparator.verifyMatch, targets 13
Permitted axioms: #[propext, Classical.choice, Quot.sound]
Running Lean default kernel on solution.
Lean default kernel accepts the solution
```
