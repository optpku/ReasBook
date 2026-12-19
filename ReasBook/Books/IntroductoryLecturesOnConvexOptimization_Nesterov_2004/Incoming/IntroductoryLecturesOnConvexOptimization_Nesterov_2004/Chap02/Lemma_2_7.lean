/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import ReasLib.Optimization.EstimatingSequence

open AffineMap

/-
Primary domain: estimating-sequence gap bounds for real-valued function families.

Sampled owner-style declarations:
* `AffineMap.lineMap`
* `AffineMap.lineMap_apply_module`
* `IsMinOn f Set.univ xStar`
* the downstream owner predicate `IsEstimatingSequence` in `Definition_2_21`

Best owner abstraction for this file:
* source-facing: the gap-control lemmas of Lemma 2.7
* core/canonical: the function-space affine upper model `lineMap f (phi 0) (lam k)` together with
  the minimizer owner `IsMinOn f Set.univ xStar`
* bridge/view: the pointwise textbook expansion of `lineMap` given by `lineMap_apply_module`

Primitive data:
* the domain `X`, objective `f`, auxiliary models `phi k`, coefficients `lam k`, minimum values
  `phiStar k`, and sampled points `x k`
* the canonical function-space affine upper bound `phi k ≤ lineMap f (phi 0) (lam k)`
* a minimizer `xStar` of `f` on `Set.univ`

Derived API:
* the interval estimate for the optimality gap
* convergence of that gap to `0` under `lam ⟶ 0`

The affine upper model uses Mathlib’s `lineMap`, whose pointwise expansion is given by
`lineMap_apply_module`.
-/

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap02/Lemma_2_7.lean
Lemma 2.7 gives the finite-stage optimality gap bound and its convergence consequence.
The chapter applies them to functions on `ℝⁿ`. The argument is pointwise on an arbitrary domain.
-/
#check (_root_.estimatingSequence_gap_mem_Icc :
  ∀ {X : Type*} {f : X → ℝ} {phi : ℕ → X → ℝ} {lam : ℕ → ℝ}
    (xStar : X) (phiStar : ℕ → ℝ) (x : ℕ → X),
    IsMinOn f Set.univ xStar →
    (∀ k, phi k ≤ lineMap f (phi 0) (lam k)) →
    (∀ k, IsLeast (Set.range (phi k)) (phiStar k)) →
    (∀ k, f (x k) ≤ phiStar k) →
    ∀ k : ℕ, f (x k) - f xStar ∈ Set.Icc 0 (lam k * (phi 0 xStar - f xStar)))

#check (ReasLib.Optimization.EstimatingSequence.gap_tendsto_zero :
  ∀ {X : Type*} {f : X → ℝ} {phi : ℕ → X → ℝ} {lam : ℕ → ℝ}
    (xStar : X) (phiStar : ℕ → ℝ) (x : ℕ → X),
    IsMinOn f Set.univ xStar →
    Filter.Tendsto lam Filter.atTop (nhds 0) →
    (∀ k, phi k ≤ lineMap f (phi 0) (lam k)) →
    (∀ k, IsLeast (Set.range (phi k)) (phiStar k)) →
    (∀ k, f (x k) ≤ phiStar k) →
    Filter.Tendsto (fun k ↦ f (x k) - f xStar) Filter.atTop (nhds 0))
