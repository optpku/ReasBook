/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import ReasLib.Analysis.Convex.LiftedLogSumExp

-- Declarations for this item will be appended below by the statement pipeline.

noncomputable section

open scoped BigOperators

universe v

/- The textbook `n`-coordinate barrier is the `ι = Fin n` specialization of the finite-family
owner. -/
example (n : ℕ+) : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ × ℝ → ℝ :=
  LiftedLogSumExp.barrier

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap05/Definition_5_4_7_13.lean
Definition 5.4.7.13 gives the ambient logarithmic barrier for the lifted finite-family
log-sum-exp region. -/
#check (_root_.LiftedLogSumExp.barrier :
  ∀ {ι : Type v} [Fintype ι], EuclideanSpace ℝ ι × EuclideanSpace ℝ ι × ℝ × ℝ → ℝ)

/- The ambient barrier sums the scalar exponential-cone barriers. -/
#check (_root_.LiftedLogSumExp.barrier_apply :
  ∀ {ι : Type v} [Fintype ι] (x y : EuclideanSpace ℝ ι) (t τ : ℝ),
    LiftedLogSumExp.barrier (x, y, t, τ) =
      ∑ i : ι, ExponentialCone.barrier ((x i - t, y i), τ))

/- On the positive branch, expanding the scalar barriers gives the logarithmic formula. -/
#check (_root_.LiftedLogSumExp.barrier_apply_formula :
  ∀ {ι : Type v} [Fintype ι] (x y : EuclideanSpace ℝ ι) (t τ : ℝ),
    0 < τ → (∀ i : ι, 0 < y i) →
      LiftedLogSumExp.barrier (x, y, t, τ) =
        -∑ i : ι,
          (Real.log (t + τ * Real.log (y i) - x i - τ * Real.log τ) +
            Real.log (y i) + Real.log τ))

end
