/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import ReasLib.Analysis.Convex.ClosedWithTopFunction.Supremum

-- Declarations for this item will be appended below by the statement pipeline.

noncomputable section

open scoped BigOperators

universe u v

/- Proposition 3.9 uses the closed-convex weighted pointwise-supremum theorem.

Primary domain:
- weighted pointwise suprema of `WithTop ℝ`-valued functions on a real topological module.

Sampled owner-style declarations:
- `pointwiseSupremumOn`
- `ClosedConvexOn.pointwise_sSup`
- `ClosedConvexOn.nonneg_smul`
- `ClosedConvexOn.add_inter`

Best owner abstraction:
- `ClosedConvexFunction.pointwise_sSup_nonneg_weighted` in
  `ReasLib.Analysis.Convex.ClosedWithTopFunction.Supremum`

Primitive data:
- a weight set `Δ : Set (ι → ℝ)`
- a family `f : ι → X → WithTop ℝ`
- nonemptiness of `Δ`
- coordinatewise nonnegativity of the weights in `Δ`
- closed-convexity of each component `f i`

Derived API:
- the weighted pointwise-supremum closed-convexity theorem -/

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap03/Proposition_3_9.lean
Proposition 3.9 uses the same weighted pointwise-supremum theorem as Proposition 3.1.2.1. -/
#check (_root_.ClosedConvexFunction.pointwise_sSup_nonneg_weighted :
  ∀ {X : Type u} {ι : Type v} [Fintype ι] [TopologicalSpace X] [AddCommMonoid X] [Module ℝ X]
    {Δ : Set (ι → ℝ)} {f : ι → X → WithTop ℝ},
    Δ.Nonempty →
    (∀ ⦃weights⦄, weights ∈ Δ → ∀ i, 0 ≤ weights i) →
    (∀ i, ClosedConvexFunction (f i)) →
    ClosedConvexFunction
      (pointwiseSupremumOn Δ (fun x weights ↦ ∑ i, (weights i : WithTop ℝ) * f i x)))

end
