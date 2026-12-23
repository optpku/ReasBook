/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap03.Theorem_3_1_8

noncomputable section

universe u v

open scoped WithTopConvexAnalysis

variable {ι : Type u} {X : Type v}

section

variable [TopologicalSpace X] [AddCommMonoid X] [Module ℝ X] [Nonempty ι]
variable {Q : Set X} {φ : X → ι → WithTop ℝ}
variable (hφ : ∀ y : ι, ClosedConvexOn Q (fun x ↦ φ x y))

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap03/Theorem_3_1_2_4.lean
Theorem 3.1.2.4: for a nonempty index type, if each slice `x ↦ φ x y` is closed and convex on
`Q`, then the pointwise supremum over all indices is closed and convex on its finite-value
domain inside `Q`.

This is the `Δ = Set.univ` specialization of `ClosedConvexOn.pointwise_sSup` in ReasLib.
The shared operation `pointwiseSupremumOn Δ φ` takes the supremum over the index subset `Δ`,
and `pointwiseSupremumOnEffectiveDomain Q Δ φ` intersects its effective domain with `Q`. -/
#check (_root_.ClosedConvexOn.pointwise_sSup (Q := Q) (Δ := (Set.univ : Set ι)) (φ := φ)
    Set.univ_nonempty (fun y _ ↦ hφ y) :
    ClosedConvexOn (pointwiseSupremumOnEffectiveDomain Q (Set.univ : Set ι) φ)
      (pointwiseSupremumOn (Set.univ : Set ι) φ))

end

end
