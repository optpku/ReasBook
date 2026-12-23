/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import ReasLib.Analysis.Convex.Combination

noncomputable section

open scoped BigOperators

universe u v w z

variable {𝕜 : Type u} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
variable {ι : Type v}
variable {E : Type w} [AddCommGroup E] [Module 𝕜 E]
variable {β : Type z} [AddCommGroup β] [LinearOrder β] [IsOrderedAddMonoid β]
  [Module 𝕜 β] [IsStrictOrderedModule 𝕜 β]

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap03/Theorem_3_1.lean
The value of a convex function at a finite convex combination of points in its domain is
bounded above by its maximum over the indexed family.
-/
#check (_root_.ConvexOn.le_sup_of_isConvexCombination :
  ∀ [Fintype ι] {C : Set E} {f : E → β}, ConvexOn 𝕜 C f →
    ∀ {points : ι → E} {x : E} (hx : Convexity.IsConvexCombination 𝕜 points x),
      (∀ i, points i ∈ C) →
        f x ≤ Finset.univ.sup' (Finset.univ_nonempty_iff.mpr hx.nonempty) (fun i ↦ f (points i)))

#check (_root_.Convexity.IsConvexCombination.mem_convexHull :
  ∀ {points : ι → E} {x : E}, Convexity.IsConvexCombination 𝕜 points x →
    x ∈ convexHull 𝕜 (Set.range points))

#check (_root_.Convexity.IsConvexCombination.nonempty :
  ∀ {points : ι → E} {x : E}, Convexity.IsConvexCombination 𝕜 points x → Nonempty ι)

#check (_root_.ConvexOn.exists_ge_of_isConvexCombination :
  ∀ {C : Set E} {f : E → β}, ConvexOn 𝕜 C f →
    ∀ {points : ι → E} {x : E}, Convexity.IsConvexCombination 𝕜 points x →
      Set.range points ⊆ C → ∃ i, f x ≤ f (points i))

#check (_root_.Finset.univ_filter_ne_zero_nonempty_of_sum_eq_one :
  ∀ [Fintype ι] (α : ι → 𝕜), (∑ i, α i) = 1 →
    (Finset.univ.filter fun i ↦ α i ≠ 0).Nonempty)

#check (_root_.ConvexOn.le_sup_filter_ne_zero_of_sum_eq_one :
  ∀ [Fintype ι] {C : Set E} {f : E → β} {points : ι → E},
    ConvexOn 𝕜 C f → ∀ (α : ι → 𝕜), (∀ i, 0 ≤ α i) →
      ∀ (hαsum : ∑ i, α i = 1), (∀ i, α i ≠ 0 → points i ∈ C) →
        f (∑ i, α i • points i) ≤
          (Finset.univ.filter fun i ↦ α i ≠ 0).sup'
            (Finset.univ_filter_ne_zero_nonempty_of_sum_eq_one α hαsum)
            (fun i ↦ f (points i)))
