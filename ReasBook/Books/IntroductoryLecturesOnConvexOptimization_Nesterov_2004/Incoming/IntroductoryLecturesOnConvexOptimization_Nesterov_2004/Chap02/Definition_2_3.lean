/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import ReasLib.Analysis.Convex.Set

section

universe u v

variable {𝕜 : Type u} {E : Type v}
variable [Semiring 𝕜] [PartialOrder 𝕜] [AddCommMonoid E] [SMul 𝕜 E]

/- The predicate `Convex ℝ Q` expresses convexity of a subset `Q` of a finite-dimensional real
vector space. The general predicate `Convex 𝕜` applies to subsets of `E` over `𝕜`. -/
#check (_root_.Convex 𝕜 : Set E → Prop)

/- Convexity is equivalent to closure under two-point combinations with nonnegative weights
that sum to one. -/
#check (_root_.convex_iff_add_mem : ∀ {s : Set E}, Convex 𝕜 s ↔
      ∀ ⦃x : E⦄, x ∈ s → ∀ ⦃y : E⦄, y ∈ s → ∀ ⦃a b : 𝕜⦄,
        0 ≤ a → 0 ≤ b → a + b = 1 → a • x + b • y ∈ s)

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap02/Definition_2_3.lean: Definition 2.3. -/
/-- A set `Q ⊆ ℝⁿ` is convex exactly when it contains every two-point convex
combination `α • x + (1 - α) • y` with `α ∈ [0, 1]`. -/
theorem convex_iff_unit_interval_smul_add_mem {n : ℕ}
    {Q : Set (EuclideanSpace ℝ (Fin n))} :
    Convex ℝ Q ↔
      ∀ ⦃x : EuclideanSpace ℝ (Fin n)⦄, x ∈ Q →
        ∀ ⦃y : EuclideanSpace ℝ (Fin n)⦄, y ∈ Q →
          ∀ ⦃α : ℝ⦄, 0 ≤ α → α ≤ 1 → α • x + (1 - α) • y ∈ Q := by
  constructor
  · intro hQ x hx y hy α hα hα_le_one
    exact (_root_.convex_iff_smul_add_sub_mem Q).mp hQ hx hy ⟨hα, hα_le_one⟩
  · intro hQ
    apply (_root_.convex_iff_smul_add_sub_mem Q).mpr
    intro x y hx hy α hα
    exact hQ hx hy hα.1 hα.2

/- A convex set contains the segment between any two of its points. -/
#check (_root_.Convex.segment_subset : ∀ {s : Set E}, Convex 𝕜 s →
  ∀ {x y : E}, x ∈ s → y ∈ s → segment 𝕜 x y ⊆ s)

/- The intersection of two convex sets is convex. -/
#check (_root_.Convex.inter : ∀ {s t : Set E}, Convex 𝕜 s → Convex 𝕜 t → Convex 𝕜 (s ∩ t))

end
