/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter01.Theorem_1_3_19
import ReasLib.Analysis.Convex.StrongConvex.SublevelRadius
import Mathlib.Tactic.Recall

universe u

-- S-001-L106
recall _root_.isClosed_lowerLevelSetOn {E : Type u} [TopologicalSpace E]
    (S : Set E) (f : E → ℝ) (x0 : E)
    (hCont : ContinuousOn f S) :
    IsClosed ({y : S | f y ≤ f x0} : Set S)

-- S-001-L114
recall _root_.isClosed_lowerLevelSetOn_of_isClosed {E : Type u} [TopologicalSpace E]
    (S : Set E) (f : E → ℝ) (x0 : E)
    (hS_closed : IsClosed S) (hCont : ContinuousOn f S) :
    IsClosed (lowerLevelSetOn S f x0)

#check @_root_.printedTheorem1319_falseAsStated

section Theorem1319

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/- Sun and Yuan, pp. 47–48, (1.3.36). The printed bound only on the sublevel
cannot imply convexity or boundedness. For cos on the real line at π the sublevel
is the set of all odd multiples of π, and the second derivative there is 1.
Both statements below use the corrected lower bound on the convex domain.
Relative closedness above needs no Hessian bound at all. -/

/-- Corrected Theorem 1.3.19, convexity of the anchored sublevel. -/
theorem convex_lowerLevelSetOn_of_hessian_uniformly_pos
    (S : Set E) (f : E → ℝ) (x0 : E)
    (hS_open : IsOpen S) (hS_convex : Convex ℝ S) (hC2 : ContDiffOn ℝ 2 f S)
    (hLower : ∃ m > 0, HasHessianLowerBoundOn S f m) :
    Convex ℝ (lowerLevelSetOn S f x0) := by
  obtain ⟨m, hm, hbound⟩ := hLower
  have hs := (strongConvexOn_iff_iteratedFDeriv_lower_bound hS_open hS_convex hC2 m).2 hbound
  exact ((strongConvexOn_zero).1 (hs.mono hm.le)).convex_le (f x0)

/-- Corrected Theorem 1.3.19, boundedness of the anchored sublevel. -/
theorem bounded_lowerLevelSetOn_of_hessian_uniformly_pos
    (S : Set E) (f : E → ℝ) (x0 : E)
    (hx0 : x0 ∈ S)
    (hS_open : IsOpen S) (hS_convex : Convex ℝ S) (hC2 : ContDiffOn ℝ 2 f S)
    (hLower : ∃ m > 0, HasHessianLowerBoundOn S f m) :
    Bornology.IsBounded (lowerLevelSetOn S f x0) := by
  obtain ⟨m, hm, hbound⟩ := hLower
  have hs := (strongConvexOn_iff_iteratedFDeriv_lower_bound hS_open hS_convex hC2 m).2 hbound
  have hg := ((hC2.differentiableOn two_ne_zero x0 hx0).differentiableAt
    (hS_open.mem_nhds hx0)).hasGradientAt
  exact Metric.isBounded_closedBall.subset (hs.sublevel_subset_closedBall_of_hasGradientAt hm hx0 hg)

end Theorem1319
