/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter04.Theorem_4_3_3

/-!
# Boundedness of the convex initial level in Theorem 4.3.3

Only the lower Hessian bound on the sublevel is needed. No growth condition
outside that set is used.
-/

open Filter Topology

namespace PolakRibierePolyakConjugateGradientMethod

variable {n : ℕ} {f : ConjugateGradientPoint n → ℝ}
  (p : PolakRibierePolyakConjugateGradientMethod n f)

local notation "K" => lowerLevelSetOn Set.univ f p.x0

theorem boundedLevel (hf : ContDiff ℝ 2 f) (hv : Convex ℝ K)
    {m : ℝ} (hm : 0 < m) (h : HasLowerLevelHessianLowerBound Set.univ f p.x0 m) :
    Bornology.IsBounded K := by
  refine (Metric.isBounded_iff_subset_closedBall p.x0).mpr
    ⟨2 * ‖gradient f p.x0‖ / m, ?_⟩
  intro y hy
  rw [Metric.mem_closedBall, dist_eq_norm, le_div_iff₀ hm]
  by_cases he : y = p.x0
  · simp [he]
  have h₀ : p.x0 ∈ K := ⟨Set.mem_univ _, le_rfl⟩
  have hl := lineRemainder_lowerBound_onLevelSet f hf p hv m h h₀ hy
  have he' := neg_le_abs (inner ℝ (gradient f p.x0) (y - p.x0))
  have h1 := he'.trans (abs_real_inner_le_norm _ _)
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr (sub_ne_zero.mpr he))
  linarith [hy.2]

end PolakRibierePolyakConjugateGradientMethod
