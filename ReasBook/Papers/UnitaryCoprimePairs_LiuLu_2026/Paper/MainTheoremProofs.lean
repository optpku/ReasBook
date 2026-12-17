/-
Authors: Yankun Wang
-/

import UnitaryCoprimePairs_LiuLu_2026.Paper.MainApproximation
import UnitaryCoprimePairs_LiuLu_2026.Paper.VarianceLowerBoundArithmetic
import UnitaryCoprimePairs_LiuLu_2026.Paper.VarianceLowerBoundOdd

/-! The two main statements follow from the concrete finite estimates. -/
namespace Paper

/-- The common variance bound uses a cutoff depending only on the level l. -/
theorem cubic_variance_lower (kind : PairKind) : MainApproximation.CubicVarianceLower kind := by
  intro l hl
  refine ⟨144*l^2, by positivity, 1/(8*(1152*(l:ℝ)^4)^2), by positivity, ?_⟩
  intro m n hm hn hln hN
  by_cases h : l = 1
  · subst l
    simpa only [Nat.cast_one, one_pow, mul_one] using
      VarianceLowerBound.cubic_variance_one kind m n hm (by simpa using hN.le)
  · exact VarianceLowerBound.cubic_variance_target_ge_two kind l m n (by omega) hm hN.le

theorem semi_main_proof : MainTheoremStatement .semi :=
  MainApproximation.semi_main_of_cubic_variance (cubic_variance_lower .semi)

theorem unitary_main_proof : UnitaryMainStatement :=
  MainApproximation.unitary_main_of_cubic_variance (cubic_variance_lower .unitary)

end Paper
