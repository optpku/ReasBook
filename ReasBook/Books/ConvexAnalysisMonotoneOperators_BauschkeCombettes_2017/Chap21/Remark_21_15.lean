/-
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@27b1884b425e21534fa998f6ea571f578671cc34:ReasBook/Books/ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017/README.md (Contributors).
-/

import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap16.Remark_16_28
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap01.Text_1_0_12
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap20.Proposition_20_22
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap20.Theorem_20_25

open scoped EuclideanSpace InnerProductSpace SetValuedOperator

namespace SetValuedOperator

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
open ERealFunction

/-- Remark 21.15 (1): there exists a maximally monotone operator whose domain is not convex. A
witness is supplied by Remark 16.28. -/
theorem exists_maximallyMonotone_dom_not_convex :
    ∃ A : SetValuedOperator ℝ² ℝ², Maximal IsMonotone A ∧ ¬ Convex ℝ A.dom := by
  refine ⟨∂ oneSubSqrtAbsMaxCounterexample, ?_, ?_⟩
  · exact
      subdifferential_isMaximallyMonotone_of_mem_gammaZero
        oneSubSqrtAbsMaxCounterexample_mem_gammaZero
  · simpa using subdifferentialDomain_oneSubSqrtAbsMaxCounterexample_not_convex

/-- Remark 21.15 (2): there exists a maximally monotone operator whose range is not convex. A
witness is obtained by applying the inverse bridge to the same Remark 16.28 counterexample. -/
theorem exists_maximallyMonotone_range_not_convex :
    ∃ A : SetValuedOperator ℝ² ℝ², Maximal IsMonotone A ∧ ¬ Convex ℝ A.range := by
  refine ⟨(∂ oneSubSqrtAbsMaxCounterexample)⁻¹, ?_, ?_⟩
  · exact
      Maximal.inverse <|
        subdifferential_isMaximallyMonotone_of_mem_gammaZero
          oneSubSqrtAbsMaxCounterexample_mem_gammaZero
  · have hrange :
        ((∂ oneSubSqrtAbsMaxCounterexample)⁻¹).range =
          (∂ oneSubSqrtAbsMaxCounterexample).dom := by
      simp
    rw [hrange]
    simpa using subdifferentialDomain_oneSubSqrtAbsMaxCounterexample_not_convex

end SetValuedOperator
