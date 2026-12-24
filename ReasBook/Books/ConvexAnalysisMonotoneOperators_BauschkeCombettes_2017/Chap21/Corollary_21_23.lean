/-
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@27b1884b425e21534fa998f6ea571f578671cc34:ReasBook/Books/ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017/README.md (Contributors).
-/

import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap01.Text_1_0_12
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap20.Proposition_20_22
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap21.Corollary_21_20

open scoped InnerProductSpace SetValuedOperator

universe u

namespace SetValuedOperator

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Corollary 21.23: let `A : H → 2^H` be maximally monotone. Then `A` is surjective, i.e.
`A.range = Set.univ`, if and only if `A⁻¹` is locally bounded everywhere on `H`. -/
theorem range_eq_univ_iff_inverse_isLocallyBounded
    (A : SetValuedOperator H H) (hA : Maximal IsMonotone A) :
    A.range = Set.univ ↔ (A⁻¹).IsLocallyBounded := by
  simpa using (isLocallyBounded_iff_dom_eq_univ A⁻¹ (Maximal.inverse hA)).symm

end SetValuedOperator
