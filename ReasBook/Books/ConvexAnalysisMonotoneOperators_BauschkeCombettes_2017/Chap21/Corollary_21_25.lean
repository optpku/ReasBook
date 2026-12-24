/-
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@27b1884b425e21534fa998f6ea571f578671cc34:ReasBook/Books/ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017/README.md (Contributors).
-/

import Mathlib
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap21.Corollary_21_23

open scoped InnerProductSpace SetValuedOperator

universe u

namespace SetValuedOperator

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Corollary 21.25: if `A : H → 2^H` is maximally monotone and has bounded domain, then `A` is
surjective, i.e. `A.range = Set.univ`. -/
theorem range_eq_univ_of_maximal_of_bounded_dom
    (A : SetValuedOperator H H) (hA : Maximal IsMonotone A)
    (hdom_bounded : Bornology.IsBounded A.dom) :
    A.range = Set.univ := by
  refine (range_eq_univ_iff_inverse_isLocallyBounded A hA).2 ?_
  intro u
  refine ⟨1, zero_lt_one, ?_⟩
  have hrange_bounded : Bornology.IsBounded (A⁻¹).range := by
    simpa [range_inverse] using hdom_bounded
  refine hrange_bounded.subset ?_
  intro x hx
  rcases (mem_image _ _ _).1 hx with ⟨y, -, hyx⟩
  exact (mem_range_iff _ _).2 ⟨y, hyx⟩

end SetValuedOperator
