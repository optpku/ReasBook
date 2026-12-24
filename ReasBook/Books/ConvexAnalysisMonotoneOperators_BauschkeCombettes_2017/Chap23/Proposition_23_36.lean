/-
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@27b1884b425e21534fa998f6ea571f578671cc34:ReasBook/Books/ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017/README.md (Contributors).
-/

import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap01.Text_1_0_11
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap21.Corollary_21_23
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap21.Corollary_21_24
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap21.Corollary_21_25

open scoped InnerProductSpace SetValuedOperator

universe u

namespace SetValuedOperator

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Proposition 23.36 (1): if `A : H → 2^H` is maximally monotone and `A⁻¹` is locally bounded
everywhere on `H`, then the zero set `A.zeros` is nonempty. -/
theorem Maximal.zeros_nonempty_of_inverse_isLocallyBounded
    {A : SetValuedOperator H H} (hA : Maximal IsMonotone A)
    (hloc : (A⁻¹).IsLocallyBounded) :
    A.zeros.Nonempty := by
  have hrange : A.range = Set.univ :=
    (range_eq_univ_iff_inverse_isLocallyBounded A hA).2 hloc
  have hzero_range : (0 : H) ∈ A.range := by
    simp [hrange]
  rcases (mem_range_iff A 0).1 hzero_range with ⟨x, hx⟩
  exact ⟨x, by simpa using hx⟩

/-- Proposition 23.36 (2): if `A : H → 2^H` is maximally monotone and
`Metric.infEDist (0 : H) (A x) → +∞` as `‖x‖ → +∞`, then the zero set `A.zeros` is nonempty. -/
theorem Maximal.zeros_nonempty_of_tendsto_infEDist_zero
    {A : SetValuedOperator H H} (hA : Maximal IsMonotone A)
    (hinf :
      Filter.Tendsto (fun x : H ↦ Metric.infEDist (0 : H) (A x))
        (Filter.comap (fun x : H ↦ ‖x‖) Filter.atTop) (nhds (⊤ : ENNReal))) :
    A.zeros.Nonempty := by
  exact Maximal.zeros_nonempty_of_inverse_isLocallyBounded hA
    (inverse_isLocallyBounded_of_maximal_of_tendsto_infEDist_zero A hA hinf)

/-- Proposition 23.36 (3): if `A : H → 2^H` is maximally monotone and `A.dom` is bounded, then
the zero set `A.zeros` is nonempty. -/
theorem Maximal.zeros_nonempty_of_bounded_dom
    {A : SetValuedOperator H H} (hA : Maximal IsMonotone A)
    (hdom_bounded : Bornology.IsBounded A.dom) :
    A.zeros.Nonempty := by
  exact Maximal.zeros_nonempty_of_inverse_isLocallyBounded hA
    ((range_eq_univ_iff_inverse_isLocallyBounded A hA).1
      (range_eq_univ_of_maximal_of_bounded_dom A hA hdom_bounded))

end SetValuedOperator
