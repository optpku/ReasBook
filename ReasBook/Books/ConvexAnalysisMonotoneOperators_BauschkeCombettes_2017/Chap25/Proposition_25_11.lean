/-
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@27b1884b425e21534fa998f6ea571f578671cc34:ReasBook/Books/ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017/README.md (Contributors).
-/

import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap21.Corollary_21_14
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap25.Definition_25_10

open scoped InnerProductSpace SetValuedOperator

universe u

namespace SetValuedOperator

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Every point of the Fitzpatrick effective domain of a maximally monotone operator lies in the
product of the closures of its domain and range. -/
theorem dom_fitzpatrick_subset_closure_dom_prod_closure_range_of_maximal
    {A : SetValuedOperator H H} (hA_max : Maximal IsMonotone A) :
    ERealFunction.dom (F[A]) ⊆ closure A.dom ×ˢ closure A.range := by
  intro p hp
  refine ⟨?_, ?_⟩
  · exact fst_image_dom_fitzpatrick_subset_closure_dom A hA_max ⟨p, hp, rfl⟩
  · have hp_snd : p.2 ∈ A.sndImageDomFitzpatrick := ⟨p, hp, rfl⟩
    have hsnd :
        closure A.range = closure A.sndImageDomFitzpatrick :=
      closure_range_eq_closure_snd_image_dom_fitzpatrick_of_maximal A hA_max
    simpa [hsnd] using (subset_closure hp_snd : p.2 ∈ closure A.sndImageDomFitzpatrick)

/-- Proposition 25.11: if `A` is maximally monotone and `3*` monotone, then the closure of
`dom F_A`, formalized by `ERealFunction.dom (F[A])`, is `closure A.dom ×ˢ closure A.range`. -/
theorem closure_dom_fitzpatrick_eq_closure_dom_prod_closure_range_of_maximal_threeStarMonotone
    {A : SetValuedOperator H H} (hA_max : Maximal IsMonotone A)
    (hA_threeStar : A.IsThreeStarMonotone) :
    closure (ERealFunction.dom (F[A])) = closure A.dom ×ˢ closure A.range := by
  apply le_antisymm
  · exact closure_minimal
      (dom_fitzpatrick_subset_closure_dom_prod_closure_range_of_maximal hA_max)
      (isClosed_closure.prod isClosed_closure)
  · rw [← closure_prod_eq]
    exact closure_mono hA_threeStar.subset_dom_fitzpatrickFunction

end SetValuedOperator
