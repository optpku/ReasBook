/-
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@27b1884b425e21534fa998f6ea571f578671cc34:ReasBook/Books/ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017/README.md (Contributors).
-/

import Mathlib
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap01.Text_1_0_11
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap13.Corollary_13_38
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap16.Definition_16_1
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap16.Proposition_16_10

open scoped InnerProductSpace

universe u

namespace ERealFunction

section SubdifferentialConjugation

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Corollary 16.30: if `f ∈ Γ₀(H)`, then the inverse of the subdifferential of `f` is the
subdifferential of its Fenchel conjugate `f*`, represented by `f∗[hf]`. -/
theorem inverse_subdifferential_eq_subdifferential_gammaZeroConjugate
    (f : H → Set.Ioi (⊥ : EReal)) (hf : f ∈ Γ₀(H)) :
    ((∂ f).inverse : SetValuedOperator H H) = ∂ (f∗[hf]) := by
  ext u x
  constructor
  · intro hux
    rw [SetValuedOperator.mem_inverse_iff] at hux
    simpa [gammaZeroConjugate] using
      mem_subdifferential_properConjugateIoi_of_mem_subdifferential
        (f := f) hf.2.nonempty x u hux
  · intro hxu
    have hconj : f∗[hf] ∈ Γ₀(H) := gammaZeroConjugate_mem_gammaZero hf
    have hu_sub :
        u ∈ (∂ ((f∗[hf])∗[hconj])) x := by
      simpa [gammaZeroConjugate] using
        mem_subdifferential_properConjugateIoi_of_mem_subdifferential
          (f := f∗[hf]) hconj.2.nonempty u x hxu
    have hbiconj :
        (f∗[hf])∗[hconj] = f := by
      funext z
      apply Subtype.ext
      calc
        (((f∗[hf])∗[hconj] z : Set.Ioi (⊥ : EReal)) : EReal) = (f∗[hf]).asEReal∗ z := by
          simp [gammaZeroConjugate]
        _ = f.asEReal∗∗ z := by
          have hpc :=
            properConjugateIoi_conjugate_eq_biconjugate
              (f := f) hf.2.nonempty z
          simpa [gammaZeroConjugate] using hpc
        _ = (f z : EReal) := by
          simpa [Function.asEReal] using
            congrArg (fun g : H → EReal ↦ g z) (biconjugate_eq_of_mem_gammaZero hf)
    rw [SetValuedOperator.mem_inverse_iff]
    have hu_f : u ∈ (∂ f) x := by
      simpa [hbiconj] using hu_sub
    exact hu_f

end SubdifferentialConjugation

end ERealFunction
