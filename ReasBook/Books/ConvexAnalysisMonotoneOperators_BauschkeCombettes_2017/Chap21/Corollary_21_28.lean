/-
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@27b1884b425e21534fa998f6ea571f578671cc34:ReasBook/Books/ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017/README.md (Contributors).
-/

import Mathlib
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap16.Proposition_16_27
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap18.Theorem_18_3

universe u

namespace ERealFunction

section FrechetDifferentiabilityLocus

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Corollary 21.28: if `f ∈ Γ₀(H)` and `interior (effectiveDomain f)` is nonempty, then there
exists a subset `C ⊆ interior (effectiveDomain f)` whose closure-subtype view is a dense `Gδ`
subset of `closure (effectiveDomain f)`, and such that the finite representative of `f` is
Fréchet differentiable at every point of `C`. -/
theorem exists_dense_isGδ_subset_interior_effectiveDomain_differentiableAt_toReal_of_mem_gammaZero
    {f : H → Set.Ioi (⊥ : EReal)} (hf : f ∈ Γ₀(H))
    (hinter : (interior (effectiveDomain f)).Nonempty) :
    ∃ C : Set H,
      C ⊆ interior (effectiveDomain f) ∧
      ∃ hDense : Dense (Subtype.val ⁻¹' C : Set (closure (effectiveDomain f))),
        ∃ hIsGδ : IsGδ (Subtype.val ⁻¹' C : Set (closure (effectiveDomain f))),
          ∀ x ∈ C, DifferentiableAt ℝ (fun y ↦ (f y : EReal).toReal) x := by
  have hconv : ConvexOn f (effectiveDomain f) := (mem_gammaZero_iff.mp hf).2
  have hcont : (cont f).Nonempty := by
    rcases hinter with ⟨x, hx⟩
    refine ⟨x, ?_⟩
    simpa [ContinuousPoint, ContinuousAtInEffectiveDomain] using
      continuousPoint_of_mem_interior_effectiveDomain_of_mem_gammaZero hf hx
  have hdiff :
      Dense (sourceDifferentiabilitySetInClosure f) ∧
        IsGδ (sourceDifferentiabilitySetInClosure f) :=
    dense_isGδ_differentiableAt_toReal_in_closure_effectiveDomain_of_exists_continuityPoint
      f hconv hcont
  refine ⟨sourceDifferentiabilitySet f, ?_, ?_⟩
  · intro x hx
    exact mem_interior_effectiveDomain_of_mem_cont ((mem_sourceDifferentiabilitySet_iff f x).1 hx).1
  · refine ⟨?_, ?_, ?_⟩
    · simpa [sourceDifferentiabilitySetInClosure] using hdiff.1
    · simpa [sourceDifferentiabilitySetInClosure] using hdiff.2
    · intro x hx
      exact ((mem_sourceDifferentiabilitySet_iff f x).1 hx).2

end FrechetDifferentiabilityLocus

end ERealFunction
