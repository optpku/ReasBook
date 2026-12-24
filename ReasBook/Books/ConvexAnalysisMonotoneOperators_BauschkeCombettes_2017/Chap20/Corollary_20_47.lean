/-
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@27b1884b425e21534fa998f6ea571f578671cc34:ReasBook/Books/ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017/README.md (Contributors).
-/

import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap09.Definition_9_12
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap13.Corollary_13_38
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap13.Proposition_13_36
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap20.Definition_20_20
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap20.PairingEqualityOperator
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap20.Theorem_20_46

open scoped InnerProductSpace
open ERealFunction
open WithLp

universe u

namespace SetValuedOperator

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

attribute [-instance] Prod.toNorm Prod.seminormedAddCommGroup Prod.normedAddCommGroup
attribute [-instance] Prod.normedSpace Prod.pseudoMetricSpaceMax

attribute [local instance] ERealFunction.prod_pseudoMetricSpace_l2
attribute [local instance] ERealFunction.prod_normedAddCommGroup_l2
attribute [local instance] ERealFunction.prod_normedSpace_l2
attribute [local instance] ERealFunction.prod_innerProductSpace_l2

-- Proof sketch: `hF` gives properness of `F`, while autoconjugacy and Proposition 13.36 yield the
-- pointwise lower bounds `⟪x, u⟫ ≤ F (x, u)` and `⟪x, u⟫ ≤ (F∗)ᵀ (x, u)`. Apply Theorem 20.46 to
-- the transpose-conjugate contact operator `pairingEqualityOperator (F∗ᵀ[hF])`;
-- autoconjugacy identifies this operator with the original pairing-contact operator
-- `pairingEqualityOperator F`.
/-- For an autoconjugate member `F ∈ Γ₀(H × H)`, the canonical packaged transpose-conjugate
`F∗ᵀ[hF]` is exactly `F`. -/
theorem gammaZeroConjugateTranspose_eq_of_autoconjugate
    (F : H × H → Set.Ioi (⊥ : EReal)) (hF : F ∈ Γ₀(H × H))
    (hauto : autoconjugate F.asEReal) :
    F∗ᵀ[hF] = F := by
  -- Compare the two packaged `Γ₀` representatives pointwise after coercing back to `EReal`.
  funext p
  rcases p with ⟨x, u⟩
  apply Subtype.ext
  -- Autoconjugacy rewrites the transpose-conjugate value to the original one.
  simpa [gammaZeroConjugateTranspose_apply, gammaZeroConjugate_apply] using
    conjugate_swap_eq_of_autoconjugate hauto x u

/-- Corollary 20.47: on a real Hilbert space, if `F ∈ Γ₀(H × H)` is autoconjugate, then the
operator defined by `gra A = {(x, u) | F (x, u) = ⟪x, u⟫}` is maximally monotone. -/
theorem pairingEqualityOperator_isMaximallyMonotone_of_mem_gammaZero_of_autoconjugate
    (F : H × H → Set.Ioi (⊥ : EReal)) (hF : F ∈ Γ₀(H × H))
    (hauto : autoconjugate F.asEReal) :
    Maximal IsMonotone (pairingEqualityOperator F) := by
  have hF_proper : IsProper F.asEReal := isProper_of_mem_gammaZero hF
  have hF_conv : IsConvex F.asEReal := by
    -- Membership in `Γ₀` packages the convexity needed by Theorem 20.46.
    exact (mem_gamma_iff _).1 (asEReal_mem_gamma_of_mem_gammaZero hF) |>.1
  have hFstar_proper : IsProper F.asEReal∗ := by
    have h := isProper_of_mem_gammaZero (gammaZeroConjugate_mem_gammaZero hF)
    have hfun : (fun x ↦ (F∗[hF] x : EReal)) = F.asEReal∗ :=
      funext fun x ↦ gammaZeroConjugate_apply F hF x
    rw [hfun] at h
    exact h
  have hF_ge : ∀ x u : H, pairing (x, u) ≤ F.asEReal (x, u) := by
    -- Proposition 13.36 gives the primal lower bound for a proper autoconjugate function.
    intro x u
    simpa [pairing_apply] using pairing_le_autoconjugate hF_proper hauto x u
  have hFstarT_ge : ∀ x u : H, pairing (x, u) ≤ ((F.asEReal∗)ᵀ) (x, u) := by
    -- The conjugate lower bound is the second input of Theorem 20.46.
    intro x u
    simpa [pairing_apply, transpose_apply, real_inner_comm] using
      pairing_le_conjugate_of_autoconjugate hF_proper hauto u x
  have hmax_raw : Maximal IsMonotone (pairingEqualityOperator ((F.asEReal∗)ᵀ)) := by
    -- Apply Theorem 20.46(ii) to the raw `EReal` representative `F.asEReal`.
    exact pairingEqualityOperator_conjugateTranspose_isMaximallyMonotone
      (F := F.asEReal) hFstarT_ge hF_conv hFstar_proper hF_ge
  have hmax_pkg : Maximal IsMonotone (pairingEqualityOperator (F∗ᵀ[hF])) := by
    have hop : pairingEqualityOperator (F∗ᵀ[hF]) = pairingEqualityOperator ((F.asEReal∗)ᵀ) := by
      ext x u
      change ((F∗ᵀ[hF] (x, u) : Set.Ioi (⊥ : EReal)) : EReal) = ((⟪x, u⟫_ℝ : ℝ) : EReal) ↔
        ((F.asEReal∗)ᵀ) (x, u) = ((⟪x, u⟫_ℝ : ℝ) : EReal)
      rfl
    rw [hop]
    exact hmax_raw
  -- Autoconjugacy identifies the packaged transpose-conjugate with the original `F`.
  simpa [gammaZeroConjugateTranspose_eq_of_autoconjugate F hF hauto] using hmax_pkg

end SetValuedOperator
