/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch18.Notation_18_3_1_Projection

/-!
# Notation 18.3.1: projected sequences and divisibility of minimal polynomials (Shoup, §18.3)

For a dual functional `π ∈ 𝒟_F(V)` and a sequence `Ψ = {αᵢ}ᵢ in an `F`-vector space `V`, the
projected sequence `Ψ_π = {π(αᵢ)}ᵢ` is `GeneratingPolynomial.projectedSequence π Ψ`, with
`Ψ_π i = π(Ψ i)` given by `projectedSequence_apply`. The first clause of the notation — every
generating polynomial of `Ψ` generates `Ψ_π`, via `g ⋆ Ψ_π = π(g ⋆ Ψ)` — is owned by the
foundation lemmas `star_projectedSequence` and `isGeneratingPolynomial_projectedSequence` (with
`isGeneratingPolynomial_of_projectedSequence_X_pow_mul` for the shifts `Xⁱ φ`). The labeled entry
below records the resulting second clause: the minimal polynomial `φ_π` of `Ψ_π` divides `φ`.
-/

public section

namespace GeneratingPolynomial

open Polynomial

universe u v

variable {F : Type u} {V : Type v} [Field F] [AddCommGroup V] [Module F V]

/-- Notation 18.3.1. Let `φ ∈ F[X]` be the minimal polynomial of the linearly generated sequence
`Ψ` and `φ_π ∈ F[X]` the minimal polynomial of the projected sequence `Ψ_π = {π(αᵢ)}`. Since `φ_π`
divides every generating polynomial of `Ψ_π`, and since `φ` is a generating polynomial for `Ψ_π`
(foundation lemma `isGeneratingPolynomial_projectedSequence`), it follows that `φ_π` divides `φ`. -/
theorem minimalPolynomial_dvd_of_projectedSequence (π : Module.Dual F V) (Ψ : ℕ → V)
    (φ : F[X]) (hφ : IsMinimalPolynomial Ψ φ)
    (φπ : F[X]) (hφπ : IsMinimalPolynomial (projectedSequence π Ψ) φπ) :
    φπ ∣ φ :=
  sorry

end GeneratingPolynomial

end
