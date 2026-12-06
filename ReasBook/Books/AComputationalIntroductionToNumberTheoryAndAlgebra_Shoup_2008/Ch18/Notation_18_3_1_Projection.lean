/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch18.Notation_18_1_1_Pairing
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch18.Theorem_18_3_3_AlgorithmMP
public import Mathlib.LinearAlgebra.Dual.Defs

/-!
# Projected sequences `Ψ_π` (Shoup, §18.3, Notation 18.3.1)

For a linear functional `π : Module.Dual F V` and a sequence `Ψ : ℕ → V`, the source considers the
projected sequence `Ψ_π = {π(αᵢ)} : ℕ → F`. The main observation is that the pairing `g ⋆ Ψ_π`
of `Notation 18.1.1` is the image of the pairing `g ⋆ Ψ` under `π`:
`g ⋆ Ψ_π = π(g ⋆ Ψ)`. Consequently, a generating polynomial of `Ψ` is a generating polynomial of
`Ψ_π`, and the minimal polynomial of `Ψ_π` divides that of `Ψ`.

The primitive owner is `projectedSequence`; the transfer of generating polynomials is a theorem
over the existing `IsGeneratingPolynomialOfSequence` owner.
-/

public section

open Polynomial

namespace GeneratingPolynomial

universe u v

variable {F : Type u} {V : Type v} [Field F] [AddCommGroup V] [Module F V]

/-- The projected sequence `Ψ_π = {π(αᵢ)}ᵢ` of the functional `π` applied to the sequence `Ψ`:
the composite `ℕ → V → F`, i.e. `i ↦ π(Ψ i)`. -/
noncomputable def projectedSequence (π : Module.Dual F V) (Ψ : ℕ → V) : ℕ → F :=
  fun i ↦ π (Ψ i)

/-- Evaluation companion for `projectedSequence`: its `i`-th term is `π(αᵢ)`, the boxed formula
`Ψ_π = {π(αᵢ)}` of the source. -/
theorem projectedSequence_apply (π : Module.Dual F V) (Ψ : ℕ → V) (i : ℕ) :
    projectedSequence π Ψ i = π (Ψ i) :=
  sorry

/-- The source's pairing identity `g ⋆ Ψ_π = π(g ⋆ Ψ)` for every polynomial `g ∈ F[X]`. -/
theorem star_projectedSequence (π : Module.Dual F V) (Ψ : ℕ → V) (g : F[X]) :
    star g (projectedSequence π Ψ) = π (star g Ψ) :=
  sorry

/-- The source's observation that `φ` is a generating polynomial for `Ψ_π`: if `φ` is a generating
polynomial for `Ψ`, then `φ ⋆ Ψ_π = π(φ ⋆ Ψ) = 0`, and likewise after shifting by any power of
`X`, so `φ` generates the projected sequence `Ψ_π`. -/
theorem isGeneratingPolynomial_projectedSequence (π : Module.Dual F V) (Ψ : ℕ → V) (g : F[X])
    (hg : IsGeneratingPolynomialOfSequence Ψ g) :
    IsGeneratingPolynomialOfSequence (projectedSequence π Ψ) g :=
  sorry

/-- The source's explicit instance of the generating property: for every `i ≥ 0`, the polynomial
`Xⁱ φ` generates `Ψ_π` whenever `φ` generates `Ψ`; this is
`(Xⁱ φ) ⋆ Ψ_π = π((Xⁱ φ) ⋆ Ψ) = π(0) = 0`. -/
theorem isGeneratingPolynomial_of_projectedSequence_X_pow_mul (π : Module.Dual F V)
    (Ψ : ℕ → V) (φ : F[X]) (hφ : IsGeneratingPolynomialOfSequence Ψ φ) (i : ℕ) :
    IsGeneratingPolynomialOfSequence (projectedSequence π Ψ) (X ^ i * φ) :=
  sorry

end GeneratingPolynomial

end
