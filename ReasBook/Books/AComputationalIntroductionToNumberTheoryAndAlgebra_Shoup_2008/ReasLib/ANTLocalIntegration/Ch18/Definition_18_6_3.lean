/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch18.Definition_18_6_3_ScalarAction

/-!
# Scalar multiplication induced by a linear transformation (Shoup, §18.6)

Shoup's Definition 18.6.3 fixes a linear transformation `τ ∈ L_F(V)` and defines the binary
"scalar multiplication" `⊙ : F[X] × V → V` given by `g ⊙ α := g(τ)(α)`, equivalently
`g ⊙ α = ∑ᵢ aᵢ τⁱ(α)` for `g = ∑ᵢ aᵢ Xⁱ`. This is exactly the operation
`g ⊙ α = (aeval τ g) • α`.

The raw operation is owned by `AnnihilatingPolynomial.polynomialSmul` in the foundation module
`Ch18/Definition_18_6_3_ScalarAction.lean`; the canonical owner of the resulting `F[X]`-module
structure (Theorem 18.8) is mathlib's `Module.AEval`, referenced through the reuse checks below.
-/

public section

open Polynomial

namespace AnnihilatingPolynomial

universe u w

/-- Definition 18.6.3: for a fixed `τ ∈ L_F(V)` the "scalar multiplication" `⊙` maps
`g : F[X]` and `α : V` to `g ⊙ α := g(τ)(α)`; if `g = ∑ᵢ aᵢ Xⁱ`, then
`g ⊙ α = ∑ᵢ aᵢ τⁱ(α)`. Here `g(τ)` is `aeval τ g : Module.End F V`, applied to `α`; the
displayed sum is the form of the foundation companion `polynomialSmul_eq_sum` for the
endomorphism algebra. -/
theorem polynomialSmul_definition {F V : Type u} [Field F] [AddCommGroup V] [Module F V]
    (τ : V →ₗ[F] V) (g : F[X]) (α : V) :
    (aeval τ g : Module.End F V) α = g.sum (fun i a ↦ a • ((τ : Module.End F V) ^ i) α) :=
  sorry

end AnnihilatingPolynomial

end

/- Canonical reuse: mathlib already owns the `F[X]`-module structure induced by `τ` via
`Module.AEval`. -/
#check Module.AEval
#check Module.AEval.instModulePolynomial
#check Module.AEval.of_aeval_smul
