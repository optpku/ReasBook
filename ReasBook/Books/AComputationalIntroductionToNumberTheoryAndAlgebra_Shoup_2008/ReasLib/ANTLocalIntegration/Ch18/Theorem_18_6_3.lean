/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch18.Definition_18_6_3_ScalarAction

/-!
# Theorem 18.6.3: `V` is an `F[X]`-module (Shoup, §18.6)

With `g ⊙ α := g(τ)(α)` (Shoup's Theorem 18.8), realized by
`AnnihilatingPolynomial.polynomialSmul τ g α = (aeval τ g : A) • α`, the usual addition on `V`
together with `⊙` satisfies the module axioms `g ⊙ (h ⊙ α) = (gh) ⊙ α`,
`(g + h) ⊙ α = g ⊙ α + h ⊙ α`, `g ⊙ (α + β) = g ⊙ α + g ⊙ β` and `1 ⊙ α = α`.

The canonical bundled owner of the resulting `F[X]`-module is mathlib's type synonym
`Module.AEval F V τ` with `Module.AEval.instModulePolynomial`; the raw operation is related to it
by the transport bridge (5) below. No instance is registered on the raw `V`.
-/

public section

open Polynomial

namespace AnnihilatingPolynomial

universe u v w

variable {F : Type u} {A : Type v} {V : Type w}
  [Field F] [Ring A] [Algebra F A] [AddCommGroup V] [Module F V] [Module A V]
  [IsScalarTower F A V]

/-- Theorem 18.6.3 (1) (Shoup, §18.6): associativity of the scalar multiplication,
`g ⊙ (h ⊙ α) = (g * h) ⊙ α` for `g, h : F[X]` and `α : V`. -/
theorem smul_mul (τ : A) (g h : F[X]) (α : V) :
    polynomialSmul τ g (polynomialSmul τ h α) = polynomialSmul τ (g * h) α :=
  sorry

/-- Theorem 18.6.3 (2) (Shoup, §18.6): additivity in the polynomial variable,
`(g + h) ⊙ α = g ⊙ α + h ⊙ α` for `g, h : F[X]` and `α : V`. -/
theorem add_smul (τ : A) (g h : F[X]) (α : V) :
    polynomialSmul τ (g + h) α = polynomialSmul τ g α + polynomialSmul τ h α :=
  sorry

/-- Theorem 18.6.3 (3) (Shoup, §18.6): additivity in the vector variable,
`g ⊙ (α + β) = g ⊙ α + g ⊙ β` for `g : F[X]` and `α, β : V`. -/
theorem smul_add (τ : A) (g : F[X]) (α β : V) :
    polynomialSmul τ g (α + β) = polynomialSmul τ g α + polynomialSmul τ g β :=
  sorry

/-- Theorem 18.6.3 (4) (Shoup, §18.6): unitality, `1 ⊙ α = α` for `α : V`. -/
theorem one_smul (τ : A) (α : V) :
    polynomialSmul τ (1 : F[X]) α = α :=
  sorry

/-- Theorem 18.6.3 (5) (Shoup, §18.6): the source operation is the restriction of the
canonical `F[X]`-module action on mathlib's `Module.AEval F V τ`, i.e.
`Module.AEval.of F V τ (g ⊙ α) = g • Module.AEval.of F V τ α`. -/
theorem aeval_module_of (τ : A) (g : F[X]) (α : V) :
    Module.AEval.of F V τ (polynomialSmul τ g α) =
      g • Module.AEval.of F V τ α :=
  sorry

end AnnihilatingPolynomial

end

/-! Canonical-reuse checks: mathlib's `F[X]`-module owner and the endomorphism specialization. -/
#check Module.AEval
#check Module.AEval.instModulePolynomial
#check Module.AEval.instIsScalarTowerOrigPolynomial
#check Module.AEval.of_aeval_smul
#check AnnihilatingPolynomial.polynomialSmul_end
