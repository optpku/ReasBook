/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Polynomial.Module.AEval
public import Mathlib.Algebra.Polynomial.AlgebraMap

/-!
# Scalar multiplication induced by an algebra element (Shoup, §18.6)

For a fixed `F`-linear map `τ ∈ L_F(V)` Shoup (Definition 18.6.3) defines a "scalar
multiplication" `⊙ : F[X] × V → V` by `g ⊙ α := g(τ)(α)`, i.e. `g ⊙ α = ∑ᵢ aᵢ τⁱ(α)` when
`g = ∑ᵢ aᵢ Xⁱ`. The operation is exactly `g ⊙ α = (aeval τ g) • α`, and together with the
usual addition it makes `V` into an `F[X]`-module (Theorem 18.8).

Everything is stated over the abstract layer `[Field F] [Ring A] [Algebra F A] [Module F V]
[Module A V] [IsScalarTower F A V]` with `τ : A`, matching
`Ch18/Definition_18_1_2_Annihilating.lean` and `Ch18/Theorem_18_6_4_Cyclic.lean`.
Instantiating `A := Module.End F V` recovers the source's `τ ∈ L_F(V)`; the evaluation
`Polynomial.aeval τ` is the substitution `g ↦ g(τ)`, so the raw binary operation `⊙` is
`AnnihilatingPolynomial.polynomialSmul τ g α = (aeval τ g) • α`.

The canonical owner of the resulting `F[X]`-module structure is mathlib's
`Module.AEval F V τ` (a type synonym of `V` with `f • m = aeval τ f • m`); the bridges below
relate the raw operation to it without re-registering any instance on the raw `V`.
-/

public section

open Polynomial

namespace AnnihilatingPolynomial

universe u v w

variable {F : Type u} {A : Type v} {V : Type w}
  [Field F] [Ring A] [Algebra F A] [AddCommGroup V] [Module F V] [Module A V]
  [IsScalarTower F A V]

/-- The scalar-multiplication operation `⊙` of Shoup §18.6, as a raw binary function
`F[X] → V → V`: for a fixed `τ : A` it sends `g : F[X]` and `α : V` to `g ⊙ α = g(τ)(α)`,
realized as `(aeval τ g : A) • α`. This is the curried source operation whose uncurried form
is `⊙ : F[X] × V → V`. -/
noncomputable def polynomialSmul (τ : A) (g : F[X]) (α : V) : V :=
  (aeval τ g : A) • α

/-- Unfolding companion of `polynomialSmul`: `polynomialSmul τ g α` is definitionally the
evaluation action `(aeval τ g : A) • α`, i.e. `g(τ)(α)`. -/
theorem polynomialSmul_def (τ : A) (g : F[X]) (α : V) :
    polynomialSmul τ g α = (aeval τ g : A) • α :=
  sorry

/-- Sum-form companion of `polynomialSmul`, the literal source formula (Definition 18.6.3):
for `g = ∑ᵢ aᵢ Xⁱ` one has `g ⊙ α = ∑ᵢ aᵢ τⁱ(α)`; here the sum runs over `g.sum`, so
`polynomialSmul τ g α = ∑ᵢ (g.coeff i) • (τ ^ i) • α`. -/
theorem polynomialSmul_eq_sum (τ : A) (g : F[X]) (α : V) :
    polynomialSmul τ g α = g.sum (fun i a => a • (τ ^ i) • α) :=
  sorry

/-- Generator companion of `polynomialSmul`: `X ⊙ α = τ(α)`, matching `g = X : F[X]` in the
source. -/
theorem polynomialSmul_X (τ : A) (α : V) :
    polynomialSmul τ (X : F[X]) α = τ • α :=
  sorry

/-- Power companion of `polynomialSmul`: `Xⁿ ⊙ α = τⁿ(α)`, matching the summand `aᵢ τⁱ(α)` in
the source formula. -/
theorem polynomialSmul_X_pow (τ : A) (n : ℕ) (α : V) :
    polynomialSmul τ ((X : F[X]) ^ n) α = (τ ^ n) • α :=
  sorry

/-- Transport companion of `polynomialSmul` to mathlib's canonical induced `F[X]`-module
owner `Module.AEval F V τ`: the source operation `g ⊙ α` is sent by `Module.AEval.of F V τ`
to the module action `g • (Module.AEval.of F V τ α)`. -/
theorem polynomialSmul_aeval_module_of (τ : A) (g : F[X]) (α : V) :
    Module.AEval.of F V τ (polynomialSmul τ g α) =
      g • (Module.AEval.of F V τ α) :=
  sorry

/-- Source specialization of `polynomialSmul` recovering the case `τ ∈ L_F(V)` from
Definition 18.6.3: taking the algebra `A := Module.End F V'`, the scalar multiplication
`(aeval τ g) • α` is the endomorphism application `g(τ)(α)`, spelled through the underlying
function of `aeval τ g`. -/
theorem polynomialSmul_end {F : Type u} [Field F] {V' : Type w} [AddCommGroup V'] [Module F V']
    (τ : V' →ₗ[F] V') (g : F[X]) (α : V') :
    polynomialSmul (F := F) (V := V') (A := Module.End F V') τ g α =
      ((aeval τ g : Module.End F V') : V' → V') α :=
  sorry

end AnnihilatingPolynomial

end
