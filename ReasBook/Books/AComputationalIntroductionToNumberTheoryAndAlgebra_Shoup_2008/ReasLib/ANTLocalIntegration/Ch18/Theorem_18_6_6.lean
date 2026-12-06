/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch18.Theorem_18_6_4_Cyclic
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch18.Definition_18_6_3_ScalarAction

/-!
# Theorem 18.6.6 (Shoup §18.6, quoted internally as Theorem 18.11)

Source (Shoup, *A Computational Introduction to Number Theory and Algebra*, §18.6): let
`α ∈ V` have minimal polynomial `f ∈ F[X]` under `τ`, with `f ≠ 0`, and let `g ∈ F[X]`.
Then `g ⊙ α` has minimal polynomial `f / gcd(f, g)` under `τ`, where `⊙` is the source scalar
multiplication `g ⊙ α = g(τ)(α)` of `Ch18/Definition_18_6_3_ScalarAction.lean`.

The minimal-polynomial owners `minimalPolyUnder` and `IsMinimalPolyUnder` live in
`Ch18/Theorem_18_6_4_Cyclic.lean`. The main labeled entry uses the source's `⊙`-form; the
canonical `aeval`/`•` spelling and the endomorphism specialization recovering `τ ∈ L_F(V)`
are companion statements.
-/

public section

open Polynomial

namespace AnnihilatingPolynomial

universe u v w

variable {F : Type u} {A : Type v} {V : Type w}
  [Field F] [Ring A] [Algebra F A] [AddCommGroup V] [Module F V] [Module A V]
  [IsScalarTower F A V]

/-- Annihilator characterization of the minimal polynomial: `minimalPolyUnder τ α` divides `p`
exactly when `p ⊙ α = (aeval τ p) • α` vanishes. -/
theorem minimalPolyUnder_dvd_iff_aeval_smul_eq_zero (τ : A) (α : V) (p : Polynomial F) :
    minimalPolyUnder τ α ∣ p ↔ (aeval τ p : A) • α = 0 :=
  sorry

/-- Theorem 18.6.6 (Shoup, §18.6; quoted internally as Theorem 18.11). Let `τ : A` act on the
`F`-module `V` compatibly with the `F`-structure and let `α ∈ V` have minimal polynomial
`f : F[X]` under `τ`, with `f ≠ 0`. Then for `g : F[X]` the vector
`g ⊙ α = (aeval τ g) • α` has minimal polynomial `f / gcd(f, g)` under `τ`, i.e.
`IsMinimalPolyUnder τ (polynomialSmul τ g α) (f /ₘ normalize (EuclideanDomain.gcd f g))`. -/
theorem minimalPolyUnder_polynomialSmul (τ : A) (α : V) (f g : Polynomial F) [DecidableEq F]
    (hf : IsMinimalPolyUnder τ α f) (hf0 : f ≠ 0) :
    IsMinimalPolyUnder τ (polynomialSmul τ g α) (f /ₘ normalize (EuclideanDomain.gcd f g)) :=
  sorry

/-- Canonical `aeval`/`•` spelling of Theorem 18.6.6: if `α` has nonzero minimal polynomial `f`
under `τ`, then `(aeval τ g) • α` has minimal polynomial `f / gcd(f, g)` under `τ`. -/
theorem minimalPolyUnder_aeval_smul (τ : A) (α : V) (f g : Polynomial F) [DecidableEq F]
    (hf : IsMinimalPolyUnder τ α f) (hf0 : f ≠ 0) :
    IsMinimalPolyUnder τ ((aeval τ g : A) • α) (f /ₘ normalize (EuclideanDomain.gcd f g)) :=
  sorry

/-- Source specialization of Theorem 18.6.6 to `τ ∈ L_F(V)`, i.e.
`τ : Module.End F V`: if `α` has nonzero minimal polynomial `f` under `τ`, then
`g(τ)(α)` has minimal polynomial `f / gcd(f, g)` under `τ`. -/
theorem minimalPolyUnder_aeval_end (τ : Module.End F V) (α : V) (f g : Polynomial F) [DecidableEq F]
    (hf : IsMinimalPolyUnder τ α f) (hf0 : f ≠ 0) :
    IsMinimalPolyUnder τ ((aeval τ g : Module.End F V) α) (f /ₘ normalize (EuclideanDomain.gcd f g)) :=
  sorry

/-- Coprime case of Theorem 18.6.6: if `gcd(f, g) = 1` and `α` has nonzero minimal polynomial
`f` under `τ`, then `g ⊙ α` again has minimal polynomial `f` under `τ`. -/
theorem minimalPolyUnder_polynomialSmul_of_gcd_eq_one (τ : A) (α : V) (f g : Polynomial F)
    [DecidableEq F] (hf : IsMinimalPolyUnder τ α f) (hf0 : f ≠ 0)
    (hcop : EuclideanDomain.gcd f g = 1) :
    IsMinimalPolyUnder τ (polynomialSmul τ g α) f :=
  sorry

end AnnihilatingPolynomial

end
