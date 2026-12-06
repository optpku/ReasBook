/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch18.Theorem_18_6_4_Cyclic

/-!
Definition 18.6.5 (Shoup, §18.6): characterization of the minimal polynomial `φ_{τ,α}`.

The datum `φ_{τ,α}` is the project owner `minimalPolyUnder τ α`, the monic generator (or
zero) of the annihilating ideal `annIdealUnder τ α = ker ρ_{τ,α}`, which consists of the
`g : F[X]` with `g(τ)(α) = 0` and lives in `Ch18/Theorem_18_6_4_Cyclic.lean`.
This file records the source's two clauses:

* if a non-zero `g : F[X]` satisfies `g(τ)(α) = 0`, then `φ_{τ,α}` is monic and of least
  degree among the non-zero annihilating polynomials;
* otherwise `φ_{τ,α} = 0`.

As in the owner file, the abstract layer `[Field F] [Ring A] [Algebra F A] [Module A V]
[IsScalarTower F A V]` with `τ : A` recovers the source's `τ ∈ L_F(V)` by
`A := Module.End F V`, and `(aeval τ g) • α` is the source's `g(τ)(α)`.
-/

public section

open Polynomial

namespace AnnihilatingPolynomial

universe u v w

variable {F : Type u} {A : Type v} {V : Type w}
  [Field F] [Ring A] [Algebra F A] [AddCommGroup V] [Module F V] [Module A V]
  [IsScalarTower F A V]

/-- Definition 18.6.5 (1): if there is a non-zero polynomial `g : F[X]` with
`g(τ)(α) = (aeval τ g) • α = 0`, then `φ_{τ,α} = minimalPolyUnder τ α` is of least degree
among all non-zero annihilating polynomials `p`. -/
theorem minimalPolyUnder_least_degree (τ : A) (α : V)
    (h : ∃ g : Polynomial F, g ≠ 0 ∧ (aeval τ g : A) • α = 0) :
    ∀ p : Polynomial F, p ≠ 0 → (aeval τ p : A) • α = 0 →
      ((@minimalPolyUnder F A V _ _ _ _ _ τ α : Polynomial F)).degree ≤ p.degree :=
  sorry

/-- Definition 18.6.5 (2): if no non-zero polynomial `g : F[X]` satisfies
`g(τ)(α) = (aeval τ g) • α = 0`, then `φ_{τ,α} = minimalPolyUnder τ α` is `0`.
Conversely, `φ_{τ,α} = 0` forces every non-zero `g` to act non-trivially on `α`. -/
theorem minimalPolyUnder_eq_zero_iff_no_annihilator (τ : A) (α : V) :
    (@minimalPolyUnder F A V _ _ _ _ _ τ α : Polynomial F) = 0 ↔
      ∀ g : Polynomial F, g ≠ 0 → (aeval τ g : A) • α ≠ 0 :=
  sorry

/-- Ideal-level companion: `φ_{τ,α}` is non-zero exactly when the annihilating ideal
`ker ρ_{τ,α}` contains a non-zero polynomial. -/
theorem minimalPolyUnder_ne_zero_iff_annIdealUnder_ne_bot (τ : A) (α : V) :
    (@minimalPolyUnder F A V _ _ _ _ _ τ α : Polynomial F) ≠ 0 ↔
      (annIdealUnder τ α : Ideal (Polynomial F)) ≠ ⊥ :=
  sorry

end AnnihilatingPolynomial

end
