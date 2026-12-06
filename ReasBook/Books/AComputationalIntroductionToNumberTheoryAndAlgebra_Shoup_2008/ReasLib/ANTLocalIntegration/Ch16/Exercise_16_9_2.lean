/-
Authors: Yankun Wang
-/

module

public import Mathlib.FieldTheory.Minpoly.Field
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Monic

/-!
# Exercise 16.9.2

"A computational introduction to number theory and algebra", §16.5 (*Minimal polynomials*),
printed as `EXERCISE 16.8` in the source:

See Shoup, *A Computational Introduction to Number Theory and Algebra* (2008), PDF p. 458.



The source's minimal polynomials `φ` and `φ'` are mathlib's `minpoly F α` and `minpoly F (ρ α)`,
and the homomorphism `ρ` is an element of `E →ₐ[F] E'`. The two conclusions are recorded
atomically as `minpoly.pow_dvd` and `minpoly.eq_of_injective`, with the labeled source-facing
bundle `Exercise_16_9_2` collecting both clauses.
-/

@[expose] public section

namespace minpoly

open Polynomial

variable {F : Type u} {E : Type v} {E' : Type w}
  [CommRing F] [Ring E] [Algebra F E] [Ring E'] [Algebra F E']

/-- The minimal polynomial over `F` of `ρ α` divides the minimal polynomial over `F` of `α`,
for any `F`-algebra homomorphism `ρ : E →ₐ[F] E'`: the source's `φ' ∣ φ`. -/
theorem pow_dvd {K : Type u} {A : Type v} {B : Type w} [Field K]
    [Ring A] [Algebra K A] [Ring B] [Algebra K B] (ρ : A →ₐ[K] B) (α : A) :
    minpoly K (ρ α) ∣ minpoly K α :=
  minpoly.dvd K (ρ α) (minpoly.aeval_algHom K ρ α)

/-- If the `F`-algebra homomorphism `ρ : E →ₐ[F] E'` is injective, then the minimal polynomial
of `ρ α` over `F` equals the minimal polynomial of `α` over `F`: the source's `φ' = φ`. -/
theorem eq_of_injective (ρ : E →ₐ[F] E') (α : E) (hρ : Function.Injective ρ) :
    minpoly F (ρ α) = minpoly F α :=
  minpoly.algHom_eq ρ hρ α

end minpoly

namespace Ch16

open Polynomial

variable {F : Type u} {E : Type v} {E' : Type w}
  [Field F] [Ring E] [Algebra F E] [Ring E'] [Algebra F E']

/-- **Exercise 16.9.2**: for an `F`-algebra homomorphism `ρ : E →ₐ[F] E'` and `α ∈ E`, the
minimal polynomial `φ'` of `ρ α` over `F` divides the minimal polynomial `φ` of `α` over `F`,
and `φ' = φ` when `ρ` is injective. -/
theorem Exercise_16_9_2 (ρ : E →ₐ[F] E') (α : E) :
    minpoly F (ρ α) ∣ minpoly F α ∧
      (Function.Injective ρ → minpoly F (ρ α) = minpoly F α) :=
  ⟨minpoly.pow_dvd ρ α, minpoly.eq_of_injective ρ α⟩

end Ch16

end
