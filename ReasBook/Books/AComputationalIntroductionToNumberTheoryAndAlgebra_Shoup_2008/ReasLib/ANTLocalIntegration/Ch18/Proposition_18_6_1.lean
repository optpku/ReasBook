/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Module.LinearMap.End
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Algebra.Subalgebra.Lattice

/-!
# Proposition 18.6.1 (Shoup, §18.6): multiplication of evaluated endomorphisms

Source (Shoup, *A Computational Introduction to Number Theory and Algebra*, §18.6). Let `F` be
a field, `V` an `F`-vector space, `τ ∈ L_F(V) = Module.End F V`, and `g h ∈ F[X]`. With
`g(τ)` denoting `Polynomial.aeval τ g`, the source records the chain
`g(τ) ∘ h(τ) = (gh)(τ) = h(τ) ∘ g(τ)`.

The middle term is the multiplicative law of the algebra homomorphism `Polynomial.aeval τ`;
the outer equality expresses that all polynomial values of the same `τ` lie in the commutative
algebra `Algebra.adjoin F ({τ} : Set A)`.
-/

public section

open Polynomial

namespace Polynomial

universe u v

/-- Proposition 18.6.1 (1). In any algebra `A` over a commutative semiring `R`, and for any
`τ : A` and `g h : R[X]`, the evaluated products agree:
`g(τ) * h(τ) = (gh)(τ)`, i.e. `aeval τ g * aeval τ h = aeval τ (g * h)`. -/
theorem aeval_mul_comp {R A : Type} [CommSemiring R] [Semiring A] [Algebra R A]
    (τ : A) (g h : R[X]) :
    aeval τ g * aeval τ h = aeval τ (g * h) :=
  sorry

/-- Proposition 18.6.1 (2). In any algebra `A` over a commutative semiring `R`, two polynomial
values of the same `τ : A` commute: for `g h : R[X]`,
`aeval τ g * aeval τ h = aeval τ h * aeval τ g`. -/
theorem aeval_commute {R A : Type} [CommSemiring R] [Semiring A] [Algebra R A]
    (τ : A) (g h : R[X]) :
    aeval τ g * aeval τ h = aeval τ h * aeval τ g :=
  sorry

variable {F : Type u} {V : Type v} [Field F] [AddCommGroup V] [Module F V]

/-- Proposition 18.6.1 (1), source form for `L_F(V)`: for `τ ∈ L_F(V)` and `g h ∈ F[X]`,
composition of the evaluated endomorphisms satisfies
`g(τ) ∘ h(τ) = (gh)(τ)`, i.e. `(aeval τ g) * (aeval τ h) = aeval τ (g * h)` in
`Module.End F V`, where multiplication is composition (`Module.End.mul_eq_comp`). -/
theorem aeval_end_comp (τ : Module.End F V) (g h : F[X]) :
    aeval τ g * aeval τ h = aeval τ (g * h) :=
  sorry

/-- Proposition 18.6.1 (2), source form for `L_F(V)`: for `τ ∈ L_F(V)` and `g h ∈ F[X]`,
the evaluated endomorphisms commute under composition:
`g(τ) ∘ h(τ) = h(τ) ∘ g(τ)`, i.e.
`aeval τ g * aeval τ h = aeval τ h * aeval τ g` in `Module.End F V`. -/
theorem aeval_end_comp_comm (τ : Module.End F V) (g h : F[X]) :
    aeval τ g * aeval τ h = aeval τ h * aeval τ g :=
  sorry

end Polynomial

end
