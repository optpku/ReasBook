/-
Authors: Yankun Wang
-/

module

public import Mathlib.FieldTheory.Minpoly.Field
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.Algebra.Polynomial.Div

/-!
# Exercise 18.6.2 (Shoup, Exercise 18.12)

Let `τ ∈ L_F(V)` be an `F`-linear endomorphism of a finite-dimensional space with non-zero
minimal polynomial `φ = minpoly F τ`. Then `τ` is bijective if and only if `X ∤ φ`.

The statements below use mathlib's `minpoly F τ` for the source's `φ` and `IsUnit τ` for
bijectivity of the endomorphism (bridged to `Function.Bijective` by `Module.End.isUnit_iff`).
The normal form is the non-vanishing constant coefficient `(minpoly F τ).coeff 0 ≠ 0`, which
is `¬ X ∣ minpoly F τ` by `Polynomial.X_dvd_iff`.
-/

@[expose] public section

open Polynomial

namespace Module.End

universe u v

variable {F : Type u} {V : Type v} [Field F] [AddCommGroup V] [Module F V]

/-- **Exercise 18.6.2** (source Exercise 18.12). For a finite-dimensional `F`-vector space `V`,
the minimal polynomial of `τ ∈ L_F(V)` is non-zero, and `τ` is bijective (a unit of the
endomorphism ring `Module.End F V`) if and only if `X` does not divide `φ = minpoly F τ`. -/
theorem isUnit_iff_not_X_dvd_minpoly [FiniteDimensional F V] (τ : Module.End F V) :
    IsUnit τ ↔ ¬ (X : Polynomial F) ∣ minpoly F τ := sorry

/-- **Exercise 18.6.2** (source Exercise 18.12), coefficient normal form: `τ ∈ L_F(V)` is
bijective if and only if the constant coefficient of `φ = minpoly F τ` is non-zero, i.e.
`φ(0) ≠ 0`. -/
theorem isUnit_iff_minpoly_coeff_zero_ne_zero [FiniteDimensional F V] (τ : Module.End F V) :
    IsUnit τ ↔ (minpoly F τ).coeff 0 ≠ 0 := sorry

/-- **Exercise 18.6.2** (source Exercise 18.12), injectivity reading: for a finite-dimensional
space, `τ` is injective if and only if `φ(0) ≠ 0`, i.e. `X ∤ minpoly F τ`. -/
theorem injective_iff_minpoly_coeff_zero_ne_zero [FiniteDimensional F V]
    (τ : Module.End F V) : Function.Injective τ ↔ (minpoly F τ).coeff 0 ≠ 0 := sorry

end Module.End

@[expose] public section
namespace ANTLocal.Ch18

theorem bijective_iff_X_not_dvd_of_algebraic {F V : Type*} [Field F] [AddCommGroup V]
    [Module F V] (t : Module.End F V) (ht : minpoly F t ≠ 0) :
    Function.Bijective t ↔ ¬ (Polynomial.X : Polynomial F) ∣ minpoly F t :=
  sorry

end ANTLocal.Ch18
end
