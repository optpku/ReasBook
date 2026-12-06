/-
Authors: Yankun Wang
-/

module

public import Mathlib.FieldTheory.Finite.Basic

/-!
# Exercise 19.4.7: automorphisms of a finite field extension are Frobenius powers

The source (numbered EXERCISE 19.12 in the text) states that for a finite extension
`E / F` of a finite field `F`, every `F`-algebra automorphism of `E` is a power of the
Frobenius automorphism of `E` over `F`.
-/

public section

/-- Exercise 19.4.7. Every `F`-algebra automorphism of a finite field extension `E` of a
finite field `F` is a power of the Frobenius automorphism
`FiniteField.frobeniusAlgEquivOfAlgebraic F E` of `E` over `F`. -/
theorem Exercise_19_4_7.exists_eq_frobenius_pow {F E : Type u} [Field F] [Fintype F] [Field E]
    [Finite E] [Algebra F E] (φ : E ≃ₐ[F] E) :
    ∃ n : ℕ, φ = FiniteField.frobeniusAlgEquivOfAlgebraic F E ^ n := sorry

/-- Every `F`-algebra automorphism of a finite field extension `E` of a finite field `F` is a
power of the Frobenius automorphism with exponent less than the degree `[E : F]`. -/
theorem Exercise_19_4_7.exists_eq_frobenius_pow_lt_finrank {F E : Type u} [Field F] [Fintype F]
    [Field E] [Finite E] [Algebra F E] (φ : E ≃ₐ[F] E) :
    ∃ n : ℕ, n < Module.finrank F E ∧
      φ = FiniteField.frobeniusAlgEquivOfAlgebraic F E ^ n := sorry
