/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch18.Notation_18_1_1

/-!
# Exercise 18.1.1 (Shoup, §18.1): the constant polynomial `1` generates only zero

Shoup asks to show that the only sequence for which `1` is a generating polynomial is the
"all zero" sequence. Condition (18.1) of Definition 18.1.2 reads `(Xⁱ · 1) ⋆ Ψ = 0` for all
`i ≥ 0`, and it genuinely depends on `Ψ`.

In the notation of Notation 18.1.1, `g ⋆ Ψ = ∑ⱼ (g.coeff j) • Ψ j`; with `g = 1` the multiplier
`(Xⁱ · 1)` is the monomial `Xⁱ`, whose only nonzero coefficient is `1` in degree `i`, so
`((X : F[X]) ^ i * (1 : F[X])) ⋆ Ψ = Ψ i`.

The companion `star_one_iff_eq_zero` records the criterion form
`(∀ i, (Xⁱ · 1) ⋆ Ψ = 0) ↔ ∀ i, Ψ i = 0`.

Note: the project owners `IsGeneratingPolynomialOfSequence` and `IsGeneratingPolynomial` are
both defined as membership in the annihilating ideal `Polynomial.annIdeal F σ`, which does not
mention `Ψ`; for the concrete `sequenceShift` that ideal does not contain `1`. They therefore
cannot express the source condition and are not used as hypotheses here.
-/

public section

open Polynomial
open scoped GeneratingPolynomial

namespace GeneratingPolynomial

universe u v

variable {F : Type u} {V : Type v} [Field F] [AddCommGroup V] [Module F V]

/-- The monomial `X ^ i` paired with the sequence `Ψ` is its `i`-th entry: `X ^ i ⋆ Ψ = Ψ i`,
since the only nonzero coefficient of the monomial `X ^ i` is `1` in degree `i`. -/
theorem star_X_pow_eq_apply (Ψ : ℕ → V) (i : ℕ) :
    ((X : F[X]) ^ i ⋆ Ψ) = Ψ i :=
  sorry

/-- **Exercise 18.1.1** (Shoup, §18.1). If `1` is a generating polynomial for a sequence
`Ψ : ℕ → V`, that is, if condition (18.1) holds with `g = 1`, namely
`(Xⁱ · 1) ⋆ Ψ = 0` for every `i : ℕ`, then `Ψ` is the "all zero" sequence: `Ψ i = 0` for every
`i : ℕ`. -/
theorem eq_zero_of_star_one (Ψ : ℕ → V)
    (h : ∀ i : ℕ, (((X : F[X]) ^ i * (1 : F[X])) ⋆ Ψ) = 0) :
    ∀ i : ℕ, Ψ i = 0 :=
  sorry

/-- Criterion form of Exercise 18.1.1: condition (18.1) with `g = 1`, that is
`(Xⁱ · 1) ⋆ Ψ = 0` for every `i : ℕ`, holds exactly when `Ψ` is the "all zero" sequence. -/
theorem star_one_iff_eq_zero (Ψ : ℕ → V) :
    (∀ i : ℕ, (((X : F[X]) ^ i * (1 : F[X])) ⋆ Ψ) = 0) ↔ ∀ i : ℕ, Ψ i = 0 :=
  sorry

end GeneratingPolynomial

end
