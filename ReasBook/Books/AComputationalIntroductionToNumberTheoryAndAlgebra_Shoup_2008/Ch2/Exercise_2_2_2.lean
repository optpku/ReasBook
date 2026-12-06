/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.NumberTheory.Congruence.Polynomial

/-!
# Exercise 2.2.2: integer-polynomial evaluation preserves congruence

Let `a b n : ℤ` with `n > 0` and `a ≡ b [ZMOD n]`, and let `c₀, c₁, …, cₖ : ℤ`. The source shows
that `c₀ + c₁ * a + ⋯ + cₖ * a ^ k ≡ c₀ + c₁ * b + ⋯ + cₖ * b ^ k [ZMOD n]`.

The faithful statement of this power-sum congruence is the shared owner
`Int.ModEq.sum_range_mul_pow`; the polynomial form `Int.ModEq.eval_eq_of_modEq` and the
ideal-congruence dictionary `Int.ModEq.smodEq_span_iff` live beside it in
`ReasLib.NumberTheory.Congruence.Polynomial`.
-/

/-
Exercise 2.2.2: for integers `a b n` with `n > 0` and `a ≡ b [ZMOD n]`, and coefficients
`c : ℕ → ℤ` with `k : ℕ`, the partial sums `∑ i ∈ Finset.range (k + 1), c i * a ^ i` and
`∑ i ∈ Finset.range (k + 1), c i * b ^ i` are congruent modulo `n`.
-/
#check (Int.ModEq.sum_range_mul_pow :
  ∀ {a b n : ℤ}, 0 < n → a ≡ b [ZMOD n] → ∀ (c : ℕ → ℤ) (k : ℕ),
    (∑ i ∈ Finset.range (k + 1), c i * a ^ i) ≡
      (∑ i ∈ Finset.range (k + 1), c i * b ^ i) [ZMOD n])
