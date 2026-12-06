/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/

module

public import Mathlib.Data.Int.ModEq
public import Mathlib.LinearAlgebra.SModEq.Basic
public import Mathlib.RingTheory.Ideal.Span
public import Mathlib.Algebra.BigOperators.ModEq
public import Mathlib.Algebra.Polynomial.Eval.Degree

/-!
# Congruence preservation under powers and polynomial evaluation

If `a` and `b` are congruent modulo `n`, then any integer polynomial value at `a` is congruent to
the same polynomial value at `b` modulo `n`, and likewise for finite sums of coefficients times
powers. Ideal congruences `a ≡ b [SMOD I]` are the general form of this invariance, and
`Int.ModEq n` corresponds to the principal ideal `Ideal.span {n}`.
-/

public section

namespace Int.ModEq

/-- If `a ≡ b [ZMOD n]` with `n > 0`, then for any integer coefficients `c : ℕ → ℤ` and any
`k : ℕ` the partial sums `∑ i ∈ Finset.range (k + 1), c i * a ^ i` and
`∑ i ∈ Finset.range (k + 1), c i * b ^ i` are congruent modulo `n`, i.e.
`c₀ + c₁ * a + ⋯ + cₖ * a ^ k ≡ c₀ + c₁ * b + ⋯ + cₖ * b ^ k [ZMOD n]`. -/
theorem sum_range_mul_pow {a b n : ℤ} (hn : 0 < n) (h : a ≡ b [ZMOD n]) (c : ℕ → ℤ) (k : ℕ) :
    (∑ i ∈ Finset.range (k + 1), c i * a ^ i) ≡
      (∑ i ∈ Finset.range (k + 1), c i * b ^ i) [ZMOD n] :=
  sorry

/-- The integer congruence `a ≡ b [ZMOD n]` holds exactly when `a` and `b` are congruent modulo
the principal ideal `Ideal.span {(n : ℤ)}`, i.e. `a ≡ b [SMOD Ideal.span {n}]`. This translates
`Int.ModEq` into the ideal-congruence API, in particular into `SModEq.eval`. -/
theorem smodEq_span_iff {a b n : ℤ} :
    a ≡ b [ZMOD n] ↔ a ≡ b [SMOD Ideal.span {(n : ℤ)}] :=
  sorry

/-- Congruence modulo `n` is preserved by evaluation of an integer polynomial: if
`a ≡ b [ZMOD n]`, then `p.eval a ≡ p.eval b [ZMOD n]`. A finite coefficient list
`c₀, …, cₖ` is recovered by evaluating `∑ i ∈ Finset.range (k + 1), Polynomial.C (c i) * X ^ i`,
and this form needs no positivity side condition on `n`. -/
theorem eval_eq_of_modEq {a b n : ℤ} (h : a ≡ b [ZMOD n]) (p : Polynomial ℤ) :
    p.eval a ≡ p.eval b [ZMOD n] :=
  sorry

end Int.ModEq
