/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.Nat.Totient
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Rat.Defs

/-!
# Exercise 1.3.15: coprime pairs and reduced fractions

For a positive integer `n`, let `C_n` be the number of pairs of integers `(a, b)` with
`a, b ∈ {1, …, n}` and `gcd (a, b) = 1`, and let `F_n` be the number of distinct rational numbers
`a / b` with `0 ≤ a < b ≤ n`.

This module owns the two concrete, computable counts as data:

* `Nat.coprimePairs n` is the `Finset` of pairs `(a, b)` realizing the pairs counted by `C_n`, and
  `Nat.coprimePairCount n` is `C_n` itself, the cardinality of that `Finset`;
* `Nat.fareyFractions n` is the `Finset` of rationals `a / b` with `0 ≤ a < b ≤ n` (taking the image
  in `ℚ` performs the identification of the "distinct" rational numbers), and
  `Nat.fareyCount n` is `F_n`, its cardinality.

The membership lemmas `Nat.mem_coprimePairs` and `Nat.mem_fareyFractions` recover the source prose,
and the two summatory-totient identities connect the counts to the canonical `Nat.totient` API
(`Nat.totient_eq_card_coprime`, `Nat.filter_coprime_Ico_eq_totient`). The two claims of the exercise
are stated in `Ch1/Exercise_1_3_15.lean`.
-/

public section

namespace Nat

/-- The set of pairs `(a, b)` with `a, b ∈ {1, …, n}` and `a.Coprime b`, namely
`((Finset.Icc 1 n).product (Finset.Icc 1 n)).filter (fun p ↦ p.1.Coprime p.2)`. This is the set of
pairs whose number the source calls `C_n`. -/
def coprimePairs (n : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.Icc 1 n).product (Finset.Icc 1 n)).filter (fun p ↦ p.1.Coprime p.2)

/-- A pair `p` lies in `Nat.coprimePairs n` exactly when `p.1` and `p.2` both lie in `{1, …, n}` and
are coprime; this is the set-level reading of "pairs of integers `(a, b)` with `a, b ∈ {1, …, n}`
and `gcd (a, b) = 1`". -/
theorem mem_coprimePairs {n : ℕ} {p : ℕ × ℕ} :
    p ∈ coprimePairs n ↔ p.1 ∈ Finset.Icc 1 n ∧ p.2 ∈ Finset.Icc 1 n ∧ p.1.Coprime p.2 := sorry

/-- The number `C_n` of pairs `(a, b)` with `a, b ∈ {1, …, n}` and `gcd (a, b) = 1`, realized as the
cardinality of the explicit `Finset` `Nat.coprimePairs n`. -/
def coprimePairCount (n : ℕ) : ℕ := (coprimePairs n).card

/-- The count `C_n` of coprime pairs in `{1, …, n}²` is the summatory totient
`2 * ∑_{k ≤ n} φ k - 1`: each `k ∈ {1, …, n}` contributes its `φ k` residues coprime to `k` as
first coordinates, the transpose pairs are counted by the symmetry of `Nat.Coprime`, and the pair
`(1, 1)` is the one double-counted term. -/
theorem coprimePairCount_eq_sum_totient (n : ℕ) :
    coprimePairCount n = 2 * (∑ k ∈ Finset.Icc 1 n, k.totient) - 1 := sorry

/-- The set of distinct rational numbers `a / b` with `0 ≤ a < b ≤ n`, realized as the image in `ℚ`
of the pairs `(a, b)` with `a ∈ Finset.range n`, `b ∈ Finset.Icc 1 n` and `a < b`; the image in `ℚ`
identifies equal rationals, so its cardinality is the source's `F_n`. -/
def fareyFractions (n : ℕ) : Finset ℚ :=
  (((Finset.range n).product (Finset.Icc 1 n)).filter (fun p ↦ p.1 < p.2)).image
    (fun p ↦ (p.1 : ℚ) / (p.2 : ℚ))

/-- A rational `q` lies in `Nat.fareyFractions n` exactly when `q = a / b` for natural numbers `a`,
`b` with `a < b ≤ n`; this is the set-level reading of "the distinct rational numbers `a / b` with
`0 ≤ a < b ≤ n`". -/
theorem mem_fareyFractions {n : ℕ} {q : ℚ} :
    q ∈ fareyFractions n ↔
      ∃ a b : ℕ, b ≤ n ∧ a < b ∧ q = (a : ℚ) / (b : ℚ) := sorry

/-- The number `F_n` of distinct rational numbers `a / b` with `0 ≤ a < b ≤ n`, realized as the
cardinality of the explicit `Finset` `Nat.fareyFractions n`. -/
def fareyCount (n : ℕ) : ℕ := (fareyFractions n).card

/-- The count `F_n` of distinct rationals `a / b` with `0 ≤ a < b ≤ n` is the summatory totient
`∑_{k ≤ n} φ k`: the reduced fractions with denominator `k ≤ n` in `[0, 1)` are exactly the `φ k`
totatives of `k` (with `φ 1 = 1` for the fraction `0 / 1`). -/
theorem fareyCount_eq_sum_totient (n : ℕ) :
    fareyCount n = ∑ k ∈ Finset.Icc 1 n, k.totient := sorry

end Nat

end
