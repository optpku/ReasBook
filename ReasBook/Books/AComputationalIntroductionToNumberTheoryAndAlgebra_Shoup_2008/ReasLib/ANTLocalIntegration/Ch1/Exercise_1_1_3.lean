/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Algebra.Order.Floor.Semifield
public import Mathlib.Data.Int.CardIntervalMod
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

public section

/-!
# Exercise 1.1.3: the number of multiples of `m` in `[1, x]`

Let `m` be a positive integer. The source asks to show that for every real `x ≥ 1` the number of
multiples of `m` in the integer interval `[1, x]` is `⌊x / m⌋`; and, in particular, that for every
integer `n ≥ 1` the number of multiples of `m` among `1, …, n` is `⌊n / m⌋`.

Because a positive multiple of `m` lying in `[1, x]` is exactly a positive member of
`Finset.Ioc 0 ⌊x⌋₊` divisible by `m`, the counting owner `Nat.multiplesInInterval m x` is the
concrete `Finset ℕ` obtained by filtering `Finset.Ioc 0 ⌊x⌋₊` by divisibility. The real-endpoint
value `⌊x / m⌋` is recovered by the companion theorem `Nat.multiples_card_real` rather than being
built into the definition, and the integer clause is the canonical count
`Nat.Ioc_filter_dvd_card_eq_div`. Only the cardinality equalities and the unfolding bridge are
deferred as proof obligations; the counting data itself is explicit.
-/

namespace Nat

/-- The number of multiples of the positive integer `m` in the interval `[1, x]`, for a real
`x ≥ 1`: the concrete `Finset ℕ` of positive integers at most `⌊x⌋₊` that `m` divides. -/
noncomputable def multiplesInInterval (m : ℕ) (x : ℝ) : Finset ℕ :=
  (Finset.Ioc 0 ⌊x⌋₊).filter (fun k ↦ m ∣ k)

/-- Characterization of membership in `Nat.multiplesInInterval`: `k` is counted exactly when
`k` is positive, at most `⌊x⌋₊`, and divisible by `m`. -/
theorem mem_multiplesInInterval {m : ℕ} {x : ℝ} {k : ℕ} :
    k ∈ multiplesInInterval m x ↔ 0 < k ∧ k ≤ ⌊x⌋₊ ∧ m ∣ k :=
  sorry

/-- Unfolding bridge for `Nat.multiplesInInterval`: the counting owner is the divisibility filter
of the canonical integer interval `Finset.Ioc 0 ⌊x⌋₊`. -/
theorem multiplesInInterval_eq_filter_Ioc (m : ℕ) (x : ℝ) :
    multiplesInInterval m x = (Finset.Ioc 0 ⌊x⌋₊).filter (fun k ↦ m ∣ k) :=
  sorry

/-- Exercise 1.1.3 (1): for a positive integer `m` and a real `x ≥ 1`, the number of multiples of
`m` in the interval `[1, x]` is `⌊x / m⌋`. -/
theorem multiples_card_real (m : ℕ) (hm : 1 ≤ m) (x : ℝ) (hx : 1 ≤ x) :
    (multiplesInInterval m x).card = ⌊x / m⌋ :=
  sorry

/-- Exercise 1.1.3 (2): for positive integers `m` and `n ≥ 1`, the number of multiples of `m`
among `1, …, n`, i.e. `#{k ∈ Finset.Ioc 0 n | m ∣ k}`, is `n / m`. -/
theorem multiples_card_nat (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    {k ∈ Finset.Ioc 0 n | m ∣ k}.card = n / m :=
  sorry

end Nat

-- Reuse anchors for the canonical API supporting Exercise 1.1.3.
#check Nat.Ioc_filter_dvd_card_eq_div
#check Nat.card_multiples
#check Int.Ioc_filter_dvd_card
#check Nat.floor_div_natCast
