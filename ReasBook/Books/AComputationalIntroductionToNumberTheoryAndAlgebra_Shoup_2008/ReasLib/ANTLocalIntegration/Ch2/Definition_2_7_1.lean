/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.OrderOfElement

/-!
# Definition 2.7.1: the multiplicative order of a unit

Source (Shoup, §2.7 "Euler's theorem and Fermat's little theorem"):

See Shoup, *A Computational Introduction to Number Theory and Algebra* (2008), PDF p. 51.




Translation dictionary: the residue ring `Z_n` is `ZMod n` and its unit group `Z*_n` is the finite
commutative group `(ZMod n)ˣ`, so `α ∈ Z*_n` is a unit `α : (ZMod n)ˣ`. The canonical owner of the
order value is mathlib's `orderOf`; the source's *definitional* content — "the smallest positive
exponent at which the power sequence `1, α, α ^ 2, …` repeats" — is captured by the predicate
`IsMultOrder` below, which is then identified with `orderOf`.
-/

public section

/-- Definition 2.7.1: `IsMultOrder x k` says that `k` is the smallest positive integer at
which the power sequence `1, x, x ^ 2, …` starts to repeat: `k` is positive, `x ^ k = x ^ i` for
some `i < k`, and no smaller positive exponent returns to the starting value `x ^ 0 = 1` (with
`x ^ k = x ^ i` for some `i < k`, cancellation then makes `x ^ k = 1` equivalent to the first
return, so the source's "smallest such positive integer" is exactly this `k`). This is the
source's definitional reading of "the multiplicative order of `α`". -/
def IsMultOrder {G : Type u} [Group G] (x : G) (k : ℕ) : Prop :=
  0 < k ∧ (∃ i, i < k ∧ x ^ k = x ^ i) ∧
    ∀ m, 0 < m → m < k → x ^ m ≠ x ^ 0

/-- Definition 2.7.1 (1): `IsMultOrder x k` unfolds to positivity of `k`, a repetition
`x ^ k = x ^ i` with `i < k`, and the minimality of `k` among positive exponents at which the
power sequence returns to its starting value `x ^ 0`. -/
theorem isMultOrder_iff {G : Type u} [Group G] {x : G} {k : ℕ} :
    IsMultOrder x k ↔
      0 < k ∧ (∃ i, i < k ∧ x ^ k = x ^ i) ∧
        ∀ m, 0 < m → m < k → x ^ m ≠ x ^ 0 :=
  sorry

/-- Definition 2.7.1 (2): in a group, the smallest positive exponent at which the power sequence
returns to its starting value is unique and equals the multiplicative order `orderOf α`, so
`IsMultOrder α k` holds exactly when `k = orderOf α`. -/
theorem isMultOrder_iff_eq_orderOf {G : Type u} [Group G] {α : G} {k : ℕ} (hα : IsOfFinOrder α) :
    IsMultOrder α k ↔ k = orderOf α :=
  sorry

/-- Definition 2.7.1 (3): every unit `α` modulo `n` has a multiplicative order in the source's
sense, namely `orderOf α`. This is the source's existence statement that the sequence of powers in
the finite set `Z*_n` must repeat, with `k = orderOf α` the smallest such positive exponent. -/
theorem isMultOrder_orderOf (n : ℕ) [NeZero n] (α : (ZMod n)ˣ) : IsMultOrder α (orderOf α) := sorry

-- Canonical reuse (not restated): mathlib already owns `orderOf` and the characterizations of the
-- multiplicative order used throughout §2.7; recorded as anchors.
#check @orderOf
#check @orderOf_eq_iff
#check @pow_orderOf_eq_one
#check @orderOf_dvd_iff_pow_eq_one
#check @orderOf_pos
#check @orderOf_eq_card_powers
#check @Submonoid.powers
