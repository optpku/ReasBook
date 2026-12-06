/-
Authors: Yankun Wang
-/

module

public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.Data.Real.Basic

/-!
# The rough count `σ`: integers in `[2, m]` with no small prime divisor

Source (Shoup, §10.3, around Proposition 10.3.6): the probability `σ(m, s)` that a randomly chosen
integer between `2` and `m` is not divisible by any prime up to `s`, i.e. the proportion of the
integers `2, …, m` coprime to the product of the primes `p ≤ s`.

This module owns the concrete counting datum behind `σ`, as an explicit cardinality of a filtered
interval: `roughCount m y` is the number of integers `n` with `2 ≤ n ≤ m` that are divisible by no
prime `p ≤ y`. It is the raw probabilistic numerator, kept separate from the real-valued ratio
`roughCount m y / (m - 1)` that the trial-division cost uses, so that later §10.3 items can
reuse the count directly. The companion lemmas record the two elementary facts needed downstream: it
bounded by the whole interval size, and it is antitone in the roughness bound `y`.
-/

@[expose] public section

namespace Ch10

/-- The rough count `σ`: the number of integers `n` with `2 ≤ n ≤ m` that are not divisible by any
prime `p ≤ y`. It is the explicit cardinality `((Icc 2 m).filter fun n ↦ ∀ p ∈ primesLE y,
p.Prime → ¬ p ∣ n).card`, the numerator of the probability `σ(m, y)` that a random integer in
`[2, m]` survives trial division by the primes up to `y`. -/
noncomputable def roughCount (m y : ℕ) : ℕ :=
  ((Finset.Icc 2 m).filter fun n ↦ ∀ p ∈ Nat.primesLE y, p.Prime → ¬ p ∣ n).card

/-- The rough count is at most the size of the sampling range: `roughCount m y ≤ m - 1` for `m ≥ 2`,
so the associated probability `roughCount m y / (m - 1)` lies in `[0, 1]`. -/
theorem roughCount_le_card (m y : ℕ) :
    roughCount m y ≤ (Finset.Icc 2 m).card :=
  sorry

/-- Monotonicity in the roughness bound: raising the bound `y` can only remove integers, so
`roughCount m y' ≤ roughCount m y` for `y ≤ y'`. -/
theorem roughCount_mono {m y y' : ℕ} (h : y ≤ y') :
    roughCount m y' ≤ roughCount m y :=
  sorry

end Ch10
