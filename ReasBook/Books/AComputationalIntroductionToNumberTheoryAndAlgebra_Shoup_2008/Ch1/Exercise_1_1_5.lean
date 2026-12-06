/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.NumberTheory.FloorDivision

/-!
# Exercise 1.1.5: iterated floor with an outer integer division

For `x ∈ ℝ` and `n ∈ ℤ` with `n > 0`, `⌊⌊x⌋ / n⌋ = ⌊x / n⌋`. In particular, for positive
integers `a`, `b`, `c`, `⌊⌊a / b⌋ / c⌋ = ⌊a / (b * c)⌋`.

Both identities are recorded in the shared owner `ReasLib.NumberTheory.FloorDivision`.
-/

public section

/- Exercise 1.1.5 (1): for `x ∈ ℝ` and `n ∈ ℤ` with `n > 0`, the integer quotient of `⌊x⌋` by
`n` equals `⌊x / n⌋`, i.e. `⌊⌊x⌋ / n⌋ = ⌊x / n⌋` with both sides interpreted as the same integer. -/
#check (Int.floor_floorDiv : ∀ (x : ℝ) (n : ℤ), 0 < n → Int.floor x / n = ⌊x / (n : ℝ)⌋)

/- Exercise 1.1.5 (2): for positive integers `a`, `b`, `c`,
`⌊⌊a / b⌋ / c⌋ = ⌊a / (b * c)⌋`. -/
#check (Int.floor_div_div_eq_floor_div_mul : ∀ (a b c : ℕ), 0 < b → 0 < c →
  ⌊(((a / b : ℕ) : ℝ) / (c : ℝ))⌋ = ⌊(a : ℝ) / ((b * c : ℕ) : ℝ)⌋)

end
