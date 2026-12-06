/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.Nat.Digits.Lemmas

/-!
# Proposition 3.7.1: the division-with-remainder loop invariant `0 ≤ r < B ^ (i + 1) * b`

Source §3.3.4 "Division with remainder". With base `B`, divisor `b` (`b ≠ 0`), running remainder
`r`, and estimated quotient digit `qᵢ := ⌊r / (B ^ i * b)⌋` for `i = m - 1` down to `0`, the source
states: "One easily verifies by induction that at the beginning of each loop iteration, we have
`0 ≤ r < B ^ (i + 1) * b`, and hence each `qᵢ` will be between `0` and `B - 1`, as required."

The invariant is the reusable source-specific predicate `Ch3.DivRemLoopInvariant B b i r`, and the
digit `qᵢ` is the value function `Ch3.divRemQuotient B b i r := r / (B ^ i * b)`. The two source
conclusions `0 ≤ qᵢ` and `qᵢ ≤ B - 1` are delivered by the companion lemmas
`Ch3.divRemQuotient_nonneg` and `Ch3.divRemQuotient_lt_base`; the digit bound `qᵢ < B` is driven by
the canonical fact `Nat.div_lt_iff_lt_mul` together with `B ^ (i + 1) * b = B * (B ^ i * b)`.
-/

public section

namespace Ch3

/-- Owner predicate for the §3.3.4 loop invariant: at the beginning of the iteration accounting for
digit `i`, the running remainder `r` satisfies `0 ≤ r < B ^ (i + 1) * b`. -/
def DivRemLoopInvariant (B b i r : ℕ) : Prop :=
  0 ≤ r ∧ r < B ^ (i + 1) * b

/-- Specification of `Ch3.DivRemLoopInvariant`: the invariant holds exactly when its two clauses
`0 ≤ r` and `r < B ^ (i + 1) * b` hold. -/
theorem divRemLoopInvariant_iff (B b i r : ℕ) :
    DivRemLoopInvariant B b i r ↔ 0 ≤ r ∧ r < B ^ (i + 1) * b :=
  sorry

/-- Defining unfolding of `Ch3.DivRemLoopInvariant`. -/
theorem divRemLoopInvariant_def (B b i r : ℕ) :
    DivRemLoopInvariant B b i r = (0 ≤ r ∧ r < B ^ (i + 1) * b) :=
  sorry

/-- The source's estimated quotient digit `qᵢ := ⌊r / (B ^ i * b)⌋` at iteration `i`. -/
def divRemQuotient (B b i r : ℕ) : ℕ :=
  r / (B ^ i * b)

/-- Defining unfolding of `Ch3.divRemQuotient`: the digit is `r / (B ^ i * b)`. -/
theorem divRemQuotient_def (B b i r : ℕ) :
    divRemQuotient B b i r = r / (B ^ i * b) :=
  sorry

/-- The digit `qᵢ` is nonnegative (the source's conclusion `0 ≤ qᵢ`). -/
theorem divRemQuotient_nonneg (B b i r : ℕ) : 0 ≤ divRemQuotient B b i r :=
  sorry

/-- Under the loop invariant `Ch3.DivRemLoopInvariant` with a nonzero divisor `b` and base `B ≥ 1`,
the digit `qᵢ = ⌊r / (B ^ i * b)⌋` is at most `B - 1` (the source's conclusion `qᵢ ≤ B - 1`), i.e.
`qᵢ < B` is a valid base-`B` digit. -/
theorem divRemQuotient_lt_base {B b i r : ℕ} (hb : b ≠ 0) (hB : 1 ≤ B)
    (h : DivRemLoopInvariant B b i r) : divRemQuotient B b i r < B :=
  sorry

/-- Proposition 3.7.1: with divisor `b ≠ 0` and base `B ≥ 1`, if the running remainder `r` satisfies
the §3.3.4 loop invariant `0 ≤ r < B ^ (i + 1) * b`, then the estimated quotient digit
`qᵢ := ⌊r / (B ^ i * b)⌋` lies between `0` and `B - 1`, `0 ≤ qᵢ ∧ qᵢ < B`, so `qᵢ` is a valid
base-`B` digit "as required". -/
theorem divRemQuotient_digitBound {B b i r : ℕ} (hb : b ≠ 0) (hB : 1 ≤ B)
    (h : DivRemLoopInvariant B b i r) :
    0 ≤ divRemQuotient B b i r ∧ divRemQuotient B b i r < B :=
  sorry

-- Canonical Lean anchors: the new owners and the arithmetic facts driving the source conclusions.
#check Ch3.DivRemLoopInvariant
#check Ch3.divRemLoopInvariant_iff
#check Ch3.divRemQuotient
#check Ch3.divRemQuotient_nonneg
#check Ch3.divRemQuotient_lt_base
#check Ch3.divRemQuotient_digitBound
#check Nat.div_lt_iff_lt_mul
#check Nat.div_add_mod
#check Nat.pow_succ

end Ch3

end
