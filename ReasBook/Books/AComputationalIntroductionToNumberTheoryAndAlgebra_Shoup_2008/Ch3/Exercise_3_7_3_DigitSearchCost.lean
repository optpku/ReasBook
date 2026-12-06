/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.Nat.Digits.Lemmas

/-!
# Cost data for naive exhaustive search of the quotient digit `qᵢ = ⌊r / (B ^ i * b)⌋`

Reusable foundation for `Ch3/Exercise_3_7_3.lean` (source §3.3.4 Division with remainder, prose
paragraph preceding Theorem 3.1). The running-block quotient digit is
`qᵢ = ⌊r / (B ^ i * b)⌋`; to pick it one may "in theory just try all possible choices for `qᵢ`".
Since `qᵢ` is a base-`B` digit in `{0, …, B - 1}`, that exhaustive scan tests `B` candidate digits
per divisor position, i.e. `B * ℓ` single operations across the `ℓ` positions of the divisor, which
is `O (B · ℓ)` and, `B` treated as a constant, `O (ℓ)`.

The reusable primitive owner is the deterministic `ℕ`-valued cost model
`Ch3.digitSearchStepCount B ℓ := B * ℓ` of that naive scan, plus its defining unfoldings. The digit
it selects is the existing chapter owner `Ch3.divRemQuotient` (from `Ch3/Proposition_3_7_1.lean`),
which is not redefined here. Everything in this module is concrete non-`Prop` data or a `Prop`
value-unfolding lemma; the digit vectors of the base-`B` representation are mathlib's
`Nat.digits`/`Nat.ofDigits`, and no source content is hidden behind a witness.
-/

public section

namespace Ch3

/-- The number of single unit-cost operations performed by the naive exhaustive search for the
quotient digit `qᵢ`: scanning all `B` candidate digits `0, …, B - 1` at each of the `ℓ` divisor
positions costs `B * ℓ`. This is the source's "just try all possible choices for `qᵢ`" work count,
and the quantity bounded by the source's `O (B · ℓ)` estimate. -/
def digitSearchStepCount (B ℓ : ℕ) : ℕ :=
  B * ℓ

/-- The number of candidate digits examined per divisor position in the naive search: since
`qᵢ ∈ {0, …, B - 1}`, each of the `ℓ` positions tries `B` choices. -/
def digitSearchCandidates (B : ℕ) : ℕ :=
  B

/-- Defining equation of the per-position candidate count: `digitSearchCandidates B` is the base
`B` itself, the number of base-`B` digits `0, …, B - 1`. -/
theorem digitSearchCandidates_eq (B : ℕ) : digitSearchCandidates B = B :=
  sorry

/-- Defining equation of the naive-search step count: `digitSearchStepCount B ℓ` is the candidate
count `digitSearchCandidates B` times the divisor length `ℓ`, i.e. `B * ℓ`. This is the projection
normal form downstream users rewrite with. -/
theorem digitSearchStepCount_eq (B ℓ : ℕ) :
    digitSearchStepCount B ℓ = digitSearchCandidates B * ℓ :=
  sorry

/-- Unfolded cost of the naive exhaustive search: `digitSearchStepCount B ℓ = B * ℓ`, i.e. the base
`B` candidate digits scanned at each of the `ℓ` divisor positions. -/
theorem digitSearchStepCount_eq_mul (B ℓ : ℕ) : digitSearchStepCount B ℓ = B * ℓ :=
  sorry

end Ch3

public section

-- Canonical anchors for the naive-search cost data, read through mathlib's base-`B` digit API.
#check Nat.digits
#check Nat.ofDigits
#check Ch3.digitSearchCandidates
#check Ch3.digitSearchStepCount
#check Ch3.digitSearchCandidates_eq
#check Ch3.digitSearchStepCount_eq
#check Ch3.digitSearchStepCount_eq_mul

end
