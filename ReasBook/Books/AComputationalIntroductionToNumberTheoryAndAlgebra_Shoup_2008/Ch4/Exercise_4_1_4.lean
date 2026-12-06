/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.Euclid

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch4.Theorem_4_1_1
public import Mathlib.Data.Nat.GCD.Basic

set_option autoImplicit false

/-!
# Exercise 4.1.4: scaling the Euclidean algorithm by `d = gcd(a, b)`

Source (Shoup, Exercise 4.3). Let `a, b ∈ ℤ` with `a ≥ b ≥ 0`, let `d := gcd(a, b)` and assume
`d > 0`. If Euclid's algorithm on input `(a, b)` performs `λ` division steps with remainder
sequence `{r i}_{i = 0}^{λ + 1}` and quotient sequence `{q i}_{i = 1}^{λ}`, then running it on
input `(a / d, b / d)` performs `λ` steps, has remainder sequence `{r i / d}_{i = 0}^{λ + 1}`,
and has the same quotient sequence `{q i}_{i = 1}^{λ}`.

The concrete columns are `EuclidSequence.remainder`, `EuclidSequence.quotient` and
`EuclidSequence.stepCount`, all total in the index; `S.q n` is the source's `q (n + 1)`. The
core scaling facts are stated for a common factor `d`
(`remainder (d * s) (d * t) i = d * remainder s t i` and
`quotient (d * s) (d * t) i = quotient s t i`), and the divided forms require the divisibility
hypotheses `d ∣ a`, `d ∣ b`. The source's hypothesis `d = gcd(a, b)` is kept in the three labeled
clauses, where it supplies both the positivity of `d` and its divisibility of the inputs.
-/

@[expose] public section

namespace EuclidSequence

/-- Core scaling fact for the remainder column: for a common factor `d > 0`,
`remainder (d * s) (d * t) i = d * remainder s t i` for every index `i`. -/
theorem remainder_mul (d s t i : ℕ) (hd : 0 < d) :
    remainder (d * s) (d * t) i = d * remainder s t i :=
  sorry

/-- Scaling by a positive common factor leaves the quotient column unchanged:
`quotient (d * s) (d * t) i = quotient s t i` for every index `i`. -/
theorem quotient_mul (d s t i : ℕ) (hd : 0 < d) :
    quotient (d * s) (d * t) i = quotient s t i :=
  sorry

/-- Divided form of the remainder column: if `d > 0` divides both `a` and `b`, then
`remainder (a / d) (b / d) i = remainder a b i / d` for every `i`. -/
theorem remainder_div {a b d : ℕ} (hd : 0 < d) (hda : d ∣ a) (hdb : d ∣ b) (i : ℕ) :
    remainder (a / d) (b / d) i = remainder a b i / d :=
  sorry

/-- Divided form of the quotient column: if `d > 0` divides both `a` and `b`, then
`quotient (a / d) (b / d) i = quotient a b i` for every `i`. -/
theorem quotient_div {a b d : ℕ} (hd : 0 < d) (hda : d ∣ a) (hdb : d ∣ b) (i : ℕ) :
    quotient (a / d) (b / d) i = quotient a b i :=
  sorry

/-- The gcd of the divided inputs: for `d > 0` dividing both `a` and `b`,
`gcd (a / d) (b / d) = gcd a b / d`. -/
theorem gcd_div {a b d : ℕ} (hd : 0 < d) (hda : d ∣ a) (hdb : d ∣ b) :
    Nat.gcd (a / d) (b / d) = Nat.gcd a b / d :=
  sorry

/-- For `0 < b ≤ a` the gcd is positive and divides both inputs; in particular the source's
`d = gcd(a, b)` is positive and divides `a` and `b`. -/
theorem gcd_pos_dvd {a b : ℕ} (hb : 0 < b) (hab : b ≤ a) :
    0 < Nat.gcd a b ∧ Nat.gcd a b ∣ a ∧ Nat.gcd a b ∣ b :=
  sorry

/-- The divided inputs of the exercise are eligible Euclidean inputs: for `0 < b ≤ a` and
`d = gcd(a, b)`, one has `0 < b / d` and `b / d ≤ a / d`. -/
theorem divInputs_lt {a b d : ℕ} (hdg : d = Nat.gcd a b) (hb : 0 < b) (hab : b ≤ a) :
    0 < b / d ∧ b / d ≤ a / d :=
  sorry

/-- Step-count invariance in terms of the explicit vanishing-step witnesses: for `0 < b ≤ a` and
`d > 0` dividing both `a` and `b`, the number of divisions of `(a / d, b / d)` equals that of
`(a, b)`, for any two witnesses of termination. -/
theorem stepCount_div {a b d : ℕ} [Decidable (b = 0)] (hb : 0 < b) (hab : b ≤ a)
    (hd : 0 < d) (hda : d ∣ a) (hdb : d ∣ b)
    (hz : ∃ n, remainder a b (n + 2) = 0)
    (hz' : ∃ n, remainder (a / d) (b / d) (n + 2) = 0) :
    stepCount (a / d) (b / d) hz' = stepCount a b hz :=
  sorry

/-- The source's `λ` on the divided inputs agrees with `λ` on `(a, b)`: for `0 < b ≤ a` and
`d = gcd(a, b)`, the step counts of `seqOfPos` on `(a / d, b / d)` and on `(a, b)` coincide. -/
theorem seqOfPos_stepCount_eq {a b d : ℕ} (hdg : d = Nat.gcd a b) (hb : 0 < b) (hab : b ≤ a) :
    (seqOfPos (divInputs_lt hdg hb hab).1 (divInputs_lt hdg hb hab).2).stepCount
      = (seqOfPos hb hab).stepCount :=
  sorry

/-- Exercise 4.1.4 (1): let `a ≥ b > 0` and `d := gcd(a, b)` (so `d > 0`). If Euclid's algorithm
on `(a, b)` performs `λ = S.stepCount` division steps, then on input `(a / d, b / d)` it performs
the same number `λ` of division steps. The divided inputs are evidenced by their positivity and
ordering; no extra positivity or divisibility hypothesis on `d` is assumed. -/
theorem Exercise_4_1_4_1 {a b d : ℕ} (hdg : d = Nat.gcd a b) (hb : 0 < b) (hab : b ≤ a) :
    (seqOfPos (divInputs_lt hdg hb hab).1 (divInputs_lt hdg hb hab).2).stepCount
      = (seqOfPos hb hab).stepCount :=
  sorry

/-- Exercise 4.1.4 (2): for `a ≥ b > 0` and `d := gcd(a, b)`, the remainder sequence of Euclid's
algorithm on `(a / d, b / d)` is `{r i / d}`, where `{r i}` is the remainder sequence on `(a, b)`.
The columns are total, so the source's range `i = 0, …, λ + 1` is recorded in this docstring
rather than imposed as a hypothesis. -/
theorem Exercise_4_1_4_2 {a b d : ℕ} (hdg : d = Nat.gcd a b) (hb : 0 < b) (hab : b ≤ a)
    (i : ℕ) :
    (seqOfPos (divInputs_lt hdg hb hab).1 (divInputs_lt hdg hb hab).2).r i
      = (seqOfPos hb hab).r i / d :=
  sorry

/-- Exercise 4.1.4 (3): for `a ≥ b > 0` and `d := gcd(a, b)`, the quotient sequence of Euclid's
algorithm on `(a / d, b / d)` is the same as the quotient sequence `{q i}_{i = 1}^{λ}` on
`(a, b)`. The columns are total and `S.q n` is the source's `q (n + 1)`, so the source's range
`i = 1, …, λ` corresponds to indices `n = 0, …, λ - 1`. -/
theorem Exercise_4_1_4_3 {a b d : ℕ} (hdg : d = Nat.gcd a b) (hb : 0 < b) (hab : b ≤ a)
    (i : ℕ) :
    (seqOfPos (divInputs_lt hdg hb hab).1 (divInputs_lt hdg hb hab).2).q i
      = (seqOfPos hb hab).q i :=
  sorry


/-- Source scaling for all permitted inputs, including b=0 and positive gcd. -/
theorem gcd_scaled_trace (a b : ℕ) (hab : b ≤ a) (hd : 0 < Nat.gcd a b) :
    let d := Nat.gcd a b
    ANTLocal.Euclid.divisions (a / d) (b / d) = ANTLocal.Euclid.divisions a b ∧
    (∀ i ≤ ANTLocal.Euclid.divisions a b + 1,
      ANTLocal.Euclid.r (a / d) (b / d) i = ANTLocal.Euclid.r a b i / d) ∧
    ∀ i, 1 ≤ i → i ≤ ANTLocal.Euclid.divisions a b →
      ANTLocal.Euclid.q (a / d) (b / d) i = ANTLocal.Euclid.q a b i := by
  sorry

end EuclidSequence
