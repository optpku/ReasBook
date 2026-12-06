/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch3.Exercise_3_7_2_Strategy

/-!
# Exercise 3.7.2: the high-level strategy for computing `q` and `r` in division with remainder

Source §3.3.4 "Division with remainder". For unsigned base-`B` integers `a` (with `k` digits) and
`b` (with `ℓ` digits, `b_{ℓ-1} ≠ 0`), the source wants `q` and `r` with `a = bq + r` and
`0 ≤ r < b`, and `q` fitting in `m := k - ℓ + 1` base-`B` digits. Before the detailed Fig. 3.1
procedure, it fixes the following high-level strategy:

`r ← a`

`for i ← m - 1 down to 0 do`

  `qᵢ ← ⌊r / (B^i b)⌋`

  `r ← r - B^i · qᵢ · b`

The procedure itself is the concrete data owner `Ch3.divRemStrategy` (in
`Ch3/Exercise_3_7_2_Strategy`): the initial `r ← a` followed by the descending loop
`Ch3.divRemStrategyLoop`, with one-iteration update `Ch3.divRemStrategyStep`, whose digit is the
existing chapter owner `Ch3.divRemQuotient B b i r = ⌊r / (B^i b)⌋` (§3.3.4, printed
Theorem 3.1). The quotient value returned is `∑_{j = 1..m-1} qⱼ B^j`; the final iteration
`i = 0` removes the last multiple `q₀ · b`, so `q₀` is the running remainder at that point and is
not added to the quotient value (otherwise the first component would be `a`, not `⌊a / b⌋`, when
`m = 1`).

The labeled theorems below are the atomic clauses of the source's correctness claim and of its
induction remark: running the strategy produces `q` and `r` with `a = bq + r` and `r < b`, each
iteration restores the invariant `0 ≤ r < B^(i+1) b`, each digit `qᵢ` is `< B`, and one update is
the exact reduction `r % (B^i b)`.
-/

public section

namespace Ch3

/-- Exercise 3.7.2: the source's high-level strategy computes the quotient and remainder of `a` by
`b`. Running `r ← a` and then, for `i` from `m - 1` down to `0`, the digit
`qᵢ ← ⌊r / (B^i b)⌋` and the update `r ← r - B^i · qᵢ · b`, returns the quotient value
`q = (divRemStrategy B b m a).1 = ∑_{j = 1..m-1} qⱼ B^j` and the final remainder
`r = (divRemStrategy B b m a).2` satisfying the division-with-remainder description
`a = b * q + r` (`0 ≤ r < b` is the separate clause `exercise_3_7_2_remainder_lt`).

The hypotheses match the source's setup: the base `B` is a genuine base (`1 < B`), the divisor `b`
is nonzero (`b ≠ 0`, from `b_{ℓ-1} ≠ 0`), the loop is nonempty (`1 ≤ m`), and the quotient fits
in `m` base-`B` digits (`a < B^m * b`, the source's `m = k - ℓ + 1`; otherwise the source sets
`q ← 0`, `r ← a`). -/
theorem exercise_3_7_2 {B b m a : ℕ} (hB : 1 < B) (hb : b ≠ 0) (hm : 1 ≤ m)
    (ha : a < B ^ m * b) :
    a = b * (divRemStrategy B b m a).1 + (divRemStrategy B b m a).2 :=
  sorry

/-- Exercise 3.7.2, the remainder bound: with `1 < B`, `b ≠ 0`, `m ≥ 1`, and `a < B^m * b`, the
final running remainder of the source's strategy satisfies `0 ≤ r < b`; with
`exercise_3_7_2` this is the source's pair of claims `a = bq + r` and `0 ≤ r < b`. -/
theorem exercise_3_7_2_remainder_lt {B b m a : ℕ} (hB : 1 < B) (hb : b ≠ 0) (hm : 1 ≤ m)
    (ha : a < B ^ m * b) :
    (divRemStrategy B b m a).2 < b :=
  sorry

/-- Exercise 3.7.2, the induction step: if at the beginning of iteration `i` the running remainder
satisfies the source's invariant `0 ≤ r < B^(i+1) b`, then after the iteration
`qᵢ ← ⌊r / (B^i b)⌋`, `r ← r - B^i · qᵢ · b` the new running remainder again satisfies
`Ch3.DivRemLoopInvariant` at index `i`, i.e. `0 ≤ r' < B^(i+1) b`. -/
theorem exercise_3_7_2_invariant {B b i r : ℕ} (hB : 1 < B) (hb : b ≠ 0)
    (hr : DivRemLoopInvariant B b i r) :
    DivRemLoopInvariant B b i (divRemStrategyStep B b i r) :=
  sorry

/-- Exercise 3.7.2, the digit range: under the loop invariant `0 ≤ r < B^(i+1) b`, the estimated
quotient digit `qᵢ = ⌊r / (B^i b)⌋` lies between `0` and `B - 1`, so each digit of the source's
strategy is a valid base-`B` digit. -/
theorem exercise_3_7_2_digit_lt {B b i r : ℕ} (hB : 1 < B) (hb : b ≠ 0)
    (hr : DivRemLoopInvariant B b i r) :
    divRemQuotient B b i r < B :=
  sorry

/-- Exercise 3.7.2, the update is the exact remainder reduction: subtracting the multiple
`B^i · qᵢ b = B^i * b * ⌊r / (B^i b)⌋` leaves `r % (B^i * b)`, so the source's update is exact
and not a truncated subtraction. -/
theorem exercise_3_7_2_step_eq_mod (B b i r : ℕ) :
    divRemStrategyStep B b i r = r % (B ^ i * b) :=
  sorry

/-- Once digit i has been emitted, the next index i−1 has its required stronger bound. -/
theorem exercise_3_7_2_next_invariant {B b i r : ℕ} (hB : 1 < B) (hb : b ≠ 0)
    (hi : 0 < i) (hr : DivRemLoopInvariant B b i r) :
    DivRemLoopInvariant B b (i - 1) (divRemStrategyStep B b i r) :=
  sorry

theorem exercise_3_7_2_lowest_step (B b r : ℕ) :
    divRemStrategyStep B b 0 r = r % b :=
  sorry

end Ch3

end

-- Exercise 3.7.2: the concrete data owners of the strategy and the digit owner it reuses from
-- §3.3.4. The digit `qᵢ = ⌊r / (B^i b)⌋` is the chapter's `Ch3.divRemQuotient`; the running
-- block `B^i * b` is measured by the §3.3.4 invariant `Ch3.DivRemLoopInvariant`.
#check Ch3.divRemStrategy
#check Ch3.divRemStrategyQuotient
#check Ch3.divRemStrategyLoop
#check Ch3.divRemStrategyStep
#check Ch3.divRemStrategyStep_eq_mod
#check Ch3.divRemStrategy_eq_loop
#check Ch3.divRemStrategy_spec
#check Ch3.divRemStrategy_fst_eq
#check Ch3.divRemStrategy_snd_eq
#check Ch3.divRemStrategy_snd_lt
#check Ch3.divRemQuotient
#check Ch3.DivRemLoopInvariant
#check Nat.mod_eq_sub_mul_div
#check Nat.div_add_mod
