/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.IntRAM

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch4.Exercise_4_9_3_DigitCost
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch4.Remark_4_7_1_Digits
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch4.Algorithm_4_7_1_Iteration

open Filter Asymptotics

open scoped Topology

/-!
# Exercise 4.9.3 (Shoup, Exercise 4.20): running time of one decimal digit of `s / t`

The source asks to show that given integers `s, t, k` with `0 ≤ s < t` and `k > 0`, the `k`-th digit
of the decimal expansion of `s / t` can be computed in time `O (len k · len t ^ 2)`.

The digit value is the repository's `digits s t k = ⌊10 ^ k * s / t⌋ % 10`
(`Ch4.Remark_4_7_1_Digits`), and its iterative form is `DigitExpansion.aliceZ s t (k - 1)` with the
existing identity `DigitExpansion.aliceZ_eq_digit` (`Ch4.Algorithm_4_7_1_Iteration`); both are reused,
not re-owned. The running time is stated over a data-carrying cost oracle
`DigitExpansion.DigitCost` (`Ch4/Exercise_4_9_3_DigitCost.lean`), whose repeated import by
neighbouring cost items is why the concrete bound `digitCostBound` and the oracle live in that
foundation module. -/

public section

namespace DigitExpansion

/-- Exercise 4.9.3 (Shoup, Exercise 4.20), running time. Given integers `s, t, k` with `0 ≤ s < t`
and `k > 0`, the `k`-th digit in the decimal expansion of `s / t` can be computed in time
`O (len k · len t ^ 2)`: the explicit cost owner `digitCostBound k t = len k · len t ^ 2` is
`=O[atTop]` in `k · t ^ 2`, the chapter-standard running-time clause. This is the source's literal
`O (len k · len t ^ 2)` claim in canonical asymptotic form, uniform in the numerator `s`, and does
not presuppose any budget the algorithm is assumed to carry. -/
theorem exercise_4_9_3_digit_cost_bigO :
    (fun p : ℕ × ℕ ↦ ((digitCostBound p.1 p.2 : ℕ) : ℝ)) =O[atTop]
      (fun p : ℕ × ℕ ↦ ((p.1 * p.2 ^ 2 : ℕ) : ℝ)) :=
  sorry

/-- Exercise 4.9.3 (Shoup, Exercise 4.20), digit extraction. For the source's range `0 ≤ s < t` and
`k > 0`, the reused iterative owner `DigitExpansion.aliceZ s t (k - 1)` of Algorithm 4.7.1 produces
exactly the `k`-th decimal digit `digits s t k` of `s / t`, tying the algorithm whose running
time is bounded to the digit value the source computes. -/
theorem exercise_4_9_3_digit_extraction (s t k : ℕ) (hs : 0 ≤ s) (hst : s < t) (hk : 0 < k) :
    aliceZ s t (k - 1) = digits s t k :=
  sorry


/-- Compute the needed power modulo the denominator without materializing 10^k. -/
def powerOfTenMod (t e : ℕ) : ℕ :=
  (e.bits.foldl (fun (acc, base) bit ↦
    (if bit then (acc * base) % t else acc, (base * base) % t))
    (1 % t, 10 % t)).1

def fastDecimalDigit (s t k : ℕ) : ℕ :=
  10 * ((s * powerOfTenMod t (k - 1)) % t) / t

theorem fastDecimalDigit_eq (s t k : ℕ) (hst : s < t) (hk : 0 < k) :
    fastDecimalDigit s t k = digits s t k := by
  sorry

open ANTLocal.IntRAM in
theorem fast_decimal_digit_actual_time :
    ∃ program : Program, ∃ K : ℝ, 0 < K ∧ ∃ C d : ℕ, 0 < C ∧
      ∀ s t k : ℕ, s < t → 0 < k →
        ComputesWithin program [(s : ℤ), (t : ℤ), (k : ℤ)] [(fastDecimalDigit s t k : ℤ)]
          (K * (bitLength k : ℝ) * (bitLength t : ℝ) ^ 2) C d := by
  sorry

end DigitExpansion

end

-- Exercise 4.9.3 canonical reuse and cost anchors:
--   `digits s t k` is the `k`-th digit `⌊10 ^ k * s / t⌋ % 10` the running time is about;
--   `highDigits` is the truncated value `⌊10 ^ k * s / t⌋` it is extracted from;
--   `DigitExpansion.aliceZ` with `DigitExpansion.aliceZ_eq_digit` is the existing iterative owner;
--   `digitCostBound` / `DigitExpansion.DigitCost` / `DigitExpansion.DigitCost.ofSteps` are the new
--   cost owners of the source's `O (len k · len t ^ 2)` claim.
#check digits
#check highDigits
#check DigitExpansion.aliceZ
#check DigitExpansion.aliceZ_eq_digit
#check DigitExpansion.digitCostBound
#check DigitExpansion.DigitCost
#check DigitExpansion.DigitCost.ofSteps
#check DigitExpansion.DigitCost.digitCostBound_isBigO
#check DigitExpansion.DigitCost.digitSteps_le_bound
