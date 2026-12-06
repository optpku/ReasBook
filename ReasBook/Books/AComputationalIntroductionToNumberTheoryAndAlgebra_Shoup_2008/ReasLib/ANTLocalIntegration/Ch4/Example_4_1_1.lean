/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch4.Theorem_4_1_1
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch4.Theorem_4_1_1_EuclidSequence

/-!
# Example 4.1.1 (Shoup §4.1): the Euclidean algorithm on `a = 100`, `b = 35`

The source fixes `a = 100` and `b = 35` and reads off the table of Theorem 4.1.1:
the remainders are `r₀ = 100`, `r₁ = 35`, `r₂ = 30`, `r₃ = 5`, `r₄ = 0`, the quotients are
`q₁ = 2`, `q₂ = 1`, `q₃ = 6`, and `gcd(100, 35) = r₃ = 5`.

The concrete sequence is the canonical owner `EuclidSequence.example100_35`, a value of
`EuclidSequenceData 100 35 _` whose remainder and quotient columns are the computable
`EuclidSequence.remainder 100 35` and `EuclidSequence.quotient 100 35`. The owner indexes the
quotient column from `0`: `S.q 0`, `S.q 1`, `S.q 2` are the source's `q₁`, `q₂`, `q₃`, and
`S.r 0, …, S.r 4` are the source's `r₀, …, r₄`. The step count `S.stepCount = λ = 3` is the number
of divisions performed. Each table entry is a separate atomic companion theorem so that later
computations can rewrite with it directly.

Statements only: every theorem-like proof body is `:= sorry`.
-/

@[expose] public section

namespace EuclidSequence

/-- Example 4.1.1 (1): the Euclidean remainder sequence on `a = 100`, `b = 35`, with the concrete
computed remainder and quotient columns of `EuclidSequence.remainder 100 35` and
`EuclidSequence.quotient 100 35`. -/
def example100_35 : EuclidSequenceData 100 35 (by decide) :=
  EuclidSequence.ofNat 100 35 (by decide)
    (EuclidSequence.remainder_two_zero_nonempty (by norm_num) (by norm_num))

/-- Example 4.1.1 (2): the initial remainder `r₀ = 100`. -/
theorem example100_35_r_zero : example100_35.r 0 = 100 :=
  sorry

/-- Example 4.1.1 (3): the remainder `r₁ = 35`. -/
theorem example100_35_r_one : example100_35.r 1 = 35 :=
  sorry

/-- Example 4.1.1 (4): the remainder `r₂ = 30`. -/
theorem example100_35_r_two : example100_35.r 2 = 30 :=
  sorry

/-- Example 4.1.1 (5): the last positive remainder `r₃ = 5`. -/
theorem example100_35_r_three : example100_35.r 3 = 5 :=
  sorry

/-- Example 4.1.1 (6): the terminal remainder `r₄ = 0`. -/
theorem example100_35_r_four : example100_35.r 4 = 0 :=
  sorry

/-- Example 4.1.1 (7): the source's first quotient `q₁ = 2`, i.e. `q 0 = 2` in the zero-indexed
owner quotient column. -/
theorem example100_35_q_zero : example100_35.q 0 = 2 :=
  sorry

/-- Example 4.1.1 (8): the source's second quotient `q₂ = 1`, i.e. `q 1 = 1`. -/
theorem example100_35_q_one : example100_35.q 1 = 1 :=
  sorry

/-- Example 4.1.1 (9): the source's third quotient `q₃ = 6`, i.e. `q 2 = 6`. -/
theorem example100_35_q_two : example100_35.q 2 = 6 :=
  sorry

/-- Example 4.1.1 (10): the source's `λ = 3`, the number of divisions performed. -/
theorem example100_35_stepCount : example100_35.stepCount = 3 :=
  sorry

/-- Example 4.1.1 (11): the last remainder is the gcd, `r λ = gcd(100, 35)`, from the general
endpoint theorem `EuclidSequenceData.gcd_eq_last`. -/
theorem example100_35_gcd :
    example100_35.r example100_35.stepCount = Nat.gcd 100 35 :=
  sorry

/-- Example 4.1.1 (12): the source's final numerical conclusion `gcd(100, 35) = r₃ = 5`. -/
theorem example100_35_gcd_eq_five :
    example100_35.r example100_35.stepCount = 5 :=
  sorry

end EuclidSequence
