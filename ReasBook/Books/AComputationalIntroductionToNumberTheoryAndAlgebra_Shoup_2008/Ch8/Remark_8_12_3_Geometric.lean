/-
Authors: Yankun Wang
-/

module

public import Mathlib.Probability.ProbabilityMassFunction.Integrals
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Remark_8_12_3_Series

/-!
# The geometric-law counterexample for interchanging expectation and series

Example 8.49 of the source book shows that the interchange `E[∑_i X_i] = ∑_i E[X_i]` fails in
general. On the geometric distribution on the positive integers, `P(j) = 2⁻ʲ`, the random variable
`X_i` equals `2^i` at the outcome `i`, `-2^(i+1)` at the outcome `i + 1`, and `0` elsewhere. Every
term has expectation `0`, but the series random variable `X = ∑_i X_i` equals `2` at the single
outcome `1`, so `E[X] = 1`.

This module owns the concrete witness data and its basic computation laws. The measurable space on
`ℕ+` and the measurability of countable sums are owned by
`Ch8.Remark_8_12_3_Series.lean`.
-/

open MeasureTheory ProbabilityTheory

public section

/-- The geometric law on the positive integers with parameter `1/2`, i.e. the probability mass
function `P(j) = 2⁻ʲ` for `j : ℕ+`. -/
noncomputable def geometricLaw : PMF ℕ+ :=
  ⟨fun k ↦ (2⁻¹ : ENNReal) ^ (k : ℕ), by sorry⟩

/-- The defining formula of `geometricLaw`: the mass of `k : ℕ+` is `2⁻ᵏ`. -/
theorem geometricLaw_apply (k : ℕ+) : geometricLaw k = ((2 : ENNReal) ^ (k : ℕ))⁻¹ := sorry

/-- The total mass of `geometricLaw` is `1`, exposing the `PMF.property` obligation behind
`geometricLaw`: the masses sum to `1`. -/
theorem geometricLaw_hasSum : HasSum (fun k : ℕ+ ↦ geometricLaw k) 1 :=
  geometricLaw.property

/-- Example 8.49: the random variable `X i` for the geometric witness, equal to `2^i` at the
outcome `i + 1`, to `-2^(i+1)` at the outcome `i + 2`, and to `0` elsewhere. With the `ℕ+` index
`m = i + 1` this is `X m (m) = 2^(m-1)` and `X m (m + 1) = -2^m`, the source definition verbatim. -/
noncomputable def geometricRandomVariable (i : ℕ) : ℕ+ → ℝ :=
  fun k ↦ if k = (⟨i + 1, Nat.succ_pos i⟩ : ℕ+) then (2 : ℝ) ^ i
    else if k = (⟨i + 2, Nat.succ_pos (i + 1)⟩ : ℕ+) then -((2 : ℝ) ^ (i + 1)) else 0

/-- The value of `geometricRandomVariable i` at the outcome `i + 1` is `2^i`. -/
theorem geometricRandomVariable_apply_self (i : ℕ) :
    geometricRandomVariable i (⟨i + 1, Nat.succ_pos i⟩ : ℕ+) = (2 : ℝ) ^ i := sorry

/-- The value of `geometricRandomVariable i` at the outcome `i + 2` is `-2^(i+1)`. -/
theorem geometricRandomVariable_apply_next (i : ℕ) :
    geometricRandomVariable i (⟨i + 2, Nat.succ_pos (i + 1)⟩ : ℕ+) = -((2 : ℝ) ^ (i + 1)) := sorry

/-- The value of `geometricRandomVariable i` at any other outcome is `0`. -/
theorem geometricRandomVariable_apply_other (i : ℕ) (k : ℕ+)
    (hk : k ≠ (⟨i + 1, Nat.succ_pos i⟩ : ℕ+))
    (hk' : k ≠ (⟨i + 2, Nat.succ_pos (i + 1)⟩ : ℕ+)) :
    geometricRandomVariable i k = 0 := sorry

/-- `X i` is nonzero exactly at the two outcomes `i + 1` and `i + 2`. -/
theorem geometricRandomVariable_ne_zero_iff (i : ℕ) (k : ℕ+) :
    geometricRandomVariable i k ≠ 0 ↔
      k = (⟨i + 1, Nat.succ_pos i⟩ : ℕ+) ∨ k = (⟨i + 2, Nat.succ_pos (i + 1)⟩ : ℕ+) := sorry

/-- Example 8.49: the pointwise series `∑_i X_i(k)` equals `2` at the outcome `1` and `0` at
every other outcome `k ≠ 1`. Indeed at `k : ℕ+` only the summands `X (k - 1)` (value `2^(k-1)`)
and `X k` (value `-2^(k-1)`) contribute, cancelling for `k ≥ 2`; at the single outcome `1` only
`X 0` contributes, with value `2`. -/
theorem geometricRandomVariable_tsum (k : ℕ+) :
    (∑' i, geometricRandomVariable i k) = if k = 1 then 2 else 0 := sorry

/-- Every summand `X i` of the geometric witness is integrable with respect to `geometricLaw`. -/
theorem geometricWitness_integrable (i : ℕ) :
    Integrable (geometricRandomVariable i) geometricLaw.toMeasure := sorry

/-- The pointwise series of the geometric witness is absolutely convergent at every outcome. -/
theorem geometricWitness_abs_summable (k : ℕ+) :
    Summable fun i ↦ ‖geometricRandomVariable i k‖ := sorry

/-- The pointwise series of the geometric witness is convergent at every outcome. -/
theorem geometricWitness_summable (k : ℕ+) :
    Summable fun i ↦ geometricRandomVariable i k := sorry

/-- The series random variable `X = ∑_i X_i` of the geometric witness is a.e. measurable. -/
theorem geometricWitness_aemeasurable :
    AEMeasurable (fun k ↦ ∑' i, geometricRandomVariable i k) geometricLaw.toMeasure :=
  aemeasurable_tsum geometricLaw.toMeasure
    (fun i ↦ (measurable_of_countable (geometricRandomVariable i)).aemeasurable)

/-- Example 8.49: `E[X_i] = 0` for every `i ≥ 1`, since the values `2^i` and `-2^(i+1)` at the
outcomes `i + 1` and `i + 2` carry masses `2⁻⁽ⁱ⁺¹⁾` and `2⁻⁽ⁱ⁺²⁾`, so the two terms of the
expectation cancel. -/
theorem geometricWitness_term_expectation (i : ℕ) :
    ∫ k, geometricRandomVariable i k ∂geometricLaw.toMeasure = 0 := sorry

/-- Example 8.49: the series random variable `X = ∑_i X_i` takes the value `2` at the outcome `1`,
whose probability is `2⁻¹`. -/
theorem geometricWitness_series_value :
    (∑' i, geometricRandomVariable i 1) = 2 ∧ (geometricLaw 1).toReal = 2⁻¹ := sorry

/-- Example 8.49: the expected value of the series random variable `X = ∑_i X_i` is `1`, since
`X` takes the value `2` only at the outcome `1`, whose mass is `2⁻¹`, and vanishes elsewhere. -/
theorem geometricWitness_expectation_sum :
    ∫ k, (∑' i, geometricRandomVariable i k) ∂geometricLaw.toMeasure = 1 := sorry

/-- Example 8.49: `X = ∑_i X_i` is integrable with respect to `geometricLaw`. -/
theorem geometricWitness_integrable_sum :
    Integrable (fun k ↦ ∑' i, geometricRandomVariable i k) geometricLaw.toMeasure := sorry

end
