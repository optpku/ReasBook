/-
Authors: Yankun Wang
-/

module

public import Mathlib.Probability.ProbabilityMassFunction.Integrals
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Measure.MeasureSpace
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Remark_8_12_3_Series
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Remark_8_12_3_Geometric

/-!
# Remark 8.12.3: infinite sums of expectations need not interchange

Equation (8.21), the finite linearity `E[X + Y] = E[X] + E[Y]`, invites the guess that for a
countably infinite family `{X_i}_{i=1}^∞` of real-valued random variables one still has
`E[X] = ∑_i E[X_i]` for the series random variable `X := ∑_i X_i`. The source remark records that
this hope is **false in general**: the equality can fail even when every individual expectation
`E[X_i]` is non-negative and even when `∑_i X_i(ω)` converges absolutely for each `ω`. The
interchange is valid when the summands themselves are non-negative (Theorem 8.40, i.e. Tonelli).

On a sample space `Ω` with `p : PMF Ω` a random variable is a plain measurable function
`X : Ω → ℝ` with expectation the Bochner integral `E[X] = ∫ ω, X ω ∂p.toMeasure`, and the series
random variable is the term `fun ω ↦ ∑' i, X i ω`. The main labeled entry states the existence of
a counterexample to the interchange under the stated hypotheses. The positive result for
non-negative summands (Theorem 8.40) is not restated here: it is the canonical Tonelli identity
`MeasureTheory.lintegral_tsum`, checked at the end of this file. The explicit Example 8.49 witness
— the geometric law `P(j) = 2⁻ʲ` and the random variables `X i` taking `2^i` at `i + 1`,
`-2^(i+1)` at `i + 2`, and `0` elsewhere — satisfies the convergence and integrability hypotheses
while the interchange fails, as asserted by `geometricWitness_tsum_interchange_fails`.

The concrete witness data live in `Ch8.Remark_8_12_3_Geometric` and the well-definedness of the
series random variable in `Ch8.Remark_8_12_3_Series`.
-/

universe u

open MeasureTheory ProbabilityTheory

open scoped ENNReal

public section

/-- Remark 8.12.3: the interchange `E[∑_i X_i] = ∑_i E[X_i]` for the series random variable
`X := ∑_i X_i` is not in general true, even when every random variable `X i` is measurable with
finite expectation, and the series `∑_i X i ω` converges absolutely at every outcome. The
source's stated counterexample (Example 8.49) is recorded by
`geometricWitness_tsum_interchange_fails`; such a witness exists. -/
theorem exists_tsum_expectation_interchange_failure :
    ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (p : PMF Ω) (X : ℕ → Ω → ℝ),
      (∀ i, Measurable (X i)) ∧ (∀ i, Integrable (X i) p.toMeasure) ∧
      (∀ ω, Summable fun i ↦ ‖X i ω‖) ∧
      Integrable (fun ω ↦ ∑' i, X i ω) p.toMeasure ∧
      (∫ ω, (∑' i, X i ω) ∂p.toMeasure ≠ ∑' i, ∫ ω, X i ω ∂p.toMeasure) := sorry

/-- Remark 8.12.3: the Example 8.49 witness — the geometric law on `ℕ+` and the
random variables `X i` equal to `2^i` at `i + 1`, to `-2^(i+1)` at `i + 2`, and to `0` elsewhere —
has absolutely convergent series at every outcome and a well-defined integrable series random
variable, yet its interchange fails: `E[X] = 1` while `∑_i E[X_i] = 0`. -/
theorem geometricWitness_tsum_interchange_fails :
    (∀ i, Integrable (geometricRandomVariable i) geometricLaw.toMeasure) ∧
      (∀ k, Summable fun i ↦ ‖geometricRandomVariable i k‖) ∧
      Integrable (fun k ↦ ∑' i, geometricRandomVariable i k) geometricLaw.toMeasure ∧
      (∫ k, (∑' i, geometricRandomVariable i k) ∂geometricLaw.toMeasure ≠
        ∑' i, ∫ k, geometricRandomVariable i k ∂geometricLaw.toMeasure) := sorry

end

-- Remark 8.12.3 canonical reuse: the positive companion "the interchange holds when the summands
-- are non-negative" is `MeasureTheory.lintegral_tsum` (Tonelli), and the Bochner interchange holds
-- under a summability-of-integrals hypothesis via
-- `MeasureTheory.hasSum_integral_of_summable_integral_norm`; these are exactly the extra hypotheses
-- whose absence the witness above exhibits. The positive case is Theorem 8.40 and
-- `PMF.integral_eq_tsum` is the discrete expectation identity behind
-- `E[X_i] = ∑_ω X_i(ω) p(ω)`.
#check @MeasureTheory.lintegral_tsum
#check @MeasureTheory.integral_tsum
#check @MeasureTheory.hasSum_integral_of_summable_integral_norm
#check @PMF.integral_eq_tsum
