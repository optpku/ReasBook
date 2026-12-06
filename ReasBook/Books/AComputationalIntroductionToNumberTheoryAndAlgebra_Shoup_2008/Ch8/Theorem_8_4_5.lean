/-
Authors: Yankun Wang
-/

module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Probability.Notation
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Definition_8_4_1
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Definition_8_3_1_RandomVariable
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Theorem_8_4_3
import all AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Definition_8_4_1

/-!
# Theorem 8.4.5: expectation as a tail sum

The source (labelled `Theorem 8.17` inside §8.4, "Expectation and variance") states: if `X` is a
random variable taking only non-negative integer values, then `E[X] = ∑_{i ≥ 1} P[X ≥ i]`, and
notes that the sum is finite because `X` has finite image. The finite-sample identity is the
chapter's primary form, using `PMF.expectation` and the actual mass of each tail event.
The measure-level form gives the extended nonnegative identity for a measurable `X`.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

public noncomputable section

namespace ProbabilityTheory

/-- Measure-level tail-sum identity underlying Theorem 8.4.5: for a `ℕ`-valued random variable
`X`, the `ℝ≥0∞`-valued expectation satisfies
`∫⁻ ω, (X ω : ℝ≥0∞) ∂μ = ∑' i : ℕ, μ {ω | i + 1 ≤ X ω}`, i.e. `E[X] = ∑_{i ≥ 1} P[X ≥ i]`
with the tail probabilities read at the events `X ≥ i + 1`. -/
theorem integral_eq_tsum_tail_measure {Ω : Type u} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Ω → ℕ) (hX : Measurable X) :
    ∫⁻ ω, (X ω : ℝ≥0∞) ∂μ = ∑' i : ℕ, μ {ω | (i + 1 : ℕ) ≤ X ω} := by
  classical
  let tail (i : ℕ) : Set Ω := {ω | i + 1 ≤ X ω}
  let step (i : ℕ) : Ω → ℝ≥0∞ := (tail i).indicator 1
  have hTail (i : ℕ) : MeasurableSet (tail i) :=
    hX (Set.to_countable {j : ℕ | i + 1 ≤ j}).measurableSet
  have hstep (i : ℕ) : AEMeasurable (step i) μ :=
    (measurable_const.indicator (hTail i)).aemeasurable
  have hω (ω : Ω) : (X ω : ℝ≥0∞) = ∑' i, step i ω := by
    rw [tsum_eq_sum (s := Finset.range (X ω))]
    · rw [show (∑ i ∈ Finset.range (X ω), step i ω) = ∑ _ ∈ Finset.range (X ω), (1 : ℝ≥0∞) by
        apply Finset.sum_congr rfl
        intro i hi
        simp [step, tail, Set.indicator_of_mem, Finset.mem_range.mp hi]]
      simp
    · intro i hi
      simp [step, tail, Finset.mem_range] at hi ⊢
      exact hi
  calc
    (∫⁻ ω, (X ω : ℝ≥0∞) ∂μ) = ∫⁻ ω, ∑' i, step i ω ∂μ := lintegral_congr hω
    _ = ∑' i, μ (tail i) := by
      rw [lintegral_tsum hstep]
      exact tsum_congr fun i ↦ lintegral_indicator_one (hTail i)

namespace PMF

/-- The probability that a nonnegative integer outcome is greater than `i`. -/
noncomputable def natTailProbability {Ω : Type u} (p : PMF Ω) (X : Ω → ℕ) (i : ℕ) : ℝ :=
  (p.toOuterMeasure {ω | i < X ω}).toReal

/-- Theorem 8.4.5 (source "Theorem 8.17"). For a random variable `X : Ω → ℕ` on a finite sample
space with distribution `p`, the expectation `E[X] = PMF.expectation p (fun ω ↦ (X ω : ℝ))` equals
the tail sum `∑_{i ≥ 1} P[X ≥ i]`, written from index `0` as `∑' i : ℕ, P[X ≥ i + 1]` with tail
masses of the events `{ω | i < X ω}` transformed to `ℝ`. -/
theorem expectation_nat_eq_tsum_tail {Ω : Type u} [Fintype Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (p : PMF Ω) (X : Ω → ℕ) :
    expectation p (fun ω ↦ (X ω : ℝ)) = ∑' i : ℕ, natTailProbability p X i := by
  have hX : Measurable X := measurable_of_finite X
  calc
    expectation p (fun ω ↦ (X ω : ℝ)) = ∫ ω, (X ω : ℝ) ∂p.toMeasure := by
      rw [expectation, p.integral_eq_sum]
      simp only [smul_eq_mul, mul_comm]
    _ = ∑' i : ℕ, natTailProbability p X i := by
      rw [integral_eq_lintegral_of_nonneg_ae
        (Filter.Eventually.of_forall fun ω ↦ Nat.cast_nonneg (X ω))
        (measurable_of_finite (fun ω ↦ (X ω : ℝ))).aestronglyMeasurable]
      simp only [ENNReal.ofReal_natCast]
      rw [integral_eq_tsum_tail_measure p.toMeasure X hX,
        ENNReal.tsum_toReal_eq (fun i : ℕ ↦ measure_ne_top p.toMeasure {ω | i + 1 ≤ X ω})]
      apply tsum_congr
      intro i
      simp only [natTailProbability, p.toMeasure_apply_eq_toOuterMeasure, Nat.succ_le_iff]

end PMF

end ProbabilityTheory

end

/-
Canonical reuse block: the finite-to-measure expectation bridge of Definition 8.4.1, the
measure-level 0/1 identity of Theorem 8.4.3 (Theorem 8.16, the source's proof ingredient), and the
Definition 8.3.1 point-mass bridge.
-/
#check @PMF.expectation_eq_integral
#check @integral_eq_measureReal_zero_one_valued
#check @ProbabilityTheory.toMeasure_rvEvent_eq_map_apply
