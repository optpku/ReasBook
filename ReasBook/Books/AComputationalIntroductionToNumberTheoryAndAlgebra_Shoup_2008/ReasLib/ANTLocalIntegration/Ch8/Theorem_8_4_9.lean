/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Theorem_8_4_3
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Theorem_8_4_6
public import Mathlib.Probability.Moments.Variance

/-!
# Theorem 8.4.9: variance of a 0/1-valued random variable

The source (labelled `Theorem 8.21` inside §8.4, "Expectation and variance") states: let `X` be
a `0/1`-valued random variable with `p := P[X = 1]` and `q := P[X = 0] = 1 - p`. Then
`Var[X] = p * q`.

As throughout §8.4, a `0/1`-valued random variable `X : Ω → ℝ` is an `Ω → ℝ` function that
is a.e. equal to the indicator `{ω | X ω = 1}.indicator 1`, the event probability `P[X = 1]` is
`μ.real {ω | X ω = 1}`, and `Var[X; μ]` is `ProbabilityTheory.variance X μ`. The complementary
event probability is `P[X = 0] = μ.real {ω | X ω = 0} = 1 - P[X = 1]`.

The proof plan mirrors the source: `E[X] = P[X = 1]` (`Theorem 8.4.3`), `E[X ^ 2] = E[X]` since
`X` is `0/1`-valued, and `Var[X] = E[X ^ 2] - E[X] ^ 2` (`Theorem 8.4.6` (1)).
-/

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory

noncomputable section

public section

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Helper: a `0/1`-valued random variable on a probability space has finite second moment,
supplying the `MemLp X 2 μ` side condition of `variance_eq_sub`. -/
theorem memLp_two_zero_one_valued (X : Ω → ℝ)
    (hX01 : X =ᵐ[μ] {ω | X ω = 1}.indicator 1) (hX : AEStronglyMeasurable X μ) :
    MemLp X 2 μ := by
  apply (memLp_top_of_bound hX 1 ?_).mono_exponent (by simp)
  filter_upwards [hX01] with ω hω
  rw [hω, Set.indicator]
  split <;> simp

/-- Theorem 8.4.9. Let `X` be a `0/1`-valued random variable with `p := P[X = 1]` and
`q := P[X = 0] = 1 - p`. Then `Var[X] = p * q`, i.e. `Var[X; μ] = p * (1 - p)` with
`p = μ.real {ω | X ω = 1}`. The complementary event probability
`q = μ.real {ω | X ω = 0}` equals `1 - p` and the `q`-form `Var[X] = q * (1 - q)` follows. -/
theorem variance_zero_one_valued (X : Ω → ℝ)
    (hX01 : X =ᵐ[μ] {ω | X ω = 1}.indicator 1) (hX : AEStronglyMeasurable X μ) :
    Var[X; μ] = μ.real {ω | X ω = 1} * (1 - μ.real {ω | X ω = 1}) := by
  have hsq : X ^ 2 =ᵐ[μ] X := by
    filter_upwards [hX01] with ω hω
    change (X ω) ^ 2 = X ω
    rw [hω, Set.indicator]
    split <;> simp
  rw [ProbabilityTheory.variance_eq_sub (memLp_two_zero_one_valued X hX01 hX),
    integral_congr_ae hsq, integral_eq_measureReal_zero_one_valued X hX01 hX]
  ring

/-- Source-wording companion to `variance_zero_one_valued`: with `p := P[X = 1]` and
`q := 1 - p`, the variance is `Var[X] = p * q`. The identity `q = μ.real {ω | X ω = 0}`
is derived via the complement probability, not assumed. -/
theorem variance_zero_one_valued_eq_p_mul_q (X : Ω → ℝ)
    (hX01 : X =ᵐ[μ] {ω | X ω = 1}.indicator 1) (hX : AEStronglyMeasurable X μ)
    (p q : ℝ) (hp : p = μ.real {ω | X ω = 1}) (hq : q = 1 - p) :
    Var[X; μ] = p * q := by
  rw [hq, hp, variance_zero_one_valued X hX01 hX]

/-- The zero and one events exhaust a 0/1-valued variable up to a null set. -/
theorem measureReal_zero_eq_one_sub_measureReal_one (X : Ω → ℝ)
    (hX01 : X =ᵐ[μ] {ω | X ω = 1}.indicator 1) (hX : AEStronglyMeasurable X μ) :
    μ.real {ω | X ω = 0} = 1 - μ.real {ω | X ω = 1} := by
  have hEvent : NullMeasurableSet {ω | X ω = 1} μ :=
    hX.aemeasurable.nullMeasurableSet_preimage (measurableSet_singleton (1 : ℝ))
  have hComplement : ({ω | X ω = 0} : Set Ω) =ᵐ[μ] ({ω | X ω = 1} : Set Ω)ᶜ := by
    filter_upwards [hX01] with ω hω
    apply propext
    change X ω = 0 ↔ X ω ≠ 1
    by_cases hOne : X ω = 1
    · simp [hOne]
    · have hZero : X ω = 0 := by simpa [Set.indicator_of_notMem, hOne] using hω
      simp [hZero, hOne]
  calc
    _ = μ.real ({ω | X ω = 1} : Set Ω)ᶜ := measureReal_congr hComplement
    _ = μ.real Set.univ - μ.real {ω | X ω = 1} := measureReal_compl₀ hEvent
    _ = _ := by rw [probReal_univ]

end

/-
Canonical reuse block: the mathlib owners used by the source's proof route. `variance_eq_sub` is
Theorem 8.4.6 (1), `integral_indicator_one` is `E[1_S] = P[S]`, and `measureReal_compl` computes the
complement event probability `P[X = 0] = 1 - P[X = 1]`.
-/
#check @ProbabilityTheory.variance_eq_sub
#check @ProbabilityTheory.variance_const_mul
#check @MeasureTheory.integral_indicator_one
#check @MeasureTheory.measureReal_compl
