/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Definition_8_4_1
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Probability.Independence.Integration

/-!
# Remark 8.4.5: linearity and multiplicativity of expectation

The source observes that expectation is linear, is not multiplicative in general, and satisfies
`E[XY] = E[X] E[Y]` for independent real-valued random variables. Linearity and the
independent-product identity are already owned by mathlib: `MeasureTheory.integral_add`,
`MeasureTheory.integral_const_mul`, `MeasureTheory.integral_finsetSum`, and
`ProbabilityTheory.IndepFun.integral_fun_mul_eq_mul_integral`. The finite Chapter 8 owner
`PMF.expectation` is bridged to the Bochner integral by `PMF.expectation_eq_integral`.

Non-multiplicativity is recorded by an explicit fair-coin example on `Fin 2`: the indicators of
the two complementary outcomes have product expectation `0`, while the product of their
expectations is `1 / 4`. No independence hypothesis is assumed there.
-/

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

public noncomputable section

namespace ProbabilityTheory

namespace PMF

variable {Ω : Type u} [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]

/-- Remark 8.4.5: for independent real-valued random variables `X` and `Y`, the expectation of
their product is the product of their expectations. The finite-sample form uses the Chapter 8
owner `PMF.expectation` and requires `AEStronglyMeasurable X p.toMeasure` and
`AEStronglyMeasurable Y p.toMeasure` for the canonical mathlib anchor. -/
theorem expectation_mul_of_indep (p : PMF Ω) {X Y : Ω → ℝ} (hXY : IndepFun X Y p.toMeasure)
    (hX : AEStronglyMeasurable X p.toMeasure) (hY : AEStronglyMeasurable Y p.toMeasure) :
    expectation p (fun ω ↦ X ω * Y ω) = expectation p X * expectation p Y := sorry

/-- The fair coin on `Fin 2`, with each outcome having probability `1 / 2`. -/
def fairCoin : PMF (Fin 2) := PMF.uniformOfFintype (Fin 2)

/-- The indicator `1_{ω = i}` of a single outcome `i` of `Fin 2`, as a real-valued function. -/
def outcomeIndicator (i : Fin 2) : Fin 2 → ℝ := fun ω ↦ if ω = i then 1 else 0

/-- Remark 8.4.5: the complementarity of the two fair-coin outcomes gives expectation zero for
the product of the indicators of `0` and `1`. -/
theorem fairCoin_expectation_indicator_mul :
    PMF.expectation fairCoin (fun ω ↦ outcomeIndicator 0 ω * outcomeIndicator 1 ω) = 0 := sorry

/-- Remark 8.4.5: each fair-coin outcome indicator has expectation `1 / 2`, so the product of the
two expectations is `1 / 4`. -/
theorem fairCoin_expectation_indicator_mul_expectation :
    PMF.expectation fairCoin (outcomeIndicator 0) *
      PMF.expectation fairCoin (outcomeIndicator 1) = 1 / 4 := sorry

end PMF

end ProbabilityTheory

/- Remark 8.4.5 (canonical reuse): additivity, scalar homogeneity, finite-sum linearity, and the
independent-product identity of the Bochner integral, together with finite-type measurability. -/
#check fun {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g : α → ℝ}
  (hf : Integrable f μ) (hg : Integrable g μ) ↦
  (integral_add hf hg : ∫ a, f a + g a ∂μ = ∫ a, f a ∂μ + ∫ a, g a ∂μ)
#check fun {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℝ} (r : ℝ) ↦
  (integral_const_mul r f : ∫ a, r * f a ∂μ = r * ∫ a, f a ∂μ)
#check fun {α ι : Type*} [MeasurableSpace α] {μ : Measure α} (s : Finset ι) {f : ι → α → ℝ}
  (hf : ∀ i ∈ s, Integrable (f i) μ) ↦
  (integral_finsetSum s hf : ∫ a, ∑ i ∈ s, f i a ∂μ = ∑ i ∈ s, ∫ a, f i a ∂μ)
#check fun {α : Type*} [MeasurableSpace α] {μ : Measure α} {X Y : α → ℝ}
  (hXY : IndepFun X Y μ) (hX : AEStronglyMeasurable X μ) (hY : AEStronglyMeasurable Y μ) ↦
  (hXY.integral_fun_mul_eq_mul_integral hX hY :
    ∫ a, X a * Y a ∂μ = (∫ a, X a ∂μ) * (∫ a, Y a ∂μ))
#check fun {α : Type*} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α] {μ : Measure α}
  (f : α → ℝ) ↦
  (Measurable.aestronglyMeasurable (measurable_of_finite f) : AEStronglyMeasurable f μ)
