/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Exercise_8_12_3_ProbabilityLaw
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic
public import Mathlib.MeasureTheory.Measure.MeasureSpace

/-!
# Series random variables are measurable

A recurrent construction in §8.10.4 is the sum `X := ∑_{i} X_i` of a countable family of
real-valued random variables. When every summand is a measurable (a.e. measurable) function the
sum is again a random variable: measurability is preserved by countable sums. This small reusable
lemma owns that well-definedness fact, so downstream items that build `fun ω ↦ ∑' i, X i ω` can
import it directly instead of re-deriving it.
-/

universe u v

open MeasureTheory

public section

/- Measurable space on the positive integers `ℕ+`, namely the canonical subtype measurable space
of `{n : ℕ // 0 < n}`. It is reducible so that `ℕ+`-valued functions and the `ℕ`-indexed
`geometricMeasure` share one measurable structure. -/
#check @instMeasurableSpacePNat

/-- Every singleton of `ℕ+` is measurable for the discrete subtype measurable structure. -/
instance instMeasurableSingletonClassPNat : MeasurableSingletonClass ℕ+ :=
  Subtype.instMeasurableSingletonClass

/-- A countable sum of a.e. measurable real-valued functions is a.e. measurable. This is the
well-definedness of the series random variable `X := ∑_i X_i`; it is the real-valued
specialization of mathlib's `AEMeasurable.tsum`. -/
theorem aemeasurable_tsum {ι : Type u} {α : Type v} [MeasurableSpace α] (μ : Measure α)
    [Countable ι] {X : ι → α → ℝ} (hX : ∀ i, AEMeasurable (X i) μ) :
    AEMeasurable (fun a ↦ ∑' i, X i a) μ :=
  AEMeasurable.tsum hX

end
