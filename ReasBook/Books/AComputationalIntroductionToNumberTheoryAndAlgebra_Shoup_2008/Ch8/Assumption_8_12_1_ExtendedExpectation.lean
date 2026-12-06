/-
Authors: Yankun Wang
-/

module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Definition_8_12_1

/-!
# Extended expectation of a real-valued random variable

In the countably infinite discrete setting of §8.10.4 the sample space `Ω` carries a probability
distribution `p : PMF Ω` and a real-valued random variable is a plain function `X : Ω → ℝ`.
The expectation series `∑_ω X(ω) P(ω)` may diverge, and the source of Assumption 8.12.1
distinguishes three outcomes for `E[X]`: a finite real value, `+∞`, or `-∞`.

The bare Bochner integral `∫ ω, X ω ∂p.toMeasure` (the project's value of `E[X]` when it is
integrable) cannot represent `±∞`, so this module introduces the canonical extended-real owner
`PMF.extendedValue`, valued in `WithTop (WithBot ℝ)`: the summands are split into `X⁺` and `X⁻`,
and the value is `⊤` (`+∞`) when only `X⁺` has infinite integral, `⊥` (`-∞`) when only `X⁻` has infinite
integral, and otherwise the difference of the two finite integrals.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

public section

universe u

namespace ProbabilityTheory

namespace PMF

variable {Ω : Type u} [MeasurableSpace Ω]

/-- The positive part `X⁺ := max (X ω) 0` of a real-valued random variable. -/
noncomputable def positivePart (X : Ω → ℝ) : Ω → ℝ :=
  fun ω ↦ max (X ω) 0

/-- The negative part `X⁻ := max (-X ω) 0` of a real-valued random variable. -/
noncomputable def negativePart (X : Ω → ℝ) : Ω → ℝ :=
  fun ω ↦ max (-X ω) 0

/-- The extended integral `∫⁻_ω X(ω)⁺ dP` of the positive part of `X`, as an `ℝ≥0∞` value. -/
noncomputable def positiveIntegral (p : PMF Ω) (X : Ω → ℝ) : ℝ≥0∞ :=
  ∑' ω, ENNReal.ofReal (positivePart X ω) * p ω

/-- The extended integral `∫⁻_ω X(ω)⁻ dP` of the negative part of `X`, as an `ℝ≥0∞` value. -/
noncomputable def negativeIntegral (p : PMF Ω) (X : Ω → ℝ) : ℝ≥0∞ :=
  ∑' ω, ENNReal.ofReal (negativePart X ω) * p ω

/-- Convert the sums of positive and negative parts to an extended real. The
both-infinite case is assigned zero here; `ExistsExpectation` excludes that case. -/
noncomputable def extendedValueFromParts (positive negative : ℝ≥0∞) : WithTop (WithBot ℝ) :=
  if positive = ⊤ then
    if negative = ⊤ then 0 else ⊤
  else if negative = ⊤ then ⊥
  else WithBot.some (positive.toReal - negative.toReal)

/-- The source's extended expectation when the positive and negative parts are
not both infinite. -/
noncomputable def extendedValue (p : PMF Ω) (X : Ω → ℝ) : WithTop (WithBot ℝ) :=
  extendedValueFromParts (positiveIntegral p X) (negativeIntegral p X)

/-- `E[X]` exists in the source's sense: the positive and negative parts of `X` are not both
infinite, so the expectation series has a definite value in `{-∞} ∪ ℝ ∪ {+∞}`. -/
def ExistsExpectation (p : PMF Ω) (X : Ω → ℝ) : Prop :=
  positiveIntegral p X ≠ ⊤ ∨ negativeIntegral p X ≠ ⊤

/-- `E[X] = -∞`: the negative part of `X` has infinite expectation while the positive part has
finite one. -/
def IsNegInfiniteExpectation (p : PMF Ω) (X : Ω → ℝ) : Prop :=
  negativeIntegral p X = ⊤ ∧ positiveIntegral p X ≠ ⊤

/-- `E[X] = +∞`: the positive part of `X` has infinite expectation while the negative part has
finite one. -/
def IsPosInfiniteExpectation (p : PMF Ω) (X : Ω → ℝ) : Prop :=
  positiveIntegral p X = ⊤ ∧ negativeIntegral p X ≠ ⊤

/-- `E[X] = ±∞`: the expectation of `X` is one of the two infinite extended values. -/
def IsInfiniteExpectation (p : PMF Ω) (X : Ω → ℝ) : Prop :=
  IsNegInfiniteExpectation p X ∨ IsPosInfiniteExpectation p X

/-- `E[X]` is finite, i.e. `X` has finite expectation in the sense of Definition 8.12.1; this is
exactly the project predicate `PMF.HasFiniteExpectation`, restated as a premise on the extended
value. -/
def IsFiniteExpectation (p : PMF Ω) (X : Ω → ℝ) : Prop :=
  HasFiniteExpectation p X

/-- The extended expectation exists exactly when `E[X]` is not undefined, i.e. when the positive and
negative parts are not both infinite. -/
theorem existsExpectation_iff_not_both_infinite (p : PMF Ω) (X : Ω → ℝ) :
    ExistsExpectation p X ↔
      ¬(positiveIntegral p X = ⊤ ∧ negativeIntegral p X = ⊤) :=
  sorry

/-- An integrable real-valued random variable has `E[X] = ∫ ω, X ω ∂p.toMeasure` as a finite
extended value. -/
theorem extendedValue_of_integrable [MeasurableSingletonClass Ω]
    (p : PMF Ω) (X : Ω → ℝ) (hX : Integrable X p.toMeasure) :
    extendedValue p X = WithBot.some (∫ ω, X ω ∂p.toMeasure) :=
  sorry

/-- `E[X] = -∞` exactly when the negative part has infinite extended integral and the positive part
has finite one. -/
theorem extendedValue_eq_bot_iff (p : PMF Ω) (X : Ω → ℝ) :
    extendedValue p X = ⊥ ↔ IsNegInfiniteExpectation p X :=
  sorry

/-- `E[X] = +∞` exactly when the positive part has infinite extended integral and the negative part
has finite one. -/
theorem extendedValue_eq_top_iff (p : PMF Ω) (X : Ω → ℝ) :
    extendedValue p X = ⊤ ↔ IsPosInfiniteExpectation p X :=
  sorry

/-- If `E[X]` exists and is not infinite, then `X` is integrable and `E[X]` is the real Bochner
integral of `X`. -/
theorem integrable_of_exists_of_not_isInfiniteExpectation [MeasurableSingletonClass Ω]
    (p : PMF Ω) (X : Ω → ℝ) (hX : ExistsExpectation p X) (hinf : ¬ IsInfiniteExpectation p X) :
    Integrable X p.toMeasure ∧
      extendedValue p X = WithBot.some (∫ ω, X ω ∂p.toMeasure) :=
  sorry

/-- Existence of `E[X + Y]`: if `E[X]` and `E[Y]` exist and neither opposed-infinity case
(`E[X] = +∞, E[Y] = -∞` or `E[X] = -∞, E[Y] = +∞`) occurs, then `E[X + Y]` exists. The positive
and negative parts of `X + Y` are bounded by those of `X` and `Y`, so the two infinite parts cannot
coincide in the excluded cases. -/
theorem existsExpectation_add_of_not_opposed [MeasurableSingletonClass Ω]
    (p : PMF Ω) (X Y : Ω → ℝ) (hX : ExistsExpectation p X) (hY : ExistsExpectation p Y)
    (hcase₁ : ¬(IsPosInfiniteExpectation p X ∧ IsNegInfiniteExpectation p Y))
    (hcase₂ : ¬(IsNegInfiniteExpectation p X ∧ IsPosInfiniteExpectation p Y)) :
    ExistsExpectation p (fun ω ↦ X ω + Y ω) :=
  sorry

/-- Additivity of the extended expectation: if `E[X]` and `E[Y]` exist and neither
opposed-infinity case (`E[X] = +∞, E[Y] = -∞` or `E[X] = -∞, E[Y] = +∞`) occurs, then
`E[X + Y] = E[X] + E[Y]` in the extended-real order. The existence of `E[X + Y]` is a conclusion,
not a hypothesis; it is available separately as `existsExpectation_add_of_not_opposed`. -/
theorem extendedValue_add [MeasurableSingletonClass Ω]
    (p : PMF Ω) (X Y : Ω → ℝ) (hX : ExistsExpectation p X) (hY : ExistsExpectation p Y)
    (hcase₁ : ¬(IsPosInfiniteExpectation p X ∧ IsNegInfiniteExpectation p Y))
    (hcase₂ : ¬(IsNegInfiniteExpectation p X ∧ IsPosInfiniteExpectation p Y)) :
    extendedValue p (fun ω ↦ X ω + Y ω) = extendedValue p X + extendedValue p Y :=
  sorry

/-- Additivity of the extended expectation for finite expectations: if `E[X]` and `E[Y]` are
finite, then `E[X + Y] = E[X] + E[Y]`. -/
theorem extendedValue_add_of_hasFiniteExpectation [MeasurableSingletonClass Ω]
    (p : PMF Ω) (X Y : Ω → ℝ) (hX : IsFiniteExpectation p X) (hY : IsFiniteExpectation p Y) :
    extendedValue p (fun ω ↦ X ω + Y ω) = extendedValue p X + extendedValue p Y :=
  sorry

/-- Scalar action `a • E[X]` of a real number on an extended value in `WithTop (WithBot ℝ)`:
this is the source's `a E[X]` with the sign respected. On a finite `r` it is `a * r`; on `⊥`
(`-∞`) it is `⊥` for `0 < a` and `⊤` for `a < 0`; on `⊤` (`+∞`) it is `⊤` for `0 < a` and `⊥` for
`a < 0`. The case `a = 0` with `E[X] = ±∞` is left as `0`, where the source leaves `a E[X]`
undefined. -/
noncomputable def signedScale (a : ℝ) : WithTop (WithBot ℝ) → WithTop (WithBot ℝ)
  | some (some r) => some (a * r)
  | some none => if 0 < a then ⊥ else if a < 0 then ⊤ else 0
  | none => if 0 < a then ⊤ else if a < 0 then ⊥ else 0

/-- At a finite value `r`, the signed action is ordinary multiplication:
`signedScale a r = a * r`. -/
@[simp] theorem signedScale_some (a r : ℝ) :
    signedScale a (some (some r) : WithTop (WithBot ℝ)) = some (some (a * r)) := by
  unfold signedScale
  rfl

/-- Scaling of the extended expectation: if `E[X]` exists and `a ≠ 0`, then `E[a X] = a E[X]`,
where the right-hand side is the signed scalar action `PMF.signedScale a` of the source. The only
exception is `a = 0` with `E[X] = ±∞`, covered separately by
`PMF.extendedValue_zero_mul_of_hasFiniteExpectation`. -/
theorem extendedValue_const_mul [MeasurableSingletonClass Ω]
    (p : PMF Ω) (X : Ω → ℝ) (a : ℝ) (ha : a ≠ 0) (hX : ExistsExpectation p X) :
    extendedValue p (fun ω ↦ a * X ω) = signedScale a (extendedValue p X) :=
  sorry

/-- The `a = 0` exception in the source: if `E[X]` is finite (so not `±∞`), then scaling by `0`
holds and `E[0 · X] = 0 · E[X] = 0`. -/
theorem extendedValue_zero_mul_of_hasFiniteExpectation [MeasurableSingletonClass Ω]
    (p : PMF Ω) (X : Ω → ℝ) (hX : IsFiniteExpectation p X) :
    extendedValue p (fun ω ↦ (0 : ℝ) * X ω) = 0 :=
  sorry

end PMF

end ProbabilityTheory
