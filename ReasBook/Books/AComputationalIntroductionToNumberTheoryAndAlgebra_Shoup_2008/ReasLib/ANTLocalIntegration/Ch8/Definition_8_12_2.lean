/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Assumption_8_12_1_ExtendedExpectation

/-!
# Definition 8.12.2: extended expectation with values in `{-∞} ∪ ℝ ∪ {+∞}`

The source extends `E[X] := ∑_ω X(ω) P(ω)` beyond the finite case. If `X` is nonnegative and
`E[X]` is not finite, the defining series diverges to `+∞` regardless of the ordering of its terms,
and one sets `E[X] := ∞`. In general the source splits `X = X⁺ - X⁻` with
`X⁺(ω) := max {0, X(ω)}` and `X⁻(ω) := max {0, -X(ω)}`. Then `X` has finite expectation exactly
when both `X⁺` and `X⁻` have finite expectation. When `E[X]` is not finite and both
`E[X⁺] = E[X⁻] = ∞`, the expectation does not exist; otherwise one defines
`E[X] := E[X⁺] - E[X⁻]`, which is `±∞`, and the defining series diverges to `±∞` regardless of
the ordering of its terms.

The owner `PMF.extendedValue` valued in `WithTop (WithBot ℝ)` encodes this: `⊥` is `-∞`, `⊤` is
`+∞`, and `WithBot.some r` is the finite value `r`. The two parts are the explicit functions
`PMF.positivePart` and `PMF.negativePart`, and their extended integrals are `PMF.positiveIntegral`
and `PMF.negativeIntegral`. The existence condition is `PMF.ExistsExpectation p X`, which excludes
exactly the case where both parts are infinite.
-/

open MeasureTheory ProbabilityTheory

public section

universe u

namespace ProbabilityTheory

namespace PMF

variable {Ω : Type u} [MeasurableSpace Ω]

/-! Definition 8.12.2.

(1) Nonnegative case: for `0 ≤ X` pointwise, `PMF.positiveIntegral p X` is the extended integral
`E[X] = ∫⁻_ω ENNReal.ofReal (X ω) ∂p.toMeasure`, so `E[X] = ∞` exactly when that value is `⊤`.

(2) General case: `PMF.positivePart X` and `PMF.negativePart X` are the source's `X⁺` and `X⁻`,
with `PMF.extendedValue p X` the extended value `E[X⁺] - E[X⁻]`; finiteness is
`PMF.IsFiniteExpectation p X`, i.e. `PMF.HasFiniteExpectation p X`.

(3) Existence: `PMF.ExistsExpectation p X` holds exactly when the two parts are not both
infinite; the infinite values are `PMF.IsNegInfiniteExpectation p X` and
`PMF.IsPosInfiniteExpectation p X`, and the corresponding extended values are read off by
`PMF.extendedValue_eq_bot_iff` and `PMF.extendedValue_eq_top_iff`. The defining formula itself,
`E[X] = E[X⁺] - E[X⁻]` under `PMF.ExistsExpectation p X`, is the companion
`PMF.extendedValue_eq_of_existsExpectation` (with finite and one-sided infinite clauses in
`PMF.extendedValue_eq_some_sub_of_parts_ne_top`, `PMF.extendedValue_eq_top_of_posInfinite`,
`PMF.extendedValue_eq_bot_of_negInfinite`), and the nonnegative case is
`PMF.extendedValue_eq_top_of_nonneg_of_not_finite`. -/
#check @PMF.positivePart
#check @PMF.negativePart
#check @PMF.positiveIntegral
#check @PMF.negativeIntegral
#check @PMF.extendedValue
#check @PMF.ExistsExpectation
#check @PMF.IsFiniteExpectation
#check @PMF.IsNegInfiniteExpectation
#check @PMF.IsPosInfiniteExpectation
#check @PMF.IsInfiniteExpectation
#check @PMF.existsExpectation_iff_not_both_infinite
#check @PMF.extendedValue_eq_bot_iff
#check @PMF.extendedValue_eq_top_iff
#check @PMF.extendedValue_of_integrable

/-- The source decomposition `X = X⁺ - X⁻`, for the explicit parts
`X⁺(ω) := max {0, X(ω)}` and `X⁻(ω) := max {0, -X(ω)}`. -/
theorem positivePart_sub_negativePart (X : Ω → ℝ) :
    X = fun ω ↦ positivePart X ω - negativePart X ω :=
  sorry

/-- `X` has finite expectation if and only if both `X⁺` and `X⁻` have finite expectation. -/
theorem isFiniteExpectation_iff_parts (p : PMF Ω) (X : Ω → ℝ) :
    HasFiniteExpectation p X ↔
      HasFiniteExpectation p (positivePart X) ∧
        HasFiniteExpectation p (negativePart X) :=
  sorry

/-- If both parts of `X` have infinite extended integral, then `E[X]` does not exist. -/
theorem not_existsExpectation_of_both_infinite (p : PMF Ω) (X : Ω → ℝ)
    (hpos : positiveIntegral p X = ⊤) (hneg : negativeIntegral p X = ⊤) :
    ¬ ExistsExpectation p X :=
  sorry

/-- Finite case of the defining formula `E[X] := E[X⁺] - E[X⁻]`: if both parts have finite
extended integral, the extended expectation is the finite value
`(E[X⁺]).toReal - (E[X⁻]).toReal`. -/
theorem extendedValue_eq_some_sub_of_parts_ne_top (p : PMF Ω) (X : Ω → ℝ)
    (hpos : positiveIntegral p X ≠ ⊤) (hneg : negativeIntegral p X ≠ ⊤) :
    extendedValue p X =
      WithBot.some ((positiveIntegral p X).toReal - (negativeIntegral p X).toReal) :=
  sorry

/-- Negative-infinite case of the defining formula: if `E[X⁺] = ∞` and `E[X⁻]` is finite, then
`E[X] = E[X⁺] - E[X⁻] = -∞`, encoded as `⊥`. -/
theorem extendedValue_eq_top_of_posInfinite (p : PMF Ω) (X : Ω → ℝ)
    (hpos : positiveIntegral p X = ⊤) (hneg : negativeIntegral p X ≠ ⊤) :
    extendedValue p X = ⊤ :=
  sorry

/-- Positive-infinite case of the defining formula: if `E[X⁻] = ∞` and `E[X⁺]` is finite, then
`E[X] = E[X⁺] - E[X⁻] = +∞`, encoded as `⊤`. -/
theorem extendedValue_eq_bot_of_negInfinite (p : PMF Ω) (X : Ω → ℝ)
    (hneg : negativeIntegral p X = ⊤) (hpos : positiveIntegral p X ≠ ⊤) :
    extendedValue p X = ⊥ :=
  sorry

/-- The joint defining formula for the extended expectation: whenever `E[X]` exists, i.e. the two
parts are not both infinite, `extendedValue p X` is `⊥` when `E[X⁺] = ∞`, `⊤` when `E[X⁻] = ∞`,
and otherwise the finite difference `(E[X⁺]).toReal - (E[X⁻]).toReal`. -/
theorem extendedValue_eq_of_existsExpectation (p : PMF Ω) (X : Ω → ℝ)
    (hX : ExistsExpectation p X) :
    extendedValue p X =
      (if positiveIntegral p X = ⊤ then (⊤ : WithTop (WithBot ℝ))
       else if negativeIntegral p X = ⊤ then ⊥
       else WithBot.some ((positiveIntegral p X).toReal - (negativeIntegral p X).toReal)) :=
  sorry

/-- Nonnegative case of the source: if `0 ≤ X` pointwise and `X` does not have finite expectation,
then its extended expectation is `+∞`, encoded as `⊤`. -/
theorem extendedValue_eq_top_of_nonneg_of_not_finite (p : PMF Ω) (X : Ω → ℝ)
    (hX : 0 ≤ X) (hinf : ¬ HasFiniteExpectation p X) :
    extendedValue p X = ⊤ :=
  sorry

end PMF

end ProbabilityTheory
