/-
Authors: Yankun Wang
-/

module

public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-!
# Remark 8.4.2: expectation depends only on the distribution

Equation (8.19) `E[X] = ∑_{s} s · P[X = s]` sums only the mass function of `X`, so the
expectation of a real-valued random variable depends only on its distribution: if `X'` is another
random variable with the same distribution as `X`, then `E[X] = E[X']`.

Mathlib already owns the general statement: `ProbabilityTheory.IdentDistrib f g μ ν` says that the
laws of `f` and `g` coincide (`Measure.map f μ = Measure.map g ν`), and
`IdentDistrib.integral_eq` concludes equality of expectations in any real normed space. The
project's vocabulary for "`X` has distribution `μ`" is `ProbabilityTheory.HasLaw`. The declarations
below are thin source-facing bridges fixing the real-valued surface; the general owners are only
reused in the trailing `#check` block.

The source's parenthetical "or essentially the same" is read as equality of laws, not as
almost-everywhere equality of `X` and `X'` on a common sample space; the latter is recorded
separately as a sufficient condition, not as the meaning of the remark.
-/

universe u v

open MeasureTheory ProbabilityTheory

public section

namespace ProbabilityTheory

/-- Remark 8.4.2. Expectation depends only on the distribution: if the real-valued random
variables `X : Ω → ℝ` and `X' : Ω' → ℝ` are identically distributed, i.e. their laws
`Measure.map X P` and `Measure.map X' Q` coincide, then `E[X] = E[X']`, that is
`∫ ω, X ω ∂P = ∫ ω', X' ω' ∂Q`. The variables may live on different sample spaces; no coupling
or common sample space is assumed. -/
theorem expectation_eq_of_identDistrib {Ω : Type u} {Ω' : Type v} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] {P : Measure Ω} {Q : Measure Ω'} [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] {X : Ω → ℝ} {X' : Ω' → ℝ} (h : IdentDistrib X X' P Q) :
    ∫ ω, X ω ∂P = ∫ ω', X' ω' ∂Q :=
  sorry

/-- Remark 8.4.2. Same-distribution form: if the real-valued random variables `X, X' : Ω → ℝ`
both have the same law `μ` under `P`, then `E[X] = E[X']`. -/
theorem expectation_eq_of_hasLaw {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω}
    {X X' : Ω → ℝ} {μ : Measure ℝ} (hX : HasLaw X μ P) (hX' : HasLaw X' μ P) :
    ∫ ω, X ω ∂P = ∫ ω, X' ω ∂P :=
  sorry

/-- Remark 8.4.2. Almost-everywhere equality of real-valued random variables on a common
probability space is a sufficient condition for equality of expectations. This records one reading
of the source's "essentially the same distribution" without identifying it with equality of
laws. -/
theorem expectation_eq_of_ae_eq {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X X' : Ω → ℝ} (h : X =ᵐ[P] X') :
    ∫ ω, X ω ∂P = ∫ ω, X' ω ∂P :=
  sorry

end ProbabilityTheory

/- Remark 8.4.2 canonical reuse: laws of random variables, their integral equality, the project's
`HasLaw` predicate, and the a.e.-equality integral congruence are already owned by mathlib. -/
#check @ProbabilityTheory.IdentDistrib.integral_eq
#check @ProbabilityTheory.HasLaw.identDistrib
#check @MeasureTheory.integral_congr_ae
