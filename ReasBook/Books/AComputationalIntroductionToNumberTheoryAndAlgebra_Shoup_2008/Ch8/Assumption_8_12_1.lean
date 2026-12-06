/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Assumption_8_12_1_ExtendedExpectation
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Remark_8_12_1

/-!
# Assumption 8.12.1: identities of §8.4 with finite or extended expectations

In the countably infinite discrete setting of §8.10.4 the sample space `Ω` carries a probability
distribution `p : PMF Ω` and a real-valued random variable is a plain function `X : Ω → ℝ`.
The source states that Theorem 8.14 (linearity of expectation) still holds when `E[X]` and `E[Y]`
are finite; that equation (8.21) also holds when each individual expectation `E[Xᵢ]` is finite;
that, more generally, additivity holds whenever `E[X]` and `E[Y]` exist, except for the two
opposed-infinity cases; and that scaling `E[aX] = a E[X]` holds whenever `E[X]` exists, except
for `a = 0` with `E[X] = ±∞`.

Clauses (1), (2) and the `a = 0` branch of clause (4) are stated as restricted `example`s that
apply the canonical project owners `PMF.integral_add_of_hasFiniteExpectation` (finite
additivity, Theorem 8.14), `PMF.integral_finsetSum_of_hasFiniteExpectation` (equation (8.21)) and
`PMF.extendedValue_zero_mul_of_hasFiniteExpectation` directly, so no duplicate alias is introduced.
Clauses (3) and (4) are source-facing declarations using the extended-real owner
`PMF.extendedValue` of `Ch8.Assumption_8_12_1_ExtendedExpectation`, which records whether `E[X]` is
a real number, `+∞` or `-∞`, and is faithfully distinct from the bare Bochner integral; the
general-parameter ownership of the same identities is recorded by `#check` of
`PMF.extendedValue_add`, `PMF.existsExpectation_add_of_not_opposed` and
`PMF.extendedValue_const_mul`.
-/

open MeasureTheory ProbabilityTheory
open scoped BigOperators

public section

universe u v

namespace ProbabilityTheory

namespace PMF

variable {Ω : Type u} [MeasurableSpace Ω] [MeasurableSingletonClass Ω]

/-- Assumption 8.12.1 (3): if `E[X]` and `E[Y]` exist (`PMF.ExistsExpectation`, i.e. not both
parts are infinite) and neither opposed-infinity case `E[X] = +∞, E[Y] = -∞` or
`E[X] = -∞, E[Y] = +∞` occurs, then `E[X + Y] = E[X] + E[Y]` in `WithTop (WithBot ℝ)`. The
source's conclusion includes the existence of `E[X + Y]`, which is not assumed here;
`PMF.existsExpectation_add_of_not_opposed` derives it. -/
theorem extendedValue_add_of_existsExpectation (p : PMF Ω) (X Y : Ω → ℝ)
    (hX : p.ExistsExpectation X) (hY : p.ExistsExpectation Y)
    (hcase₁ : ¬(p.IsPosInfiniteExpectation X ∧ p.IsNegInfiniteExpectation Y))
    (hcase₂ : ¬(p.IsNegInfiniteExpectation X ∧ p.IsPosInfiniteExpectation Y)) :
    p.extendedValue (fun ω ↦ X ω + Y ω) = p.extendedValue X + p.extendedValue Y :=
  sorry

/-- Assumption 8.12.1 (4): if `E[X]` exists, then `E[aX] = a E[X]` for `a ≠ 0`, where the
right-hand side is the signed scalar action `PMF.signedScale a` on `WithTop (WithBot ℝ)`
(finite `r ↦ a * r`, and `±∞` flipped by a negative scalar), matching the source. The source's
only exception is `a = 0` with `E[X] = ±∞`, treated in clause (5). -/
theorem extendedValue_const_mul_of_existsExpectation (p : PMF Ω) (X : Ω → ℝ) (a : ℝ)
    (ha : a ≠ 0) (hX : p.ExistsExpectation X) :
    p.extendedValue (fun ω ↦ a * X ω) = signedScale a (p.extendedValue X) :=
  sorry

end PMF

/- Assumption 8.12.1 (1): with `E[X]` and `E[Y]` finite, Theorem 8.14 (additivity) still holds;
direct use of the canonical project owner `PMF.integral_add_of_hasFiniteExpectation` from
`Ch8.Remark_8_12_1`, with the expected restricted statement displayed. -/
example {Ω : Type u} [MeasurableSpace Ω] [MeasurableSingletonClass Ω] (p : PMF Ω) (X Y : Ω → ℝ)
    (hX : p.HasFiniteExpectation X) (hY : p.HasFiniteExpectation Y) :
    ∫ ω, X ω + Y ω ∂p.toMeasure = ∫ ω, X ω ∂p.toMeasure + ∫ ω, Y ω ∂p.toMeasure :=
  p.integral_add_of_hasFiniteExpectation X Y hX hY

/- Assumption 8.12.1 (2): with each individual `E[Xᵢ]` finite, equation (8.21) still holds for
any finite index set `s` (including the empty one); direct use of the canonical project owner
`PMF.integral_finsetSum_of_hasFiniteExpectation` from `Ch8.Remark_8_12_1`. -/
example {Ω : Type u} {ι : Type v} [MeasurableSpace Ω] [MeasurableSingletonClass Ω] (p : PMF Ω)
    (s : Finset ι) (X : ι → Ω → ℝ) (hX : ∀ i ∈ s, p.HasFiniteExpectation (X i)) :
    ∫ ω, ∑ i ∈ s, X i ω ∂p.toMeasure = ∑ i ∈ s, ∫ ω, X i ω ∂p.toMeasure :=
  p.integral_finsetSum_of_hasFiniteExpectation s X hX

/- Assumption 8.12.1 (3): "more generally, if `E[X]` and `E[Y]` exist, then
`E[X + Y] = E[X] + E[Y]`, unless `E[X] = ∞, E[Y] = -∞` or `E[X] = -∞, E[Y] = ∞`." The main
declaration `PMF.extendedValue_add_of_existsExpectation` above states both the equality (excluding
the two opposed-infinity cases) and the existence of `E[X + Y]`. The joint, general-parameter
version is the project owner `PMF.extendedValue_add`: -/
#check @PMF.extendedValue_add

/- Assumption 8.12.1 (3), existence conclusion: in the nonexceptional cases `E[X + Y]` exists
(project owner `PMF.existsExpectation_add_of_not_opposed`); this is the part of the source clause
not carried by the equality `PMF.extendedValue_add_of_existsExpectation`. -/
#check @PMF.existsExpectation_add_of_not_opposed

/- Assumption 8.12.1 (4): "if `E[X]` exists, then `E[aX] = aE[X]`, unless `a = 0` and
`E[X] = ±∞`." The main declaration `PMF.extendedValue_const_mul_of_existsExpectation` above
states this for `a ≠ 0`; the joint, general-parameter version is the project owner (whose
right-hand side is the signed action `PMF.signedScale a`): -/
#check @PMF.extendedValue_const_mul

/- Assumption 8.12.1 (4), `a = 0` branch: the source's only exception is `a = 0` together with
`E[X] = ±∞`; when `E[X]` is finite (`PMF.IsFiniteExpectation`, i.e. `HasFiniteExpectation`) the
identity `E[0 · X] = 0 = 0 · E[X]` is valid. Canonical owner
`PMF.extendedValue_zero_mul_of_hasFiniteExpectation`, used directly on that restricted statement: -/
example {Ω : Type u} [MeasurableSpace Ω] [MeasurableSingletonClass Ω] (p : PMF Ω) (X : Ω → ℝ)
    (hfin : p.IsFiniteExpectation X) :
    p.extendedValue (fun ω ↦ (0 : ℝ) * X ω) = 0 :=
  p.extendedValue_zero_mul_of_hasFiniteExpectation X hfin

end ProbabilityTheory

end
