/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Definition_8_8_1_StatisticalDistance
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Definition_8_3_1_RandomVariable
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Data.ENNReal.Real
public import Mathlib.Data.Fintype.Card

/-!
# Statistical distance is bounded by the probability of disagreement (Exercise 8.8.8)

The source exercise (EXERCISE 8.65) states: if random variables `X` and `Y` on a finite sample space
agree except on an event `F` (that is, `X ω = Y ω` for every `ω ∉ F`), then
`Δ[X; Y] ≤ P[F]`.

Here `Δ[X; Y]` is read through the ownership layer `PMF.statisticalDistance` on the pushed-forward
laws `P.map X` and `P.map Y`, and the event probability `P[F]` is read as
`(P.toMeasure F).toReal`, the real value of the `PMF` measure of the set `F`. The companion lemmas
`PMF.toMeasure_inter_rvEvent_le` and `PMF.abs_toMeasure_rvEvent_sub_le` record the underlying
point-mass comparison `|P[X = s] − P[Y = s]| ≤ P[F]`, via containment of the event `X = s` in
`(Y = s) ∪ F`.
-/

open MeasureTheory ProbabilityTheory ENNReal

public section

universe u

namespace ProbabilityTheory

namespace PMF

variable {Ω S : Type u}

/-- Point-mass comparison behind Exercise 8.8.8: if `X` and `Y` agree off the event `F`, then the
event `X = s` is contained in the union of the events `Y = s` and `F`, so
`P[X = s] ≤ P[Y = s or F]`, written as `P.toMeasure (Y ⁻¹' {s} ∪ F)`, and this is at most
`P[Y = s] + P[F]`. This is the set-theoretic step behind `Δ[X; Y] ≤ P[F]`. -/
theorem toMeasure_inter_rvEvent_le [MeasurableSpace Ω] [Fintype Ω] (P : PMF Ω) (X Y : Ω → S)
    (F : Set Ω) (h : ∀ ω, ω ∉ F → X ω = Y ω) (s : S) :
    (P.toMeasure (rvEvent X s)).toReal ≤ (P.toMeasure (rvEvent Y s ∪ F)).toReal :=
  sorry

/-- Mass comparison behind Exercise 8.8.8: if `X` and `Y` agree off the event `F`, then the mass
`P[X = s]` exceeds the mass `P[Y = s]` by at most `P[F]`, i.e.
`|P[X = s] − P[Y = s]| ≤ P[F]`. Summing over the finite value set `S` gives `Δ[X; Y] ≤ P[F]`. -/
theorem abs_toMeasure_rvEvent_sub_le [MeasurableSpace Ω] [Fintype Ω] [DecidableEq S] (P : PMF Ω)
    (X Y : Ω → S) (F : Set Ω) (h : ∀ ω, ω ∉ F → X ω = Y ω) (s : S) :
    |(P.toMeasure (rvEvent X s)).toReal - (P.toMeasure (rvEvent Y s)).toReal|
      ≤ (P.toMeasure F).toReal :=
  sorry

/-- Exercise 8.8.8 (EXERCISE 8.65): for random variables `X` and `Y` on a finite sample space with
law `P : PMF Ω` and values in a finite set `S`, if `X ω = Y ω` for all `ω ∉ F`, then the statistical
distance satisfies `Δ[X; Y] ≤ P[F]`, i.e.
`(P.map X).statisticalDistance (P.map Y) ≤ (P.toMeasure F).toReal`, where `P.toMeasure F` is the
`PMF` measure of the event `F` read as a real number. -/
theorem statisticalDistance_map_le_of_eq_of_notMem [MeasurableSpace Ω] [MeasurableSpace S]
    [Fintype Ω] [Fintype S] [MeasurableSingletonClass S] (P : PMF Ω) (X Y : Ω → S) (F : Set Ω)
    (h : ∀ ω, ω ∉ F → X ω = Y ω) :
    (P.map X).statisticalDistance (P.map Y) ≤ (P.toMeasure F).toReal :=
  sorry

end PMF

end ProbabilityTheory
