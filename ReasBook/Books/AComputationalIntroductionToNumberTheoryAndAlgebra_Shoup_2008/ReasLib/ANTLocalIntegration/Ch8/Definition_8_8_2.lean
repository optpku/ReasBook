/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Definition_8_8_1_StatisticalDistance
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Definition_8_8_1
public import Mathlib.Probability.ProbabilityMassFunction.Basic

/-!
# Definition 8.8.2: statistical distance of two random variables

Let `X` and `Y` be random variables which both take values in a finite set `S`. The book defines
the *statistical distance* between `X` and `Y` as
`Δ[X; Y] := 2⁻¹ * ∑_{s ∈ S} |P[X = s] - P[Y = s]|`.

The quantity depends only on the laws of `X` and `Y`, so the reusable data owner is
`PMF.statisticalDistance` on laws, defined in `Ch8.Definition_8_8_1_StatisticalDistance` and
recorded with its law-level formula and its Theorem 8.30 companions in `Ch8.Definition_8_8_1`.
The declaration below is the thin source-facing bridge: given a sample space `Ω` with law `p` and
random variables `X Y : Ω → S`, the book formula holds for the point masses of the pushed-forward
laws `p.map X` and `p.map Y`. No new owner, instance, or notation is introduced.
-/

open MeasureTheory ProbabilityTheory ENNReal

public section

universe u

namespace ProbabilityTheory

namespace PMF

variable {S Ω : Type u}

/-- Definition 8.8.2: for random variables `X, Y : Ω → S` taking values in a finite set `S`,
under a law `p : PMF Ω` on the sample space, the statistical distance `Δ[X; Y]` is the statistical
distance of the pushed-forward laws `p.map X` and `p.map Y`, so that `P[X = s]` is read as
`(p.map X) s` and `P[Y = s]` as `(p.map Y) s`. -/
noncomputable def statisticalDistanceOfRandomVariables [Fintype S] (p : PMF Ω) (X Y : Ω → S) : ℝ :=
  (p.map X).statisticalDistance (p.map Y)

/-- Defining formula for `PMF.statisticalDistanceOfRandomVariables`: it is one half of the finite
sum of the absolute deviations of the point masses of the laws of `X` and `Y`,
`2⁻¹ * ∑ s, |P[X = s] - P[Y = s]|`. -/
theorem statisticalDistanceOfRandomVariables_def [Fintype S] (p : PMF Ω) (X Y : Ω → S) :
    p.statisticalDistanceOfRandomVariables X Y =
      2⁻¹ * ∑ s, |((p.map X) s).toReal - ((p.map Y) s).toReal| :=
  PMF.statisticalDistance_map p X Y

end PMF

end ProbabilityTheory

/-!
Reuse index for Definition 8.8.2: the canonical owner and its companions.
-/
#check @PMF.statisticalDistance
#check @PMF.statisticalDistance_def
#check @PMF.statisticalDistance_map
#check @PMF.statisticalDistance_nonneg
#check @PMF.statisticalDistance_le_one
#check @PMF.statisticalDistance_self
#check @PMF.statisticalDistance_comm
#check @PMF.statisticalDistance_triangle
