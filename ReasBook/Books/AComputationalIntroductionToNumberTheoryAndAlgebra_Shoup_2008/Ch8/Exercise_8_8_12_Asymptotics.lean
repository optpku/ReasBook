/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Exercise_8_8_12_Experiments
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Definition_8_8_1_StatisticalDistance
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Finset.Sigma

/-!
# Asymptotic statistical distances between the two-stage experiments

Reusable core of Exercise 8.8.12. The experiments `PMF.firstExperiment`, `PMF.secondExperiment`, and
`PMF.thirdExperiment` are laws on the infinite type `ℕ × ℕ` whose support is finite, so the
`Fintype`-indexed statistical distance `PMF.statisticalDistance` of Definition 8.8.1 is specialized
here to a finite index set `s` containing the joint support: `PMF.statisticalDistanceOn`.

With this reading of `Δ`, the asymptotic results as `m → ∞` are

* `Δ[(X₁, Y₁); (X₂, Y₂)] = O(1/m)`;
* `Δ[(X₂, Y₂); (X₃, Y₃)] = O(log m / m)`;

and hence, by the triangle inequality, `Δ[(X₁, Y₁); (X₃, Y₃)] = O(log m / m)`. The first two bounds
are the source's computed estimates; the third is the exercise's conclusion.
-/

open Filter Asymptotics

public section

universe u

namespace ProbabilityTheory

namespace PMF

/-- Statistical distance of two laws `p q : PMF S` computed on a finite set `s : Finset S`,
`2⁻¹ * ∑ x ∈ s, |p x - q x|`, with the point masses read in `ℝ`. For `s` containing the supports of
both laws this is `Δ` of Definition 8.8.1; it is stated on a general finite index set `s` because
the two-stage experiments of Exercise 8.8.12 live on the infinite type `ℕ × ℕ`. -/
noncomputable def statisticalDistanceOn {S : Type u} (p q : PMF S) (s : Finset S) : ℝ :=
  2⁻¹ * ∑ x ∈ s, |(p x).toReal - (q x).toReal|

/-- Agreeing on a finite set `s` containing the supports of `p` and `q`, the finite-sum
statistical distance is the `Fintype`-indexed `PMF.statisticalDistance` of Definition 8.8.1. -/
theorem statisticalDistanceOn_eq_statisticalDistance {S : Type u} [Fintype S] (p q : PMF S) :
    PMF.statisticalDistanceOn p q Finset.univ = PMF.statisticalDistance p q :=
  sorry

/-- Triangle inequality for the finite-sum statistical distance on a common finite index set. -/
theorem statisticalDistanceOn_triangle {S : Type u} (p q r : PMF S) (s : Finset S) :
    PMF.statisticalDistanceOn p r s ≤
      PMF.statisticalDistanceOn p q s + PMF.statisticalDistanceOn q r s :=
  sorry

/-- Nonnegativity of the finite-sum statistical distance. -/
theorem statisticalDistanceOn_nonneg {S : Type u} (p q : PMF S) (s : Finset S) :
    0 ≤ PMF.statisticalDistanceOn p q s :=
  sorry

/-- Natural finite index set for the laws of the two-stage experiments up to `m`: the first
coordinates range over `{1, …, m}` and the second coordinates over `{1, …, m}`, which contains the
joint range `PMF.twoStageSupport a c m` of every experiment with first-stage range `{a, …, m}`. -/
def experimentSupport (m : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.Icc 1 m) ×ˢ Finset.Icc 1 m

/-- For `m ≥ 2`, `Δ[(X₁, Y₁); (X₂, Y₂)] = O(1/m)`, the first estimate of the exercise, computed on
the joint support `PMF.experimentSupport m`; the value is `0` for `m < 2`, outside the source's
parameter range. -/
theorem firstSecondExperiment_isBigO :
    (fun m : ℕ ↦ if hm : 2 ≤ m then
        PMF.statisticalDistanceOn
          (PMF.firstExperiment m (Nat.zero_lt_one.trans_le (le_trans (by decide) hm)))
          (PMF.secondExperiment m hm) (PMF.experimentSupport m) else 0) =O[atTop]
      (fun m : ℕ ↦ ((m : ℝ))⁻¹) :=
  sorry

/-- For `m ≥ 2`, `Δ[(X₂, Y₂); (X₃, Y₃)] = O(log m / m)`, the second estimate of the exercise,
computed on the joint support `PMF.experimentSupport m`; the value is `0` for `m < 2`. -/
theorem secondThirdExperiment_isBigO :
    (fun m : ℕ ↦ if hm : 2 ≤ m then
        PMF.statisticalDistanceOn (PMF.secondExperiment m hm) (PMF.thirdExperiment m hm)
          (PMF.experimentSupport m) else 0) =O[atTop] (fun m : ℕ ↦ Real.log m / (m : ℝ)) :=
  sorry

/-- For `m ≥ 2`, `Δ[(X₁, Y₁); (X₃, Y₃)] = O(log m / m)`: the exercise's conclusion, obtained from
the two preceding estimates together with the triangle inequality; the value is `0` for `m < 2`. -/
theorem firstThirdExperiment_isBigO :
    (fun m : ℕ ↦ if hm : 2 ≤ m then
        PMF.statisticalDistanceOn
          (PMF.firstExperiment m (Nat.zero_lt_one.trans_le (le_trans (by decide) hm)))
          (PMF.thirdExperiment m hm) (PMF.experimentSupport m) else 0) =O[atTop]
      (fun m : ℕ ↦ Real.log m / (m : ℝ)) :=
  sorry

/-- For `m ≥ 2`, the triangle inequality for the statistical distance with the second experiment as
midpoint: `Δ[X₁, Y₁; X₃, Y₃] ≤ Δ[X₁, Y₁; X₂, Y₂] + Δ[X₂, Y₂; X₃, Y₃]`, at fixed `m ≥ 2`. -/
theorem firstThirdExperiment_le_midpoint (m : ℕ) (hm : 2 ≤ m) (h1 : 1 ≤ m) :
    PMF.statisticalDistanceOn (PMF.firstExperiment m h1) (PMF.thirdExperiment m hm)
        (PMF.experimentSupport m) ≤
      PMF.statisticalDistanceOn (PMF.firstExperiment m h1) (PMF.secondExperiment m hm)
          (PMF.experimentSupport m) +
        PMF.statisticalDistanceOn (PMF.secondExperiment m hm) (PMF.thirdExperiment m hm)
          (PMF.experimentSupport m) :=
  sorry

end PMF

end ProbabilityTheory
