/-
Authors: Yankun Wang
-/

module

import Init

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Exercise_8_8_12_Experiments
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Exercise_8_8_12_Asymptotics

/-!
# Exercise 8.8.12 — statistical distances between two-stage experiments

Source (Exercise 8.69 of the book): for a large integer `m`, consider the three two-stage
experiments of `PMF.firstExperiment` (first stage uniform on `{1, …, m}`, second stage uniform on
`{1, …, X₁}`), `PMF.secondExperiment` (first stage uniform on `{2, …, m}`, second stage uniform on
`{1, …, X₂}`), and `PMF.thirdExperiment` (first stage uniform on `{2, …, m}`, second stage uniform
on `{2, …, X₃}`). With `Δ` the statistical distance of `Ch8.Definition_8_8_1`, the exercise shows
`Δ[X₁, Y₁; X₂, Y₂] = O(1/m)` and `Δ[X₂, Y₂; X₃, Y₃] = O(log m / m)`, and concludes
`Δ[X₁, Y₁; X₃, Y₃] = O(log m / m)`.

The asymptotic bounds are the reusable theorems of `Ch8.Exercise_8_8_12_Asymptotics`; the labels
below are the source-facing entries. All experiments require `m ≥ 2`.
-/

open Filter Asymptotics

@[expose] public section

namespace ProbabilityTheory

namespace PMF

/-- Domain-restricted statistical distance `Δ[(X₁, Y₁); (X₂, Y₂)]` of the first and second
experiments: computed on the joint finite support `PMF.experimentSupport m` for `m ≥ 2`, and `0`
for `m < 2`, outside the source's parameter range. -/
noncomputable def firstSecondExperimentDistance (m : ℕ) : ℝ :=
  if hm : 2 ≤ m then
    PMF.statisticalDistanceOn (PMF.firstExperiment m (Nat.one_le_iff_ne_zero.mpr (by omega)))
      (PMF.secondExperiment m hm) (PMF.experimentSupport m)
  else 0

/-- Domain-restricted statistical distance `Δ[(X₂, Y₂); (X₃, Y₃)]` of the second and third
experiments: computed on the joint finite support `PMF.experimentSupport m` for `m ≥ 2`, and `0`
for `m < 2`, outside the source's parameter range. -/
noncomputable def secondThirdExperimentDistance (m : ℕ) : ℝ :=
  if hm : 2 ≤ m then
    PMF.statisticalDistanceOn (PMF.secondExperiment m hm) (PMF.thirdExperiment m hm)
      (PMF.experimentSupport m)
  else 0

/-- Domain-restricted statistical distance `Δ[(X₁, Y₁); (X₃, Y₃)]` of the first and third
experiments: computed on the joint finite support `PMF.experimentSupport m` for `m ≥ 2`, and `0`
for `m < 2`, outside the source's parameter range. -/
noncomputable def firstThirdExperimentDistance (m : ℕ) : ℝ :=
  if hm : 2 ≤ m then
    PMF.statisticalDistanceOn (PMF.firstExperiment m (Nat.one_le_iff_ne_zero.mpr (by omega)))
      (PMF.thirdExperiment m hm) (PMF.experimentSupport m)
  else 0

/-- On the source range `m ≥ 2`, the domain-restricted distance `Δ[(X₁, Y₁); (X₂, Y₂)]` is the
statistical distance of the first and second experiments on `PMF.experimentSupport m`. -/
theorem firstSecondExperimentDistance_eq_of_two_le (m : ℕ) (hm : 2 ≤ m) :
    PMF.firstSecondExperimentDistance m =
      PMF.statisticalDistanceOn (PMF.firstExperiment m (le_trans (by decide) hm))
        (PMF.secondExperiment m hm) (PMF.experimentSupport m) :=
  sorry

/-- On the source range `m ≥ 2`, the domain-restricted distance `Δ[(X₂, Y₂); (X₃, Y₃)]` is the
statistical distance of the second and third experiments on `PMF.experimentSupport m`. -/
theorem secondThirdExperimentDistance_eq_of_two_le (m : ℕ) (hm : 2 ≤ m) :
    PMF.secondThirdExperimentDistance m =
      PMF.statisticalDistanceOn (PMF.secondExperiment m hm) (PMF.thirdExperiment m hm)
        (PMF.experimentSupport m) :=
  sorry

/-- On the source range `m ≥ 2`, the domain-restricted distance `Δ[(X₁, Y₁); (X₃, Y₃)]` is the
statistical distance of the first and third experiments on `PMF.experimentSupport m`. -/
theorem firstThirdExperimentDistance_eq_of_two_le (m : ℕ) (hm : 2 ≤ m) :
    PMF.firstThirdExperimentDistance m =
      PMF.statisticalDistanceOn (PMF.firstExperiment m (le_trans (by decide) hm))
        (PMF.thirdExperiment m hm) (PMF.experimentSupport m) :=
  sorry

/-- Exercise 8.8.12 (1): `Δ[X₁, Y₁; X₂, Y₂] = O(1/m)`. The left side is
`PMF.firstSecondExperimentDistance`, the statistical distance between the first and second
experiments computed on their joint finite support, as `m → ∞` with the source's `m ≥ 2`. This is
the source-facing form of the core estimate `PMF.firstSecondExperiment_isBigO`. -/
theorem firstSecondExperiment_statisticalDistance_isBigO :
    (fun m : ℕ ↦ PMF.firstSecondExperimentDistance m) =O[atTop]
      (fun m : ℕ ↦ ((m : ℝ))⁻¹) :=
  sorry

/-- Exercise 8.8.12 (2): `Δ[X₂, Y₂; X₃, Y₃] = O(log m / m)`. The left side is
`PMF.secondThirdExperimentDistance`, the statistical distance between the second and third
experiments, as `m → ∞` with the source's `m ≥ 2`. This is the source-facing form of the core
estimate `PMF.secondThirdExperiment_isBigO`. -/
theorem secondThirdExperiment_statisticalDistance_isBigO :
    (fun m : ℕ ↦ PMF.secondThirdExperimentDistance m) =O[atTop]
      (fun m : ℕ ↦ Real.log m / (m : ℝ)) :=
  sorry

/-- Exercise 8.8.12 (3): `Δ[X₁, Y₁; X₃, Y₃] = O(log m / m)`, the exercise's conclusion, obtained
from (1) and (2) together with the triangle inequality for `Δ` with the second experiment as
midpoint, owned by the core theorem `PMF.firstThirdExperiment_le_midpoint`. The left side is
`PMF.firstThirdExperimentDistance`, and this is the source-facing form of the core estimate
`PMF.firstThirdExperiment_isBigO`. -/
theorem firstThirdExperiment_statisticalDistance_isBigO :
    (fun m : ℕ ↦ PMF.firstThirdExperimentDistance m) =O[atTop]
      (fun m : ℕ ↦ Real.log m / (m : ℝ)) :=
  sorry

end PMF

end ProbabilityTheory
