/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Exercise_8_12_3_ProbabilityLaw

/-!
# Exercise 8.12.3: the geometric distribution from its tail

A random variable `X` with positive integer values whose tail probabilities satisfy
`P[X ≥ i] = q ^ (i - 1)` for every `i ≥ 1` and a real parameter `0 ≤ q ≤ 1` is geometric with
success probability `p = 1 - q`, i.e. `P[X = k] = q ^ (k - 1) * (1 - q)` for every `k ≥ 1`.

The law of `X` is the reusable owner `geometricLawOnOfTail q` of
`Ch8/Exercise_8_12_3_ProbabilityLaw.lean`, the `ℕ+`-indexed geometric law with success probability
`1 - q`; its atom mass at `k : ℕ+` is `q ^ (k - 1) - q ^ k = q ^ (k - 1) * (1 - q)`. The source's
fact `P[X ≥ i]` is the real mass `P.real (tailEvent X i)` of the tail event `{ω | i ≤ X ω}`.
-/

open MeasureTheory ProbabilityTheory

open scoped ENNReal

@[expose] public section

namespace ProbabilityTheory

universe u

/-- Exercise 8.12.3 (1): if `X` takes positive integer values, `q : unitInterval`, and the tail
probabilities satisfy `P[X ≥ i] = q ^ (i - 1)` for every `i ≥ 1`, then `X` has a geometric
distribution with success probability `p = 1 - q`. -/
theorem exercise_8_12_3 {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → ℕ+) (hX : AEMeasurable X P) (q : unitInterval)
    (hTail : ∀ i : ℕ+, P.real (tailEvent X i) = (q : ℝ) ^ ((i : ℕ) - 1)) :
    (q : ℝ) < 1 ∧ HasLaw X (geometricLawOnOfTail q) P := sorry

/-- Exercise 8.12.3 (2): mass form of the law in part (1); under the same hypotheses on `X`, `q`,
and the tail probabilities, `P[X = k] = q ^ (k - 1) - q ^ k`, i.e. the source formula
`P[X = k] = q ^ (k - 1) * (1 - q)`, for every `k ≥ 1`. -/
theorem exercise_8_12_3_apply {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (X : Ω → ℕ+) (hX : AEMeasurable X P) (q : unitInterval)
    (hTail : ∀ i : ℕ+, P.real (tailEvent X i) = (q : ℝ) ^ ((i : ℕ) - 1)) (k : ℕ+) :
    P {ω | X ω = k} = ENNReal.ofReal ((q : ℝ) ^ ((k : ℕ) - 1) - (q : ℝ) ^ (k : ℕ)) := sorry

end ProbabilityTheory

/-
Canonical reuse of mathlib's geometric law `geometricMeasure` with success probability `p` on `ℕ`,
whose singleton mass is `(1 - p) ^ n * p`; after the shift to `ℕ+` this is `q ^ (k - 1) * (1 - q)`,
the mass formula of Exercise 8.12.3 (2), together with the tail characterization of the law.
-/
#check @ProbabilityTheory.geometricMeasure
#check @ProbabilityTheory.geometricMeasure_singleton
#check @ProbabilityTheory.geometricLawOnOfTail
#check @ProbabilityTheory.hasLaw_geometricLawOnOfTail_iff
#check @ProbabilityTheory.geometricLawOnOfTail_apply
#check @ProbabilityTheory.tailEvent
