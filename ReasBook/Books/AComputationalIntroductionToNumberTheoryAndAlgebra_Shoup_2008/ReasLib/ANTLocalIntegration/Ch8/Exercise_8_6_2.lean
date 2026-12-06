/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.SourceProbabilityImports
public import Mathlib.Algebra.Field.ZMod

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Definition_8_6_1_Setup
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Definition_8_6_2_MaxLoad
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Theorem_8_6_3
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Theorem_8_6_5
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Probability.Independence.Basic

/-!
# `Exercise 8.6.2`: mutual independence sharpens the upper bound on `E[M]`

The located source passage is the discussion attached to `Exercise 8.6.2`, immediately before
source `Theorem 8.29`. It observes that mutual independence is essential for the collision lower
bound of source `Theorem 8.28` (project `Theorem 8.6.4`, owned in `Ch8/Theorem_8_6_4.lean`), and
that under mutual independence one obtains a sharper upper bound on `E[M]` than the
pairwise-independent bound of source `Theorem 8.27` (project `Theorem 8.6.3`). The only explicit
inequality in the passage is the `m = n` specialization `E[M] ≤ Real.sqrt (2 * n)` of the
pairwise bound; it is stated below as a thin bridge to `Setup.expectedMaxBin_le_sqrt`. The
mutual-independence owners `Setup.collisionProbability_ge` and
`Setup.expectedMaxLoad_asymptotic_le` are cited by name in the docstrings rather than re-owned
here; `Ch8.Theorem_8_6_4` is not imported because its own upstream foundation module
`Ch8.Theorem_8_6_4_CollisionBound` currently fails to elaborate (unrelated pre-existing syntax
error at line 90), and this item needs no declaration from it.
-/

open MeasureTheory
noncomputable section

public section

/-! `Exercise 8.6.2`. The pairwise-independent bound `E[M] ≤ Real.sqrt (n^2 / m + n)` of source
`Theorem 8.27`, owned by project `Theorem 8.6.3`. -/
#check BallsAndBins.Setup.expectedMaxBin_le_sqrt

/-! `Exercise 8.6.2`. The sharper mutual-independence upper bound on `E[M]` of source
`Theorem 8.29` under `m = n`, owned by project `Theorem 8.6.5`. The mutual-independence collision
lower bound of source `Theorem 8.28` is owned by `Setup.collisionProbability_ge` in
`Ch8/Theorem_8_6_4.lean`. -/
#check BallsAndBins.expectedMaxLoad_asymptotic_le

/-! `Exercise 8.6.2`. Mutual independence is strictly stronger than pairwise independence, so it
supplies the hypothesis of the pairwise bound of source `Theorem 8.27`. -/
#check @ProbabilityTheory.iIndepFun.indepFun

universe u

namespace BallsAndBins

variable {Ω : Type u} [MeasurableSpace Ω]

namespace Setup

/-- `Exercise 8.6.2 (1)`. At `m = n`, the pairwise-independent bound of source `Theorem 8.27`
(project `Theorem 8.6.3`, `Setup.expectedMaxBin_le_sqrt`) reads `E[M] ≤ Real.sqrt (2 * n)`, as
quoted in the passage. Here `n = |I|`, `m = |S|`, `n = m` is `hsame`, `E[M] = ∫ ω, (M ω : ℝ) ∂P`
with `M = maxBin`; `hpos` lets `n ^ 2 / n` be rewritten as `n`. The measurability, uniformity and
pairwise-independence hypotheses are those of the pairwise bound. -/
theorem expectedMaxBin_le_sqrt_two_mul (B : Setup Ω) (hmeas : ∀ i, Measurable (B.X i))
    (hUnif : B.IsUniform) (hPair : B.IsPairwiseIndependent) [MeasurableSingletonClass B.S]
    (hsame : Fintype.card B.I = Fintype.card B.S) (hpos : 0 < Fintype.card B.I) :
    (∫ ω, (B.maxBin ω : ℝ) ∂B.P) ≤
      Real.sqrt (2 * (Fintype.card B.I : ℝ)) := sorry

/-- `Exercise 8.6.2 (2)`. The hypothesis that `{X i}_{i ∈ I}` is mutually independent, i.e.
`ProbabilityTheory.iIndepFun (fun i : B.I ↦ B.X i) B.P`, implies the pairwise independence
`B.IsPairwiseIndependent` used in source `Theorem 8.27` (project `Theorem 8.6.3`). Thus mutual
independence supplies the pairwise hypothesis of `Setup.expectedMaxBin_le_sqrt`, letting
mutually independent families use that bound. -/
theorem isPairwiseIndependent_of_iIndepFun (B : Setup Ω)
    (hindep : ProbabilityTheory.iIndepFun (fun i : B.I ↦ B.X i) B.P) :
    B.IsPairwiseIndependent := sorry

end Setup

end BallsAndBins

end

public section
noncomputable section
open MeasureTheory ProbabilityTheory
namespace AntStatements.Ch8
/-- Pairwise independent uniform coordinates may collide with probability only1/p even for n=m=p. -/
theorem pairwise_collision_counterexample (p : ℕ) [Fact p.Prime] :
    let μ := (PMF.uniformOfFintype (ZMod p × ZMod p)).toMeasure
    let X := fun i : ZMod p => fun o : ZMod p × ZMod p => o.1 * i + o.2
    (∀ i t, μ.real {o | X i o = t} = 1 / p) ∧
    (∀ i j, i ≠ j → IndepFun (X i) (X j) μ) ∧
    μ.real {o | ¬ Function.Injective (fun i => X i o)} = 1 / p := by sorry
end AntStatements.Ch8
