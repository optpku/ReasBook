/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.SourceProbabilityImports
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch9.SourceExecutionModels
public import Mathlib.Probability.Distributions.Geometric
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ENNReal Topology
namespace AntStatements.Ch9
attribute [local instance] Classical.propDecidable

/-- A trial count is one plus the number of initial tails in an actual fair first-hit experiment. -/
theorem fair_coin_until_heads :
    (∀ n : ℕ, 1 ≤ n → sourceFairCoinTrials.toMeasure.real {k | n ≤ k + 1} =
      (2 : ℝ) ^ (-(n - 1 : ℕ) : ℤ)) ∧
    Tendsto (fun n : ℕ => sourceFairCoinTrials.toMeasure.real {k | n + 1 ≤ k + 1}) atTop (nhds 0) ∧
    sourceFairCoinTrials.toMeasure {k | ∃ n, k + 1 = n} = 1 ∧
    (∀ n : ℕ, 0 < sourceFairCoinTrials.toMeasure.real {k | n < k + 1}) := by sorry

end AntStatements.Ch9

@[expose] public section
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology
namespace AntStatements.Ch9

/-- In the actual independent fair-coin trace, the first-head waiting time is
finite almost surely, with positive probability of exceeding each fixed bound. -/
theorem fair_coin_trace_first_head {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (bit : ℕ → Ω → Bool)
    (hlaw : ∀ i, HasLaw (bit i) (PMF.uniformOfFintype Bool).toMeasure μ)
    (hind : iIndepFun bit μ) :
    μ {ω | ∃ i, bit i ω = true} = 1 ∧
    (∀ n : ℕ, μ {ω | ∀ i < n, bit i ω = false} = (2 : ℝ≥0∞)^(-(n : ℤ))) ∧
    (∀ n : ℕ, 0 < μ {ω | ∀ i < n, bit i ω = false}) := by sorry

end AntStatements.Ch9
