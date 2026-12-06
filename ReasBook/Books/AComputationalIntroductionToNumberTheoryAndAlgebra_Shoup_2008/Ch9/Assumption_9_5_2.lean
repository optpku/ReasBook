/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch9.SourceRPTrialRuntime

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace AntStatements.Ch9

/-- Conditional acceptance on composites is at most epsilon, while primes are
accepted with probability one. Their total mixture gives the prime-density
lower bound on first-iteration acceptance. -/
theorem rp_first_iteration_prime_density (m : ℕ) (hm : 2 ≤ m) (test : SourcePrimalityTest)
    (ε : ℝ) (hε : 0 ≤ ε) (htest : sourceFalsePositiveBound test ε) :
    let p := sourcePrimeTrial (Finset.Icc 2 m) (by sorry) test
    let H := {o : ℕ × Bool | o.2 = true}
    let C := {o : ℕ × Bool | ¬ o.1.Prime}
    p.toMeasure.real (H ∩ C) / p.toMeasure.real C ≤ ε ∧
    p.toMeasure.real (H ∩ Cᶜ) / p.toMeasure.real Cᶜ = 1 ∧
    p.toMeasure H =
      p.toMeasure (H ∩ C) / p.toMeasure C * p.toMeasure C +
      p.toMeasure (H ∩ Cᶜ) / p.toMeasure Cᶜ * p.toMeasure Cᶜ ∧
    (sourcePrimeCounting m : ℝ≥0∞) / (m - 1 : ℝ≥0∞) ≤ p.toMeasure H := by sorry

alias rp_first_iteration_actual_time := rp_actual_first_iteration
end AntStatements.Ch9
