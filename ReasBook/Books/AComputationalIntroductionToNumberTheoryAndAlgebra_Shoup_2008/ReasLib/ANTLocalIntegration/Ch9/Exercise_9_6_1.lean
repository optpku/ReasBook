/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch9.SourceRandomPrime

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace AntStatements.Ch9

def sourceBiasedRPTrial (p : PMF ℕ) (test : SourcePrimalityTest) : PMF (ℕ × Bool) :=
  p.bind (fun n => (sourcePrimalityVerdict test n).map (fun b => (n,b)))

/-- Candidate bias below half the prime density controls actual rejection
counts and the conditional output distance. Epsilon zero is the deterministic
case, which has the sharper O(delta*ell) bound. -/
theorem biasedRP_rounds_and_distance :
    ∃ C : ℝ, 0 < C ∧ ∀ (m : ℕ) (hm : 2 ≤ m) (p : PMF ℕ),
      (∀ n ∈ p.support, 2 ≤ n ∧ n ≤ m) →
      ∀ (test : SourcePrimalityTest) (ε : ℝ), 0 ≤ ε → sourceFalsePositiveBound test ε →
      let δ := sourceDiscreteStatisticalDistance p
        (PMF.uniformOfFinset (Finset.Icc 2 m) (by sorry))
      2 * δ < sourcePrimeCounting m / ((m : ℝ) - 1) →
      let trial := sourceBiasedRPTrial p test
      let accept := {o : ℕ × Bool | o.2 = true}
      ∃ hp : 0 < trial.toMeasure accept,
        let law := sourceRejectionLaw trial accept hp
        (∫⁻ o, (o.1 : ℝ≥0∞) ∂law.toMeasure) ≤ ENNReal.ofReal (C * m.size) ∧
        sourceDiscreteStatisticalDistance (law.map (fun o => o.2.1))
          (PMF.uniformOfFinset ((Finset.Icc 2 m).filter Nat.Prime) (by sorry)) ≤
          C * (δ + ε) * m.size := by sorry

end AntStatements.Ch9
