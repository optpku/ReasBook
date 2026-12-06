/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch9.SourceRandomFactored
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch9.Assumption_9_10_3

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
namespace AntStatements.Ch9

/-- The first phase retains precisely the primes of the actual RS trace.
The cutoff stops once a partial product exceeds m. In that case no uniform
threshold is consumed. Otherwise use the fresh uniform threshold x. -/
def sourceRFNTrialThreshold {m : ℕ} (o : SourceRSPath m × Fin m) : Option ℕ :=
  if sourceCutoffProduct m (sourceRFNFactors o.1) ≤ m then some (o.2.val + 1) else none

theorem sourceRFNTrialAlgorithm {m : ℕ} (o : SourceRSPath m × Fin m) :
    let ps := sourceRFNFactors o.1
    let y := sourceCutoffProduct m ps
    (∀ p ∈ ps, p.Prime) ∧
    (y ≤ m → y = ps.prod) ∧
    (o ∈ sourceRFNAccept m ↔ ∃ x, sourceRFNTrialThreshold o = some x ∧ x ≤ y) := by sorry

theorem sourceRFNFirstAcceptance {Ω : Type*} [MeasurableSpace Ω] (m : ℕ) [NeZero m]
    (hm : 2 ≤ m) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (draw : ℕ → Ω → SourceRSPath m × Fin m)
    (hlaw : ∀ i, HasLaw (draw i) (sourceRFNTrialLaw m).toMeasure μ)
    (hind : iIndepFun draw μ) :
    let H := sourceRFNAccept m
    let n := sourceFirstAccept draw H
    μ {ω | ∃ i, draw i ω ∈ H} = 1 ∧
    (∀ᵐ ω ∂μ, draw (n ω) ω ∈ H ∧ ∀ i < n ω, draw i ω ∉ H) ∧
    HasLaw (fun ω => sourceRFNFactors (draw (n ω) ω).1) (sourceRFNFinalLaw m).toMeasure μ := by sorry

end AntStatements.Ch9
