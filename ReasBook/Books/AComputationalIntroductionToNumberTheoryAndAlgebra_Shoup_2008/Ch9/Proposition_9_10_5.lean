/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch9.SourceRandomFactored
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
namespace AntStatements.Ch9
attribute [local instance] Classical.propDecidable

/-- A genuine trial trace records its semantic RS/threshold result and its actual instruction count.
The kernel permits run-time variation among traces with the same semantic result. -/
def sourceRFNCostTrial (m : ℕ) [NeZero m]
    (cost : SourceRSPath m × Fin m → PMF ℕ) : PMF ((SourceRSPath m × Fin m) × ℕ) :=
  (sourceRFNTrialLaw m).bind fun o => (cost o).map (fun z => (o,z))

/-- For iid full trial traces the total running time is the sum of actual trial costs up to acceptance. -/
theorem rfn_expected_runtime_identity {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (m : ℕ) [NeZero m] (hm : 2 ≤ m)
    (cost : SourceRSPath m × Fin m → PMF ℕ)
    (draw : ℕ → Ω → ((SourceRSPath m × Fin m) × ℕ))
    (hlaw : ∀ i, HasLaw (draw i) (sourceRFNCostTrial m cost).toMeasure μ)
    (hind : iIndepFun draw μ) :
    let A := {o : (SourceRSPath m × Fin m) × ℕ | o.1 ∈ sourceRFNAccept m}
    (∫⁻ ω, (sourceRejectionCost draw A Prod.snd ω : ℝ≥0∞) ∂μ) =
      (∫⁻ o, (o.2 : ℝ≥0∞) ∂(sourceRFNCostTrial m cost).toMeasure) /
        ENNReal.ofReal (sourceGFactor m) := by sorry
end AntStatements.Ch9
