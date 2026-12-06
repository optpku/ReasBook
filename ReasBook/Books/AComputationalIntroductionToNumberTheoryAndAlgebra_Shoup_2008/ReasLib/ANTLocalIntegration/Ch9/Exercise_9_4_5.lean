/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch9.SourceShortRN

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace AntStatements.Ch9

/-- The source's short-circuit RN trial consumes its actual random bits until
early rejection or ell bits. Repeating independent such trials has uniform output,
and the expected number of executed bit instructions lies in [ell,ell+4]. -/
theorem short_circuit_RN_bit_cost_and_uniform_output {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSpace (Option ℕ × ℕ)] [MeasurableSingletonClass (Option ℕ × ℕ)]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (m : ℕ) (hm : 0 < m)
    (draw : ℕ → Ω → Option ℕ × ℕ)
    (hlaw : ∀ i, HasLaw (draw i)
      (sourceShortRNTrial m (sourceRNWidth m) 0).toMeasure μ)
    (hind : iIndepFun draw μ) :
    let A := {o : Option ℕ × ℕ | o.1.isSome}
    let K := sourceRejectionCost draw A Prod.snd
    let Y := fun ω => (draw (sourceFirstAccept draw A ω) ω).1.getD 0
    μ {ω | ∃ i, (draw i ω).1.isSome} = 1 ∧
    (sourceRNWidth m : ℝ≥0∞) ≤ (∫⁻ ω, (K ω : ℝ≥0∞) ∂μ) ∧
    (∫⁻ ω, (K ω : ℝ≥0∞) ∂μ) ≤ sourceRNWidth m + 4 ∧
    (∀ y : ℕ, y < m → μ {ω | Y ω = y} = (m : ℝ≥0∞)⁻¹) ∧
    ((∃ ell, m = 2 ^ ell) →
      (∫⁻ ω, (K ω : ℝ≥0∞) ∂μ) = sourceRNWidth m) := by sorry

end AntStatements.Ch9
