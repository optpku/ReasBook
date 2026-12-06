/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.SEDL
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch9.SourceRejectionModels

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

namespace ANTLocal.Ch15.SEDLAnalysis
open ANTLocal.SEDL ANTLocal.SmoothRelations ANTLocal.RandomIntRAM AntStatements.Ch9

/-- Equation (15.3) is a bound for an actual SEDL program, including trial
division and Gaussian elimination. -/
theorem sedl_expectedRunTime_le :
    ∃ code : RandomIntRAM.Program, Implements code := by sorry

/-- Each relation requires a geometric number of attempts with success
probability sigma. Collecting k+1 relations gives the source's linear mean. -/
theorem sedl_expected_attempts {Ω : Type*} [MeasurableSpace Ω] (p q y : ℕ)
    [Fact p.Prime] [Fact q.Prime] [MeasurableSpace (Trial p q)]
    [MeasurableSingletonClass (Trial p q)] (hq : q ∣ p-1) (hq₂ : ¬ q^2 ∣ p-1)
    (γ α : (ZMod p)ˣ) (hγ : orderOf γ=q) (hα : α∈Subgroup.zpowers γ)
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (draw : Fin ((primeBase y).card+1) → ℕ → Ω → Trial p q)
    (hlaw : ∀ i j, HasLaw (draw i j) (trialLaw p q).toMeasure μ)
    (hind : ∀ i, iIndepFun (draw i) μ) :
    let A := {u : Trial p q | Smooth y (candidate γ α u).val.val}
    let L := fun i ω => sourceFirstAccept (draw i) A ω + 1
    let σ := smoothDensity (p-1) y
    (∀ i, μ {ω | ∃ j, draw i j ω ∈ A} = 1) ∧
    (∀ i, (∫⁻ ω, (L i ω : ℝ≥0∞) ∂μ) = σ⁻¹) ∧
    (∫⁻ ω, (∑ i, (L i ω : ℝ≥0∞)) ∂μ) = ((primeBase y).card+1 : ℝ≥0∞) * σ⁻¹ := by sorry

end ANTLocal.Ch15.SEDLAnalysis
