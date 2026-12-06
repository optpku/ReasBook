/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch11.SourceDiscreteLog
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch11.SourceDLProgramContracts
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ENNReal Topology
namespace AntStatements.Ch11
attribute [local instance] Classical.propDecidable

/-- Rerandomization and Chernoff amplification turn a1/1000 average gap into999/1000 worst-case correctness.
The given program is inlined; no free answer or free timing oracle is introduced. -/
theorem decisional_dh_worst_case_actual_program (A : ANTLocal.RandomIntRAM.Program)
    (hA : SourceDDHPolynomialTime A) :
    ∃ program : ANTLocal.RandomIntRAM.Program, ∃ C d K e : ℕ, 0 < C ∧ 0 < K ∧
      ∀ (p q : ℕ) [Fact p.Prime] [Fact q.Prime] (γ : (ZMod p)ˣ), orderOf γ = q →
      1 / 1000 ≤ sourceDDHAdvantage A p q γ →
      ∀ Γ, Γ ∈ sourceRandomTripleSet p q γ →
      ANTLocal.RandomIntRAM.MonteCarloWithin program (sourceDDHInput p q γ Γ)
        (fun out => out = [if Γ ∈ sourceDDHSet p q γ then 1 else 0])
        (999 / 1000) (K * (p.size + 1)^e : ℝ≥0∞) C d := by sorry

end AntStatements.Ch11
