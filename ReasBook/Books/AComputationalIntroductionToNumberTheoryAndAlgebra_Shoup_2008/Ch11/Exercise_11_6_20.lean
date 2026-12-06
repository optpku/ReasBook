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

/-- Small-order projection gives a deterministic distinguisher with genuine polynomial(t+len p) execution time. -/
theorem small_prime_order_ddh_actual_program :
    ∃ program : ANTLocal.IntRAM.Program, ∃ C d K e : ℕ, 0 < C ∧ 0 < K ∧
      ∀ (p q : ℕ) [Fact p.Prime] [NeZero q], 2 ≤ q →
      ∀ γ : (ZMod p)ˣ, orderOf γ = q →
      (∀ Γ, Γ ∈ sourceRandomTripleSet p q γ →
        ∃ b : Bool, ANTLocal.IntRAM.ComputesWithin program (sourceDDHInput p q γ Γ)
          [if b then 1 else 0] (K * (q.minFac + p.size + 1)^e) C d) ∧
      1 / (q.minFac : ℝ) ≤
        sourceDDHAdvantage (program.map ANTLocal.RandomIntRAM.Instr.deterministic) p q γ := by sorry

end AntStatements.Ch11
