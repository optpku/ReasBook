/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.RandomIntRAM
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch11.SourceDiscreteLog
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.SourceProbabilityImports
public import Mathlib.RingTheory.ZMod.UnitsCyclic
public import Mathlib.Data.Nat.Factorization.Basic
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ENNReal Topology
namespace AntStatements.Ch11
attribute [local instance] Classical.propDecidable

/-- Uniform powering/rejection yields an element of order q with a genuine expected polynomial-time implementation. -/
theorem find_prime_order_element_actual_program :
    ∃ program : ANTLocal.RandomIntRAM.Program, ∃ C d K : ℕ, 0 < C ∧ 0 < K ∧
      ∀ (p q : ℕ) [Fact p.Prime], q.Prime → q ∣ p - 1 →
      ANTLocal.RandomIntRAM.ExpectedWithin program [(p : ℤ),(q : ℤ)]
        (fun out => ∃ a : (ZMod p)ˣ, orderOf a = q ∧ out = [((a : ZMod p).val : ℤ)])
        (K * (p.size + 1)^3 : ℝ≥0∞) C d := by sorry

end AntStatements.Ch11
