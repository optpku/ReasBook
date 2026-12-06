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

/-- Both exact order algorithms take the complete factorization as input; the max1 convention covers p=2. -/
theorem order_computation_two_actual_programs :
    ∃ A B : ANTLocal.IntRAM.Program, ∃ C d K : ℕ, 0 < C ∧ 0 < K ∧
      ∀ (p : ℕ) [Fact p.Prime] (f : List (ℕ × ℕ)), sourcePrimeFactorization p f →
      ∀ α : (ZMod p)ˣ,
      ANTLocal.IntRAM.ComputesWithin A
        ([(p : ℤ),((α : ZMod p).val : ℤ)] ++ sourceFactorizationEncoding f)
        [(orderOf α : ℤ)] (K * max 1 f.length * (p.size + 1)^3) C d ∧
      ANTLocal.IntRAM.ComputesWithin B
        ([(p : ℤ),((α : ZMod p).val : ℤ)] ++ sourceFactorizationEncoding f)
        [(orderOf α : ℤ)] (K * max 1 f.length.size * (p.size + 1)^3) C d := by sorry

/-- The balanced method also gives the source expected-time generator construction. -/
theorem generator_from_factorization_actual_program :
    ∃ program : ANTLocal.RandomIntRAM.Program, ∃ C d K : ℕ, 0 < C ∧ 0 < K ∧
      ∀ (p : ℕ) [Fact p.Prime] (f : List (ℕ × ℕ)), sourcePrimeFactorization p f →
      ANTLocal.RandomIntRAM.ExpectedWithin program
        ([(p : ℤ)] ++ sourceFactorizationEncoding f)
        (fun out => ∃ γ : (ZMod p)ˣ, orderOf γ = p - 1 ∧ out = [((γ : ZMod p).val : ℤ)])
        (K * max 1 f.length.size * (p.size + 1)^3 : ℝ≥0∞) C d := by sorry

end AntStatements.Ch11
