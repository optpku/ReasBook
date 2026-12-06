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

/-- Pohlig-Hellman computes the local logs and reconstructs the full log by CRT in the stated actual time. -/
theorem pohlig_hellman_actual_program :
    ∃ program : ANTLocal.IntRAM.Program, ∃ C d K e : ℕ, 0 < C ∧ 0 < K ∧
      ∀ (p : ℕ) [Fact p.Prime] (f : List (ℕ × ℕ)), sourcePrimeFactorization p f →
      ∀ γ α : (ZMod p)ˣ, orderOf γ = p - 1 →
      ∃ x : ℕ, x < p - 1 ∧ γ ^ x = α ∧
      (∀ a ∈ f, ∃ xLocal : ℕ, xLocal < a.1 ^ a.2 ∧
        (γ ^ ((p - 1) / (a.1 ^ a.2))) ^ xLocal = α ^ ((p - 1) / (a.1 ^ a.2)) ∧
        Nat.ModEq (a.1 ^ a.2) x xLocal) ∧
      ANTLocal.IntRAM.ComputesWithin program
        ([(p : ℤ),((γ : ZMod p).val : ℤ),((α : ZMod p).val : ℤ)] ++ sourceFactorizationEncoding f)
        [(x : ℤ)]
        (K * Real.sqrt (max 1 ((f.map Prod.fst).foldr max 0)) * (p.size + 1)^e) C d := by sorry

end AntStatements.Ch11
