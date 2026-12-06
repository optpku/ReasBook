/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.RandomIntRAM
public import Mathlib.Data.Nat.Prime.Defs
/-! Adleman–Huang Las Vegas primality test, §21.3 Notes, PDF p. 579.
The claim concerns integer primality with independent fair random bits. -/
@[expose] public section
namespace ProbabilisticAlgorithm
open scoped ENNReal
theorem adlemanHuangLasVegas :
    ∃ (program : ANTLocal.RandomIntRAM.Program) (C d K D : ℕ), 0 < C ∧
      ∀ n : ℕ, 1 < n →
        ANTLocal.RandomIntRAM.ExpectedWithin program [(n : ℤ)]
          (fun out ↦ out = [if n.Prime then 1 else 0])
          ((C : ℝ≥0∞) * (Nat.size n : ℝ≥0∞) ^ d) K D := by sorry
end ProbabilisticAlgorithm
