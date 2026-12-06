/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.RandomIntRAM
public import Mathlib.Data.Nat.Prime.Basic
@[expose] public section
open scoped ENNReal
namespace AntStatements.Ch8
/-- The actual finite random RAM two-squares construction is zero-error and takes expected cubic bit length. -/
theorem randomized_two_squares_actual_program :
    ∃ program : ANTLocal.RandomIntRAM.Program, ∃ C d K : ℕ, 0 < C ∧ 0 < K ∧
      ∀ p : ℕ, p.Prime → p % 4 = 1 →
      ANTLocal.RandomIntRAM.ExpectedWithin program [(p : ℤ)]
        (fun out => ∃ a b : ℕ, p = a ^ 2 + b ^ 2 ∧ out = [(a : ℤ),(b : ℤ)])
        (K * p.size ^ 3 : ℝ≥0∞) C d := by sorry
end AntStatements.Ch8
