/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch21.Notation_21_4_1_JacobiSumTime
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch21.Definition_21_2_1_PolynomialBound
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.IntRAM
public import Mathlib.Data.Nat.Prime.Defs

/-! The Jacobi-sum quasipolynomial bound, §21.3 Notes, PDF p. 579.
The displayed source assertion that len(len(len n))≤8 whenever len n<2^256
has a boundary error under len=Nat.size. For n=2^(2^255−1), the input
length is 2^255 and the third iterated size is 9. The safe arithmetic
bound is 9. The source's finite-input 8c cost estimate can still be
retained with an enlarged constant over that finite range. -/

public section

namespace AKS

/-- Notation 21.4.1 (1): the Adleman–Pomerance–Rumely Jacobi sum test, the fastest deterministic
rigorously proved primality test before AKS, runs in time `O(len(n)^(c · len(len(len(n)))))` for
some constant `c`. Stated for an operation count `ops` as `AKS.IsJacobiSumTime ops`, via the owner's
unfolding specification `AKS.isJacobiSumTime_iff`. -/
theorem jacobiSumTest_runTime (ops : ℕ → ℕ) :
    IsJacobiSumTime ops ↔
      ∃ c : ℕ, 0 < c ∧ (fun n : ℕ ↦ (ops n : ℝ)) =O[Filter.atTop]
        fun n : ℕ ↦ (Nat.size n : ℝ) ^ (c * Nat.size (Nat.size (Nat.size n))) :=
  sorry

/-- The bit-length exponent remains an iterated-length expression. -/
theorem jacobiSumTest_integer_ram_bound :
    ∃ (program : ANTLocal.IntRAM.Program) (c K D : ℕ) (C : ℝ), 0 < c ∧ 0 < C ∧
      ∀ n : ℕ, 1 < n →
        ANTLocal.IntRAM.ComputesWithin program [(n : ℤ)] [if n.Prime then 1 else 0]
          (C * (Nat.size n : ℝ) ^ (c * Nat.size (Nat.size (Nat.size n)))) K D :=
  sorry

/-- The finite-input 8c estimate permits enlargement of its unspecified
constant over a finite initial segment. -/
theorem jacobiSumTest_runTime_shortInputs {ops : ℕ → ℕ} (h : IsJacobiSumTime ops) :
    ∃ c : ℕ, 0 < c ∧ ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, Nat.size n < 2 ^ 256 →
      (ops n : ℝ) ≤ C * (Nat.size n : ℝ) ^ (8 * c) :=
  IsJacobiSumTime.eightC h

/-- Correct uniform arithmetic bound for the specified binary length. -/
theorem iterated_size_le_nine (n : ℕ) (hn : Nat.size n < 2^256) :
    Nat.size (Nat.size (Nat.size n)) ≤ 9 := by sorry

theorem iterated_size_boundary_counterexample :
    Nat.size (2^(2^255-1)) < 2^256 ∧
      Nat.size (Nat.size (Nat.size (2^(2^255-1)))) = 9 := by sorry

end AKS

public section

-- Canonical owners used by this item, for downstream reference.
#check @AKS.IsJacobiSumTime
#check @AKS.isJacobiSumTime_iff
#check @AKS.IsJacobiSumTime.eightC
#check @AKS.isJacobiSumTime_iff_const
#check @AKS.jacobiSumTest_integer_ram_bound

end
