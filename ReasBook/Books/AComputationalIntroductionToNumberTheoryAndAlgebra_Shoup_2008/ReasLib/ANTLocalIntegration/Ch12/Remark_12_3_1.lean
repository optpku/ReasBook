/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch12.Algorithm_12_3_1
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch12.Exercise_12_3_1_Runner
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.IntRAM
/-! The Jacobi algorithm's correctness and actual O(len(a)len(n)) RAM time.
The textbook's len(0)=1 convention is used. -/
@[expose] public section
namespace ANTLocal.Ch12.JacobiLoop
open ANTLocal.IntRAM
theorem jacobi_quadratic_time :
    ∃ program : Program, ∃ C storeC storeD : ℕ, 0 < C ∧
      ∀ a : ℤ, ∀ n : ℕ, Odd n → 0 < n →
        (∃ fuel, run fuel ⟨a,n,1⟩ = some (jacobiSym a n)) ∧
        ComputesWithin program [a,(n:ℤ)] [jacobiSym a n]
          ((C * bitLength a * bitLength (n:ℤ) : ℕ) : ℝ) storeC storeD := by sorry

/-- A uniform bit bound for the actual signed recurrence. -/
theorem jacobi_loop_uniform_time :
    ∃ C : ℕ, 0 < C ∧ ∀ (a : ℤ) (n : ℕ), 0 < n → Odd n →
      jacobiRunCost a n ≤ C * jacobiLen a * jacobiLen (n : ℤ) :=
  jacobiRunCost_uniform

end ANTLocal.Ch12.JacobiLoop
