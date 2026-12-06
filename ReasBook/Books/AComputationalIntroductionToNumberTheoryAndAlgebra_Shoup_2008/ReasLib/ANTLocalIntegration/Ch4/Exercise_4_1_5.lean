/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.IntRAM
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.Euclid

/-! # Exercise 4 1 5: faithful source Euclid trace and bit-RAM contract. -/

@[expose] public section

open Asymptotics ANTLocal.IntRAM ANTLocal

namespace ANT.Ch4

theorem gcd_scaled_euclid_running_time :
    ∃ program : Program, ∃ K : ℝ, 0 < K ∧ ∃ C d : ℕ, 0 < C ∧
      ∀ a b : ℕ, b ≤ a → 0 < b →
        ComputesWithin program [(a : ℤ), (b : ℤ)]
          ((Euclid.trace a b).map (fun row ↦ (row.r : ℤ)))
          (K * (bitLength (a / Nat.gcd a b) : ℝ) * (bitLength b : ℝ)) C d := by sorry


/-- Scaled running-time bound for the actual gcd output. -/
theorem gcd_scaled_actual_running_time :
    ∃ program : Program, ∃ K : ℝ, 0 < K ∧ ∃ C d : ℕ, 0 < C ∧
      ∀ a b : ℕ, b ≤ a → 0 < b →
        ComputesWithin program [(a : ℤ), (b : ℤ)] [(Nat.gcd a b : ℤ)]
          (K * (bitLength (a / Nat.gcd a b) : ℝ) * (bitLength b : ℝ)) C d := by
  sorry

end ANT.Ch4

end
