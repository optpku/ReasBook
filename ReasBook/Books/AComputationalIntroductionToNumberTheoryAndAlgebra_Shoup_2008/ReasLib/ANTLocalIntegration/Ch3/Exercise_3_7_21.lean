/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch3.Exercise_3_7_21_NthRootCost
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.IntRAM

/-! Printed Exercise 3.30. The uniform bound includes the dependence on the positive root index e. -/

@[expose] public section

namespace Nat

theorem nthRoot_computable_value (e n : ℕ) (he : 0 < e) (hpow : 2^e ≤ n) :
    nthRootResult e n = nthRoot e n := nthRootResult_eq_nthRoot e n he hpow

theorem nthRootResult_bracket (e n : ℕ) (he : 0 < e) (hpow : 2^e ≤ n) :
    (nthRootResult e n)^e ≤ n ∧ n < (nthRootResult e n + 1)^e := by sorry

theorem nthRoot_actual_RAM :
    ∃ code : ANTLocal.IntRAM.Program, ∃ C d K : ℕ, 0 < C ∧ 0 < K ∧
      ∀ e n : ℕ, 0 < e → 2^e ≤ n →
        ANTLocal.IntRAM.ComputesWithin code [(n : ℤ),(e : ℤ)] [(nthRootResult e n : ℤ)]
          ((K : ℝ) * (n.size : ℝ)^3 / e) C d := by sorry

end Nat
