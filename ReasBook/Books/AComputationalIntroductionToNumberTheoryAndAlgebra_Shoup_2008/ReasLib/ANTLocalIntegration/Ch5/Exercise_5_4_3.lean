/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch5.Exercise_5_4_3_DivisorTable
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch5.Exercise_5_4_3_Asymptotics

@[expose] public section

namespace Nat

/-- The actual nested divisor loop computes the table within the required word-operation bound. -/
theorem divisorCountTable_canonical_mem :
    divisorCountTable.IsCorrect ∧
      DivisorCountTable.CostBoundedBy (fun n ↦ (divisorCountTableRun n).2) := by
  sorry

theorem divisorCountTable_in_time :
    divisorCountTable.IsCorrect ∧
      ∃ C : ℕ, 0 < C ∧ ∀ n : ℕ, 0 < n →
        (divisorCountTableRun n).2 ≤ C * (n * Nat.size n) :=
  divisorCountTable_canonical_mem

theorem divisorCountTable_in_time_witness :
    ∃ (T : DivisorCountTable) (run : ℕ → Array ℕ × ℕ),
      T.IsCorrect ∧
      (∀ n k, 0 < k → k ≤ n → T.table n k = (run n).1[k]!) ∧
      DivisorCountTable.CostBoundedBy (fun n ↦ (run n).2) :=
  ⟨divisorCountTable, divisorCountTableRun, divisorCountTable_canonical_mem.1,
    fun _ _ _ _ ↦ rfl, divisorCountTable_canonical_mem.2⟩

end Nat
