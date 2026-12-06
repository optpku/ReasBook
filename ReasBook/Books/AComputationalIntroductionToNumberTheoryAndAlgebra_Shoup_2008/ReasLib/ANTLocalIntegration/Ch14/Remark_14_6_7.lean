/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch14.Remark_14_6_7_OperationCount

/-! Remark 14.6.7: uniform O(m*n) row operations and O(m*n^2) field work.
Charges are obtained from the actual elimination history. The extra m*n+n
accounts for pivot searches and inversions; it is not a stored target complexity.
Positive dimensions are the asymptotic domain. -/
@[expose] public section
namespace ANTLocal.Ch14
universe u
variable {F : Type u} [Field F]

def rowOperationCharge {m : ℕ} (n : ℕ) : Matrix.ElementaryRowOp (Fin m) F → ℕ
  | .swapRows _ _ => n
  | .scaleRow _ _ _ => n
  | .addRow _ _ _ _ => 2 * n

noncomputable def basicEliminationFieldCharge {m n : ℕ} (A : Matrix (Fin m) (Fin n) F) : ℕ :=
  m * n + n + ((Matrix.GaussianElimination.rrefOps A).map (rowOperationCharge n)).sum

theorem basic_elimination_row_count :
    ∃ C : ℕ, ∀ m n : ℕ, 0 < m → 0 < n →
      ∀ A : Matrix (Fin m) (Fin n) F,
        (Matrix.GaussianElimination.rrefOps A).length ≤ C * (m * n) := by
  sorry

theorem basic_elimination_field_work :
    ∃ C : ℕ, ∀ m n : ℕ, 0 < m → 0 < n →
      ∀ A : Matrix (Fin m) (Fin n) F,
        basicEliminationFieldCharge A ≤ C * (m * n ^ 2) := by
  sorry
end ANTLocal.Ch14
