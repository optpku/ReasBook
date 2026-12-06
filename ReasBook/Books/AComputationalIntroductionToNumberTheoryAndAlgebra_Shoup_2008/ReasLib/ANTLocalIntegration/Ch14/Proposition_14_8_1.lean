/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.MatrixStatements

/-! Proposition 14.8.1: multiplication by X transports column spaces;
column rank of the reduced B equals row rank of A. -/
@[expose] public section
namespace ANTLocal.Ch14.ColumnRank
open Matrix ANTLocal.MatrixStatements
universe u
variable {F : Type u} [Field F] {m n r : ℕ}

theorem column_space_transport (A B : Matrix (Fin m) (Fin n) F)
    (X : Matrix (Fin m) (Fin m) F) (hX : IsUnit X) (hB : B = X * A) :
    ∃ e : columnSpace A ≃ₗ[F] columnSpace B,
      ∀ y, (e y).val = X *ᵥ y.val := by sorry

theorem column_space_dimension (A B : Matrix (Fin m) (Fin n) F)
    (X : Matrix (Fin m) (Fin m) F) (hX : IsUnit X) (hB : B = X * A) :
    Module.finrank F (columnSpace A) = Module.finrank F (columnSpace B) := by sorry

theorem reduced_rank (A B : Matrix (Fin m) (Fin n) F)
    (X : Matrix (Fin m) (Fin m) F) (hX : IsUnit X) (hB : B = X * A)
    (hr : r ≤ m) (p : Fin r → Fin n) (hred : ReducedAt B r hr p) :
    Module.finrank F (columnSpace B) = r ∧ Module.finrank F (rowSpace A) = r := by sorry
end ANTLocal.Ch14.ColumnRank
