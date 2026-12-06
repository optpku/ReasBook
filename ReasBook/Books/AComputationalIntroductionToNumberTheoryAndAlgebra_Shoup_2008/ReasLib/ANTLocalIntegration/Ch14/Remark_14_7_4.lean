/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.MatrixStatements
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! Remark 14.7.4: image/kernel bases and inverse read from extended row
reduction. Indices are zero-based; the last m−r rows of X form the kernel
basis. The theorem asserts existence with the exact row values, rather than
assuming an arbitrary basis with the desired properties. -/
@[expose] public section
namespace ANTLocal.Ch14.ReadOff
open Matrix ANTLocal.MatrixStatements
universe u
variable {F : Type u} [Field F] {m n r : ℕ}

theorem read_off (A B : Matrix (Fin m) (Fin n) F)
    (X : Matrix (Fin m) (Fin m) F) (hX : IsUnit X) (hXA : X * A = B)
    (hr : r ≤ m) (p : Fin r → Fin n) (hB : ReducedAt B r hr p) :
    (∃ b : Module.Basis (Fin r) F (rowSpace A),
      ∀ i, (b i).val = B.row (Fin.castLE hr i)) ∧
    (∃ b : Module.Basis (Fin (m - r)) F (rowNullSpace A),
      ∀ i, (b i).val = X.row ⟨r + i.val, by omega⟩) ∧
    Module.finrank F (rowSpace A) = r ∧
    Module.finrank F (rowNullSpace A) = m - r := by
  sorry

theorem read_off_inverse (A B X : Matrix (Fin m) (Fin m) F)
    (hX : IsUnit X) (hXA : X * A = B)
    (p : Fin m → Fin m) (hB : ReducedAt B m le_rfl p) : X = A⁻¹ := by
  sorry

theorem constructive_rank_nullity (A : Matrix (Fin m) (Fin n) F) :
    Module.finrank F (LinearMap.range A.vecMulLinear) +
      Module.finrank F (rowNullSpace A) = m := by sorry
end ANTLocal.Ch14.ReadOff
