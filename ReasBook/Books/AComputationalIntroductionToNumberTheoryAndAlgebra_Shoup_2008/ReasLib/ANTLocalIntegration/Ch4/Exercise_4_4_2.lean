/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.IntRAM
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.Euclid
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.List.OfFn

/-! # Exercise 4 4 2: source-faithful local Statement stage.
Any conjectural or cost-model premises are explicit; proofs may remain sorry. -/

@[expose] public section

open ANTLocal ANTLocal.IntRAM

namespace ANT.Ch4

/-- Source standing assumption m≤M (lost in this item's JSON) is restored.
Without it, len(M²m)=O(len M) would not be a justified simplification. -/
theorem classical_matrix_product_bit_time :
    ∃ program : Program, ∃ K : ℝ, 0 < K ∧ ∃ C d : ℕ, 0 < C ∧
    ∀ m M : ℕ, 0 < m → m ≤ M → ∀ A B : Matrix (Fin m) (Fin m) ℤ,
      (∀ i j, (A i j).natAbs ≤ M) → (∀ i j, (B i j).natAbs ≤ M) →
      (∀ i j, ((A * B) i j).natAbs ≤ M ^ 2 * m) ∧
      bitLength (M ^ 2 * m) ≤ 2 * bitLength M + bitLength m ∧
      ComputesWithin program ((m : ℤ) ::
        (List.ofFn (fun i ↦ List.ofFn (fun j ↦ A i j))).flatten ++
        (List.ofFn (fun i ↦ List.ofFn (fun j ↦ B i j))).flatten)
        ((List.ofFn (fun i ↦ List.ofFn (fun j ↦ (A * B) i j))).flatten)
        (K * (m : ℝ) ^ 3 * (bitLength M : ℝ) ^ 2) C d := by sorry

/-- The literal dot-product method has m³ scalar-product positions and at most
m³ scalar-addition positions (zero accumulators included). -/
theorem classical_matrix_scalar_operation_positions (m : ℕ) :
    Nat.card (Fin m × Fin m × Fin m) = m ^ 3 := by sorry

def matrixDotWithCounts {m : ℕ} (A B : Matrix (Fin m) (Fin m) ℤ) (i j : Fin m) : ℤ × ℕ × ℕ :=
  (List.finRange m).foldl (fun acc k ↦ (acc.1 + A i k * B k j, acc.2.1 + 1, acc.2.2 + 1)) (0, 0, 0)

theorem matrixDotWithCounts_spec {m : ℕ} (A B : Matrix (Fin m) (Fin m) ℤ) :
    (∀ i j, (matrixDotWithCounts A B i j).1 = (A * B) i j ∧
      (matrixDotWithCounts A B i j).2.1 = m ∧ (matrixDotWithCounts A B i j).2.2 = m) ∧
    (∑ i, ∑ j, (matrixDotWithCounts A B i j).2.1) = m ^ 3 ∧
    (∑ i, ∑ j, (matrixDotWithCounts A B i j).2.2) = m ^ 3 := by sorry

end ANT.Ch4

end
