/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch14.Remark_14_6_1_PivotList
public import Mathlib.Data.Matrix.Mul

/-!
# Pivot columns of a matrix with a given pivot sequence

For a matrix `B : Matrix (Fin m) (Fin n) F` over a field `F` and a pivot sequence
`l : List ℕ` with `Ch14.IsPivotList B l`, this module names the column family
`i ↦ B.col l[i]` of pivot columns (`Ch14.pivotColumns`), the concrete data underlying the
independence and spanning properties of the source's Theorem 14.7 (pipeline label
Theorem 14.6.1).
-/

public section

open Matrix

namespace Ch14

universe u

variable {F : Type u} [Field F]

/-- The pivot columns of `B : Matrix (Fin m) (Fin n) F` for the pivot sequence `l`, as a family
indexed by `Fin l.length`: the `i`-th member is the column of `B` at the zero-based pivot
position `l[i]` (the source's one-based `p_{i+1}`). -/
def pivotColumns {m n : ℕ} (B : Matrix (Fin m) (Fin n) F) {l : List ℕ} (hB : IsPivotList B l) :
    Fin l.length → (Fin m → F) :=
  fun i ↦
    B.col ⟨l[i], (hB : (∀ (k : ℕ) (hk : k < l.length), l[k] < n) ∧ _).1 i i.isLt⟩

/-- Specification companion of `pivotColumns`: the `i`-th pivot column is the column of `B` at
column index `l[i]`, where `l[i] < n` is the pivot-index bound extracted from `hB`. -/
theorem pivotColumns_apply {m n : ℕ} (B : Matrix (Fin m) (Fin n) F) {l : List ℕ}
    (hB : IsPivotList B l) (i : Fin l.length) :
    pivotColumns B hB i =
      B.col ⟨l[i], (hB : (∀ (k : ℕ) (hk : k < l.length), l[k] < n) ∧ _).1 i i.isLt⟩ := sorry

end Ch14

end
