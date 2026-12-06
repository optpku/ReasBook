/-
Authors: Yankun Wang
-/

module
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Basis.Basic

/-! Explicit matrix predicates used by the pending Statements. The pivot
count is bounded by both dimensions and belongs to the displayed matrix.
No output, basis, cost, or algorithm-correctness oracle is a data field. -/
@[expose] public section
namespace ANTLocal.MatrixStatements
open Matrix
universe u
variable {R : Type u} [CommRing R] {m n : ℕ}

def rowSpace (A : Matrix (Fin m) (Fin n) R) : Submodule R (Fin n → R) :=
  Submodule.span R (Set.range A.row)

def columnSpace (A : Matrix (Fin m) (Fin n) R) : Submodule R (Fin m → R) :=
  LinearMap.range A.mulVecLin

def rowNullSpace (A : Matrix (Fin m) (Fin n) R) : Submodule R (Fin m → R) :=
  LinearMap.ker A.vecMulLinear

def EchelonAt (A : Matrix (Fin m) (Fin n) R) (r : ℕ) (hr : r ≤ m)
    (p : Fin r → Fin n) : Prop :=
  StrictMono p ∧
  (∀ i : Fin r, A (Fin.castLE hr i) (p i) ≠ 0) ∧
  (∀ i : Fin r, ∀ j, j < p i → A (Fin.castLE hr i) j = 0) ∧
  (∀ i : Fin m, r ≤ i.val → ∀ j, A i j = 0)

def ReducedAt (A : Matrix (Fin m) (Fin n) R) (r : ℕ) (hr : r ≤ m)
    (p : Fin r → Fin n) : Prop :=
  EchelonAt A r hr p ∧
  (∀ i : Fin r, A (Fin.castLE hr i) (p i) = 1) ∧
  (∀ i : Fin r, ∀ k : Fin m, k ≠ Fin.castLE hr i → A k (p i) = 0)

def IsEchelon (A : Matrix (Fin m) (Fin n) R) : Prop :=
  ∃ r, ∃ hr : r ≤ m, ∃ p : Fin r → Fin n, EchelonAt A r hr p

def IsReduced (A : Matrix (Fin m) (Fin n) R) : Prop :=
  ∃ r, ∃ hr : r ≤ m, ∃ p : Fin r → Fin n, ReducedAt A r hr p

end ANTLocal.MatrixStatements
