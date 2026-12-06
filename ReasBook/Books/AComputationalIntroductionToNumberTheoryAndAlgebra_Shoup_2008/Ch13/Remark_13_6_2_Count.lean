/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Nat.Size

/-! Ring operations are charged without choosing a representation of ring elements. -/

@[expose] public section

universe v w

structure MatrixAlgorithm (m n : Type v) (R : Type w) (p : Type v := n) where
  run : Matrix m n R → Matrix m p R
  numOps : ℕ
  arithOnly : ℕ
  fullRingArith : ℕ
  arithOnly_le_fullRingArith : arithOnly ≤ fullRingArith

namespace MatrixAlgorithm

variable {m n p : Type v} {R : Type w}

def of (numOps arithOnly fullRingArith : ℕ) (h : arithOnly ≤ fullRingArith)
    (run : Matrix m n R → Matrix m p R) : MatrixAlgorithm m n R p :=
  ⟨run, numOps, arithOnly, fullRingArith, h⟩

def classify (A : MatrixAlgorithm m n R p) : ℕ × ℕ := (A.arithOnly, A.fullRingArith)

def totalOps (A : MatrixAlgorithm m n R p) : ℕ := A.arithOnly

inductive OpClass where
  | arithOnly
  | fullRingArith
  deriving DecidableEq

def costIn (A : MatrixAlgorithm m n R p) : OpClass → ℕ
  | .arithOnly => A.arithOnly
  | .fullRingArith => A.fullRingArith

def scalarMult (m n : ℕ) (R : Type w) [CommRing R] (c : R) :
    MatrixAlgorithm (Fin m) (Fin n) R :=
  of (m * n) (m * n) (m * n) (Nat.le_refl _) (fun A => c • A)

def add (m n : ℕ) (R : Type w) [CommRing R] (B : Matrix (Fin m) (Fin n) R) :
    MatrixAlgorithm (Fin m) (Fin n) R :=
  of (m * n) (m * n) (m * n) (Nat.le_refl _) (fun A => A + B)

/-- Schoolbook multiplication uses n multiplications and n−1 additions per entry. -/
def mul (m n p : ℕ) (R : Type w) [CommRing R] (B : Matrix (Fin n) (Fin p) R) :
    MatrixAlgorithm (Fin m) (Fin n) R (Fin p) :=
  let count := m * p * (n + (n - 1))
  of count count count (Nat.le_refl _) (fun A => A * B)

/-- Binary powering uses at most two matrix products per bit. -/
def powArithOps (n e : ℕ) : ℕ := 2 * e.size * (n * n * (n + (n - 1)))

theorem scalarMult_numOps (m n : ℕ) (R : Type w) [CommRing R] (c : R) :
    (scalarMult m n R c).numOps = m * n := rfl

theorem add_numOps (m n : ℕ) (R : Type w) [CommRing R] (B : Matrix (Fin m) (Fin n) R) :
    (add m n R B).numOps = m * n := rfl

theorem mul_numOps (m n p : ℕ) (R : Type w) [CommRing R] (B : Matrix (Fin n) (Fin p) R) :
    (mul m n p R B).numOps = m * p * (n + (n - 1)) := rfl

theorem totalOps_le_fullRingArith (A : MatrixAlgorithm m n R p) :
    totalOps A ≤ A.fullRingArith := A.arithOnly_le_fullRingArith

theorem costIn_arithOnly_le_fullRingArith (A : MatrixAlgorithm m n R p) :
    costIn A .arithOnly ≤ costIn A .fullRingArith := A.arithOnly_le_fullRingArith

end MatrixAlgorithm
