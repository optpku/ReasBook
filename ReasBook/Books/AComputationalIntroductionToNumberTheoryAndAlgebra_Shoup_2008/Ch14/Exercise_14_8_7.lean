/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.MatrixEncoding
public import Mathlib.LinearAlgebra.Matrix.Notation

/-! Exercise 14.8.7 = printed Exercise 14.19, all parts. Reduction is row
echelon, with nonzero pivots that need not be units or equal one. The explicit
Z/4 example below has a zero trailing row, unlike the invalid legacy example
with two identical nonzero rows. -/
@[expose] public section
namespace ANTLocal.Ch14.PrimePowerElimination
open Matrix ANTLocal.MatrixEncoding ANTLocal.MatrixStatements ANTLocal.IntRAM
universe u
inductive RowOp (R : Type u) [CommRing R] (m : ℕ) where
  | swap (i j : Fin m)
  | add (i j : Fin m) (h : i ≠ j) (a : R)
  | scale (i : Fin m) (a : Rˣ)

def RowOp.apply {R : Type u} [CommRing R] {m n : ℕ} :
    RowOp R m → Matrix (Fin m) (Fin n) R → Matrix (Fin m) (Fin n) R
  | .swap i j, A => fun k l => if k = i then A j l else if k = j then A i l else A k l
  | .add i j _ a, A => fun k l => if k = i then A i l + a * A j l else A k l
  | .scale i a, A => fun k l => if k = i then (a : R) * A i l else A k l

def applyOps {R : Type u} [CommRing R] {m n : ℕ} (ops : List (RowOp R m))
    (A : Matrix (Fin m) (Fin n) R) : Matrix (Fin m) (Fin n) R :=
  ops.foldl (fun B op => op.apply B) A

def PiMultiple (p e m : ℕ) : Set (Fin m → ZMod (p^e)) :=
  {v | ∃ u, v = (p : ZMod (p^e)) • u}

/-- Part (a): only invertible elementary row operations, with the stated
RAM time bound. Positive dimensions are the domain of the asymptotic bound. -/
theorem elimination_time :
    ∃ program : Program, ∃ C storeC storeD : ℕ, 0 < C ∧
      ∀ p e m n : ℕ, p.Prime → 1 < e → 0 < m → 0 < n →
        ∀ A : Matrix (Fin m) (Fin n) (ZMod (p^e)),
          ∃ ops : List (RowOp (ZMod (p^e)) m),
            let X := applyOps ops (1 : Matrix (Fin m) (Fin m) (ZMod (p^e)))
            let B := applyOps ops A
            IsUnit X ∧ X * A = B ∧ IsEchelon B ∧
              ComputesWithin program ([(p:ℤ),(e:ℤ),(m:ℤ),(n:ℤ)] ++ residueEntries A)
                (residueEntries X ++ residueEntries B)
                ((C*m*n*(m+n)*e^2*bitLength (p:ℤ)^2 : ℕ) : ℝ) storeC storeD := by sorry

theorem unit_rows_not_pi (p e m : ℕ) (hp : p.Prime) (he : 1 < e)
    (X : Matrix (Fin m) (Fin m) (ZMod (p^e))) (hX : IsUnit X) (i : Fin m) :
    X.row i ∉ PiMultiple p e m := by sorry

theorem trailing_rows_solve (p e m n r : ℕ) (hp : p.Prime) (he : 1 < e)
    (hmn : n < m) (A B : Matrix (Fin m) (Fin n) (ZMod (p^e)))
    (X : Matrix (Fin m) (Fin m) (ZMod (p^e))) (hX : IsUnit X) (hXA : X*A=B)
    (hr : r ≤ m) (piv : Fin r → Fin n) (hB : EchelonAt B r hr piv) :
    0 < m-r ∧ ∀ i : Fin m, r ≤ i.val →
      X.row i ᵥ* A = 0 ∧ X.row i ∉ PiMultiple p e m := by sorry

theorem exists_annihilator (p e m n : ℕ) (hp : p.Prime) (he : 1 < e)
    (hmn : n < m) (A : Matrix (Fin m) (Fin n) (ZMod (p^e))) :
    ∃ v : Fin m → ZMod (p^e), v ᵥ* A = 0 ∧ v ∉ PiMultiple p e m := by sorry

def exampleA : Matrix (Fin 2) (Fin 1) (ZMod 4) := !![2; 0]

/-- Part (d): B=A, X=I, r=1. The pivot row has torsion, and (2,0)
lies in the kernel but outside the span of the sole trailing row (0,1). -/
theorem counterexample :
    EchelonAt exampleA 1 (by decide) (fun _ => 0) ∧
    ¬ LinearIndependent (ZMod 4) (fun _ : Fin 1 => exampleA.row 0) ∧
    (Submodule.span (ZMod 4) ({![0,1]} : Set (Fin 2 → ZMod 4))) ≠
      LinearMap.ker exampleA.vecMulLinear := by sorry
end ANTLocal.Ch14.PrimePowerElimination
