/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.MatrixStatements
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.IntRAM
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Rat.Defs
@[expose] public section
namespace ANTLocal.MatrixEncoding
open Matrix
universe u
def entries {R : Type u} {m n : ℕ} (A : Matrix (Fin m) (Fin n) R) : List R :=
  (List.finRange m).flatMap (fun i => (List.finRange n).map (fun j => A i j))
def vectorEntries {R : Type u} {m : ℕ} (v : Fin m → R) : List R :=
  (List.finRange m).map v
def residueEntries {m n N : ℕ} (A : Matrix (Fin m) (Fin n) (ZMod N)) : List ℤ :=
  (entries A).map (fun a => (a.val : ℤ))
def rationalVector {m : ℕ} (v : Fin m → ℚ) : List ℤ :=
  (vectorEntries v).flatMap (fun a => [a.num, (a.den : ℤ)])
def inputSize (xs : List ℤ) : ℕ :=
  xs.foldl (fun total a => total + IntRAM.bitLength a) 1
end ANTLocal.MatrixEncoding
