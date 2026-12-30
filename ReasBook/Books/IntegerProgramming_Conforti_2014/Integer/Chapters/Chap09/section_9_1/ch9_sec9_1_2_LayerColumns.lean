/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_LayerStream

namespace FlatnessBits.LayerColumns
open Binary Stream Polynomial BitRoutine
variable {m n : ℕ}
open BranchSearch LayerStream

def ignoreZ := dropBit ⊙ₛ skipNat

theorem ignored (z : ℤ) : Reads ignoreZ (integer z) [] :=
  (drop_bit _).seq (skip_nat _)

theorem flatEmpty {α : Type} (xs : List α) : xs.flatMap (fun _ => ([] : Bits)) = [] := by
  induction xs <;> simp_all

theorem ignoreVec (v : Fin n → ℤ) : Reads (repeatB ignoreZ n) (vector v) [] := by
  simpa only [vector, List.length_ofFn, flatEmpty] using
    mapReads (b := fun _ => []) ignored (List.ofFn v)

theorem copyVec (v : Fin n → ℤ) : Reads (repeatB SwapField.echo n) (vector v) (vector v) := by
  have e (z : ℤ) : Reads SwapField.echo (integer z) (integer z) :=
    (copy_bit _).seq (copy_nat _)
  simpa only [vector, List.length_ofFn] using mapReads e (List.ofFn v)

def column (n : ℕ) := ignoreZ ⊙ₛ repeatB SwapField.echo n

theorem row (v : Fin (n + 1) → ℤ) : Reads (column n) (vector v) (vector (Fin.tail v)) := by
  rw [vector, List.ofFn_succ, List.flatMap_cons]
  exact (ignored (v 0)).seq (copyVec (Fin.tail v))

def data (T : Matrix (Fin m) (Fin n) ℤ) := (List.ofFn (fun i => T i)).flatMap vector

theorem volume (T : Matrix (Fin m) (Fin n) ℤ) :
    (data T).length = 2 * RestoreSize.matrixSize T := by
  rw [data, flat_length, RestoreSize.matrixSize, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i _ => RestoreSize.vector_bits (T i))

def reduce (n : ℕ) := repeatB (column n) (n + 1)
def ignoreSquare (n : ℕ) := repeatB (repeatB ignoreZ (n + 1)) (n + 1)

theorem reduced (c : Cut n) :
    Reads (reduce n) (data c.T) (ResidualPath.rows c.D) := by
  have h := mapReads (f := column n) (a := fun i => vector (c.T i))
    (b := fun i => vector (c.D i)) (fun i => row (c.T i)) (List.ofFn id)
  simp only [List.length_ofFn] at h
  have e {j : ℕ} (T : Matrix (Fin (n + 1)) (Fin j) ℤ) :
      (List.ofFn id).flatMap (fun i => vector (T i)) = data T := by
    rw [data, show (fun i => T i) = (fun i => T i) ∘ id from rfl, ← List.map_ofFn, List.flatMap_map]
  rw [e,e] at h
  exact h

theorem skipped (c : Cut n) : Reads (ignoreSquare n) (data c.T) [] := by
  simpa only [data, ignoreSquare, List.length_ofFn, flatEmpty] using
    mapReads (b := fun _ => []) ignoreVec (List.ofFn fun i => c.T i)

end FlatnessBits.LayerColumns
