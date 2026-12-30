/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_RowCombine
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_VectorNonzero

namespace FlatnessBits.RowFilter
open Binary BitRoutine GraphJoin FieldBranch RowArithmetic RowCombine
open IntegerRows IntegerElim ScaledInequality
open DescentPacket (wrap framed)
open MatrixCommit (copyBits copy_spec)
variable {n : ℕ} {α : Type}

def keep (test yes : BitRoutine) :=
  (together test copyBits).seq (branch erase yes)

theorem filtered (a : α → Bits) (xs : List α) (f : α → Bool) (g : α → Bits)
    {test yes : BitRoutine} (ht : ∀ i, test.Emits (a i) [f i])
    (hy : ∀ i, yes.Emits (a i) (g i)) :
    (RecordBroadcast.each (keep test yes)).Emits (RowProduct.items a xs)
      ((xs.filter f).flatMap g) := by
  have e : (xs.filter f).flatMap g = xs.flatMap (fun i => if f i then g i else []) := by
    induction xs with
    | nil => rfl
    | cons i xs ih => cases h : f i <;> simp [h,ih]
  rw [e]
  refine RecordBroadcast.traverse _ _ _ (fun i => chain (concat (ht i) (copy_spec _)) ?_)
  cases h : f i with
  | false => exact selected _ _ false (show erase.Emits (a i) [] from ⟨1,rfl⟩)
  | true => exact selected _ _ true (hy i)

def neg (n : ℕ) := (atField (Fin.last n).succ).seq ChildRestore.flag

def pos (n : ℕ) :=
  (sub (constInt 0) (atField (Fin.last n).succ)).seq ChildRestore.flag

def zero (n : ℕ) :=
  (atField (Fin.last n).succ).seq (VectorNonzero.routine.seq
    (branch (tag true erase) (tag false erase)))

theorem sign_bit (z : ℤ) : ChildRestore.flag.Emits (integer z) [decide (z < 0)] := by
  apply selected
  cases decide (z < 0) <;> exact tagged _ (a := erase) ⟨1,rfl⟩

theorem negative (v : Row (n+1)) : (neg n).Emits (fields v) [decide (pivot v < 0)] :=
  chain (got v _) (sign_bit _)

theorem positive (v : Row (n+1)) : (pos n).Emits (fields v) [decide (0 < pivot v)] := by
  have he := chain (subtracted (constant 0 _) (got v (Fin.last n).succ)) (sign_bit _)
  simpa only [zero_sub,neg_lt_zero,pivot,pos] using he

theorem not_zero (z : ℤ) :
    VectorNonzero.routine.Emits (integer z) [decide (z ≠ 0)] := by
  have h := VectorNonzero.emits (fun _ : Fin 1 => z)
  simpa [vector,List.ofFn_succ,funext_iff] using h

theorem is_zero (v : Row (n+1)) :
    (zero n).Emits (fields v) [decide (pivot v = 0)] := by
  refine chain (got v _) (chain (not_zero (pivot v)) ?_)
  by_cases h : pivot v = 0
  · simp only [h,ne_eq,not_true_eq_false,decide_false,decide_true]
    exact selected _ _ false (tagged true (a := erase) ⟨1,rfl⟩)
  · simp only [decide_eq_true h,decide_eq_false h]
    exact selected _ _ true (tagged false (a := erase) ⟨1,rfl⟩)

end FlatnessBits.RowFilter
