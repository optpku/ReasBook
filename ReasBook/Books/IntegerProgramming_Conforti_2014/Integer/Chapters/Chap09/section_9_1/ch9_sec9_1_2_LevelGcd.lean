/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_LevelProject
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_RowGcd

namespace FlatnessBits.LevelGcd
open Binary BitRoutine Stream RowArithmetic
variable {n : ℕ}

def copy := copyBit ⊙ₛ copyNat
def front := small copy
def rest (n : ℕ) := small (dropBit ⊙ₛ skipNat ⊙ₛ repeatB copy n)

theorem copied (i : ℤ) : Reads copy (integer i) (integer i) :=
  (copy_bit _).seq (copy_nat _)

theorem split (v : Fin (n+1) → ℤ) :
    vector v = integer (v 0) ++ vector (Fin.tail v) := by
  rw [vector,List.ofFn_succ,List.flatMap_cons]
  rfl

theorem first (v : Fin (n+1) → ℤ) : front.Emits (vector v) (integer (v 0)) := by
  rw [split]
  refine ⟨_,run_mono ((copied _).exact_run _) ?_⟩
  change _ ≤ 2 * (_ ++ _ : Bits).length + 2
  rw [List.length_append]
  omega

theorem remaining (v : Fin (n+1) → ℤ) :
    (rest n).Emits (vector v) (vector (Fin.tail v)) := by
  rw [split]
  apply reads
  · have he := (drop_bit (decide (v 0 < 0))).seq ((skip_nat (v 0).natAbs).seq
      (mapReads copied (List.ofFn (Fin.tail v))))
    simpa [vector,integer] using he
  · rw [List.length_append]
    omega

def routine : ℕ → BitRoutine
  | 0 => constInt 0
  | n+1 => (RowDigit.combine (front.seq EndSigned.absCode)
      ((rest n).seq (routine n))).seq RowEuclid.routine

theorem emits (v : Fin n → ℤ) :
    (routine n).Emits (vector v) (integer (coefficientGcd v).natAbs) := by
  induction n with
  | zero =>
    have he : coefficientGcd v = 0 := by simp [coefficientGcd]
    rw [he]
    exact constant 0 _
  | succ n ih =>
    rw [routine,RowGcd.cons]
    exact chain (RowDigit.paired (chain (LevelGcd.first v) (EndSigned.magnitude _))
      (chain (remaining v) (ih _))) (RowEuclid.gcd _ _)

end FlatnessBits.LevelGcd
