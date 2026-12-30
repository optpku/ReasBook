/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_CutDot

namespace FlatnessBits.CutAffine
open Binary BitRoutine RowArithmetic GraphJoin BranchSearch FieldOps LevelDispatch
open MatrixCommit (copyBits copy_spec)
attribute [local irreducible] mul EndSigned.down CutTransform.codes LevelGcd.routine
variable {m n : ℕ} {s : Bits}

def vec (a : Fin n → BitRoutine) := gather a (List.finRange n)

theorem collected (a : Fin n → BitRoutine) (v : Fin n → ℤ)
    (h : ∀ i, (a i).Emits s (integer (v i))) : (vec a).Emits s (vector v) := by
  rw [vector,List.ofFn_eq_map,List.flatMap_map]
  exact gathered _ _ _ h

def basis (n : ℕ) := peek.seq (gather
  (fun i => vec (fun j : Fin n => CutTransform.codes (n + 1) i j.succ)) (List.finRange (n + 1)))

def dir := peek.seq peek
def sys := peek.seq drop

def quotient (n : ℕ) :=
  let g := dir.seq (LevelGcd.routine (n + 1))
  (together (g.seq VectorNonzero.routine) copyBits).seq
    (FieldBranch.branch (constInt 0) (EndSigned.down drop g))

def translation (i : Fin (n + 1)) :=
  mul (quotient n) (dir.seq (CutTransform.codes (n + 1) i 0))

variable (A : Matrix (Fin m) (Fin (n + 1)) ℚ) (b : Fin m → ℚ)
  (d : Fin (n + 1) → ℤ) (j : ℤ)

theorem basis_ok : (basis n).Emits (DirectionBits.input A b d)
    (ResidualPath.rows (makeCut d 0 0).D) := by
  rw [ResidualPath.rows,List.ofFn_eq_map,List.flatMap_map]
  refine chain (peeked (vector d) (system A b)) (gathered _ _ _ ?_)
  intro i
  exact collected _ _ (fun k => CutTransform.emits d i k.succ)

theorem direction : dir.Emits (entry A b d j) (vector d) :=
  chain (peeked _ _) (peeked _ _)

theorem source : sys.Emits (entry A b d j) (system A b) :=
  chain (peeked _ _) (dropped _ _)

theorem divided : (quotient n).Emits (entry A b d j) (integer (j / coefficientGcd d)) := by
  have g := chain (direction A b d j) (LevelGcd.emits d)
  rw [OriginWords.sign] at g
  have h := chain g (RowFilter.not_zero _)
  refine chain (concat h (copy_spec _)) ?_
  by_cases e : coefficientGcd d = 0
  · rw [decide_eq_false (not_not.mpr e),e,Int.ediv_zero]
    exact FieldBranch.selected _ _ false (constant _ _)
  · have hp : 0 < coefficientGcd d := by have := OriginWords.sign d; omega
    rw [decide_eq_true e]
    exact FieldBranch.selected _ _ true (CutPair.divided (dropped _ _) g hp)

theorem translated (i : Fin (n + 1)) :
    (translation i).Emits (entry A b d j) (integer ((makeCut d 0 0).origin j i)) :=
  multiplied (divided A b d j) (chain (direction A b d j) (CutTransform.emits d i 0))

end FlatnessBits.CutAffine
