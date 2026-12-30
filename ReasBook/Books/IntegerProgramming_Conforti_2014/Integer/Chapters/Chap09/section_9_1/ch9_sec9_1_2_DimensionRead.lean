/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_FixedRounding

namespace FlatnessBits.DimensionRead
open Binary BitRoutine RowArithmetic Stream
open GraphJoin (together concat)
open FieldBranch (branch selected)
open MatrixCommit (copyBits copy_spec)
attribute [local irreducible] RowArithmetic.sub
variable {m n : ℕ}

def sizeField := small (skipNat ⊙ₛ emitBit false ⊙ₛ copyNat)
def get := GraphJoin.take.seq sizeField
def differs (d : ℕ) := (sub get (constInt d)).seq VectorNonzero.routine

theorem secondNat (m n : ℕ) : sizeField.Emits (natural m ++ natural n) (integer n) := by
  apply reads
  · simpa [integer] using (skip_nat m).seq ((emit_bit false).seq (copy_nat n))
  · simp [integer]

variable (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)

theorem read : get.Emits (system A b) (integer n) := by
  rw [system,List.append_assoc (natural m ++ natural n)]
  exact chain (GraphJoin.take_spec _ _ _) (secondNat _ _)

theorem tested (d : ℕ) : (differs d).Emits (system A b) [decide (n ≠ d)] := by
  have e := chain (subtracted (read A b) (constant d _)) (RowFilter.not_zero _)
  simpa only [differs,ne_eq,sub_eq_zero,Int.natCast_inj] using e

def choose (d : ℕ) (yes no : BitRoutine) :=
  (together (differs d) copyBits).seq (branch yes no)

theorem chosen {d : ℕ} {yes no : BitRoutine} {y : Bits}
    (h : (if n = d then yes else no).Emits (system A b) y) :
    (choose d yes no).Emits (system A b) y := by
  refine chain (concat (tested A b d) (copy_spec _)) ?_
  by_cases hn : n = d
  · rw [decide_eq_false (not_not.mpr hn)]
    rw [if_pos hn] at h
    exact selected _ _ false h
  · rw [decide_eq_true hn]
    rw [if_neg hn] at h
    exact selected _ _ true h

end FlatnessBits.DimensionRead
