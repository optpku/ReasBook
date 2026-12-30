/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_LevelGcd

namespace FlatnessBits.LevelDivides
open Binary BitRoutine FieldOps GraphJoin RowProduct
open FieldBranch (branch selected tag tagged)
open MatrixCommit (copyBits copy_spec)
open DescentPacket (wrap framed)
attribute [local irreducible] RowDivide.rem

def remainder := (RowDigit.combine (drop.seq EndSigned.absCode) peek).seq RowDivide.rem
def residue := (together (peek.seq VectorNonzero.routine) copyBits).seq
  (branch drop remainder)
def divides := residue.seq (VectorNonzero.routine.seq (branch (tag true erase) (tag false erase)))
def input (g : ℕ) (j : ℤ) := frame (integer g) ++ integer j

theorem mod_ok (g : ℕ) (j : ℤ) (hg : g ≠ 0) :
    remainder.Emits (input g j) (integer (j.natAbs % g : ℕ)) :=
  chain (RowDigit.paired (chain (dropped _ _) (EndSigned.magnitude _)) (peeked _ _))
    (RowDivide.remainder _ _ hg)

theorem residue_ok (g : ℕ) (j : ℤ) :
    ∃ i : ℤ, residue.Emits (input g j) (integer i) ∧ (i = 0 ↔ (g : ℤ) ∣ j) := by
  have h := RowFilter.not_zero (g : ℤ)
  simp only [ne_eq,Int.natCast_eq_zero] at h
  have he := concat (chain (peeked (integer g) (integer j)) h) (copy_spec _)
  by_cases hg : g = 0
  · subst g
    exact ⟨j,chain he (selected _ _ false (dropped _ _)),by simp⟩
  · rw [decide_eq_true hg] at he
    exact ⟨_,chain he (selected _ _ true (mod_ok g j hg)),by
      rw [Int.natCast_eq_zero,Int.natCast_dvd,Nat.dvd_iff_mod_eq_zero]⟩

theorem test (g : ℕ) (j : ℤ) : divides.Emits (input g j) [decide ((g : ℤ) ∣ j)] := by
  obtain ⟨i,he,h⟩ := residue_ok g j
  refine chain he (chain (RowFilter.not_zero i) ?_)
  simp only [← h]
  by_cases hi : i = 0
  · rw [decide_eq_true hi,decide_eq_false (not_not.mpr hi)]
    exact selected _ _ false (tagged true (a := erase) ⟨1,rfl⟩)
  · rw [decide_eq_false hi,decide_eq_true hi]
    exact selected _ _ true (tagged false (a := erase) ⟨1,rfl⟩)

def keep := JobProgram.machine.seq
  (RecordBroadcast.each (RowFilter.keep divides (drop.seq (wrap false))))

theorem kept (g : ℤ) (js : List ℤ) :
    keep.Emits (frame (integer g.natAbs) ++ PortBatch.pack (pairs integer js))
      (LevelWindow.output (js.filter (fun j => decide (g ∣ j)))) := by
  refine chain (copies integer js (integer g.natAbs)) ?_
  apply RowFilter.filtered (input g.natAbs) js _ LevelWalk.field
  · intro j
    simpa only [Int.natAbs_dvd] using test g.natAbs j
  · intro j
    exact chain (dropped _ _) (framed _)

end FlatnessBits.LevelDivides
