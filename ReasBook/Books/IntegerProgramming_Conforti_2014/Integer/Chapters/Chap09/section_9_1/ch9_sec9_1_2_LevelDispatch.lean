/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_LevelEligible

namespace FlatnessBits.LevelDispatch
open Binary BitRoutine RowProduct GraphJoin BranchSearch DescentShared
open MatrixCommit (copyBits copy_spec)
open FieldBranch (branch tag selected tagged)
open OperandBundle (fork paired)
variable {m n : ℕ} (A : Matrix (Fin m) (Fin (n+1)) ℚ) (b : Fin m → ℚ)
  (d : Fin (n+1) → ℤ)

def entry (j : ℤ) := frame (DirectionBits.input A b d) ++ integer j
def broadcast (n : ℕ) :=
  (fork copyBits ((LevelEligible.routine n).seq mark)).seq JobProgram.machine

theorem dispatch (hc : IsCompact (rational_matrix_polyhedron A b))
    (hd : DescentControl.Eligible A b d) :
    (broadcast n).Emits (DirectionBits.input A b d)
      (items (entry A b d) (LevelEligible.levels A b d)) :=
  chain (paired (copy_spec _) (chain (LevelEligible.emits A b d hc hd)
    (packed integer _))) (copies integer _ _)

def prepare (n : ℕ) := (together ((broadcast n).seq PortBatch.test) copyBits).seq
  (branch (tag false erase) (tag true (fork copyBits (broadcast n))))

def queue := match LevelEligible.levels A b d with
  | [] => [false]
  | j::js => true :: (frame (DirectionBits.input A b d) ++ items (entry A b d) (j::js))

theorem prepared (hc : IsCompact (rational_matrix_polyhedron A b))
    (hd : DescentControl.Eligible A b d) :
    (prepare n).Emits (DirectionBits.input A b d) (queue A b d) := by
  have e := dispatch A b d hc hd
  unfold queue
  cases he : LevelEligible.levels A b d with
  | nil =>
    rw [he] at e
    exact chain (concat (chain e (PortBatch.tested _)) (copy_spec _))
      (selected _ _ false (tagged false (a := erase) ⟨1,rfl⟩))
  | cons j js =>
    rw [he] at e
    have h := PortBatch.tested (items (entry A b d) (j::js))
    have hn : (items (entry A b d) (j::js)).isEmpty = false := by
      simp only [items,List.flatMap_cons,Function.comp_apply]
      cases entry A b d j <;> rfl
    rw [hn] at h
    exact chain (concat (chain e h) (copy_spec _))
      (selected _ _ true (tagged true (paired (copy_spec _) e)))

theorem no_jobs (he : LevelEligible.levels A b d = []) :
    raw A b d = frame [] := by
  unfold raw
  cases h : Projection.extrema A b d with
  | none => rfl
  | some lr =>
    obtain ⟨l,r⟩ := lr
    rw [LevelEligible.same A b d h] at he
    simp only [he,List.map_nil,share]

end FlatnessBits.LevelDispatch
