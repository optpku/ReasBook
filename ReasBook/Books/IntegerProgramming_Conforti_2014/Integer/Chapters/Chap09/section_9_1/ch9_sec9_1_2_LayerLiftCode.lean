/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_LayerControl

namespace FlatnessBits.LayerLiftCode
open BranchTape LiftPath LayerCells FieldBranch
variable {k d : ℕ}

def request (p : LiftPath.Path d k) (z : Fin d → ℤ) :=
  List.replicate d true ++ false :: ReplayWords.input p z

/-- The finite dispatch table is chosen by the dimension bound, the row
is selected by reading the dimension of the current subsystem. -/
def table (k i : ℕ) : ℕ → BitRoutine
  | 0 => branch (PointReturn.machine i k) LayerControl.reject
  | f + 1 => branch (PointReturn.machine i k) (table k (i + 1) f)

theorem row (p : LiftPath.Path d k) (z : Fin d → ℤ) (i f j : ℕ)
    (he : i + j = d) (hb : j ≤ f) :
    (table k i f).Emits (List.replicate j true ++ false :: ReplayWords.input p z)
      (TapeReplay.encode (some (p.apply z))) := by
  induction j generalizing i f with
  | zero =>
    simp only [Nat.add_zero] at he
    subst i
    obtain ⟨_, h, _⟩ := PointReturn.execution p [] z
    cases f <;> rw [table] <;> exact selected _ _ false ⟨_, h⟩
  | succ j ih =>
    cases f with
    | zero => omega
    | succ f =>
      rw [table, List.replicate_succ, List.cons_append]
      exact selected _ _ true (ih (i+1) f (by omega) (by omega))

def liftResult (k : ℕ) :=
  branch (tag false (table k 0 k)) (tag true MatrixCommit.copyBits)

theorem point (p : LiftPath.Path d k) (z : Fin d → ℤ) :
    (liftResult k).Emits (false :: request p z)
      (false :: TapeReplay.encode (some (p.apply z))) :=
  selected _ _ false (tagged false (row p z 0 k d (Nat.zero_add d) p.dimension))

theorem split (k : ℕ) (bs : Bits) : (liftResult k).Emits (true :: bs) (true :: bs) :=
  selected _ _ true (tagged true (MatrixCommit.copy_spec bs))

end FlatnessBits.LayerLiftCode
