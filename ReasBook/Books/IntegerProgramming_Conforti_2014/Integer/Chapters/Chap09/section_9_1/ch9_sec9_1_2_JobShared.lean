/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_JobProgram

namespace FlatnessBits.JobShared
open BranchSearch Binary Polynomial JobProgram
open DescentShared (share pair raw)
open DescentWriter (put)
open DescentJobs (jobs)
variable {m n : ℕ}

theorem compressed (p : Bits) (xs : List PortBatch.Pair) :
    machine.Emits (share p xs) (put p xs) := by
  cases xs with
  | nil => exact writes [] []
  | cons x xs => exact writes p (x::xs)

/-- No branch cap is passed to the finite program. -/
theorem expanded (A : Matrix (Fin m) (Fin (n+1)) ℚ) (b : Fin m → ℚ)
    (d : Fin (n+1) → ℤ) :
    machine.Emits (raw A b d) (jobs A b d) := by
  unfold raw jobs
  cases Projection.extrema A b d with
  | none => exact compressed [] []
  | some lu =>
    obtain ⟨l,u⟩ := lu
    let c := makeCut d l u
    have h := compressed (ResidualPath.rows c.D)
      ((LayerSlices.allowed c c.levels).map (pair c A b))
    rw [put,List.flatMap_map] at h
    exact h

def dispatch (f : BitRoutine) := machine.seq f

theorem delivered (A : Matrix (Fin m) (Fin (n+1)) ℚ) (b : Fin m → ℚ)
    (d : Fin (n+1) → ℤ) {f : BitRoutine} {z : Bits}
    (h : f.Emits (jobs A b d) z) :
    (dispatch f).Emits (raw A b d) z :=
  BitRoutine.chain (expanded A b d) h

theorem agreement (A : Matrix (Fin m) (Fin (n+1)) ℚ) (b : Fin m → ℚ)
    (d : Fin (n+1) → ℤ) :
    (IndexedCode.compute machine (raw A b d)).map Prod.fst =
      (LevelSerial.run (raw A b d)).map Prod.fst := by
  obtain ⟨t,ht,_,_⟩ := IndexedCode.measured (expanded A b d)
  obtain ⟨u,hu,_,_⟩ := LevelJobs.serialized A b d
  rw [ht,hu]
  rfl

end FlatnessBits.JobShared
