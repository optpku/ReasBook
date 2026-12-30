/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_FrameLedger

/-! Preserve the exit address of the bit machine along with both stacks.
The exit proof is erased, and execution follows the instructions to halt. -/
namespace FlatnessBits.StackExit
open TotalRun
variable {p : Program} {s : Config}

def trace (p : Program) : ℕ → Config → Option (Config × ℕ)
  | 0,_ => none
  | f+1,s => do
    let i ← p[s.pc]?
    match advance s i with
    | none => return (s,1)
    | some u =>
      let (v,t) ← trace p f u
      return (v,t+1)

theorem projects {f t : ℕ} {v : Config} (h : trace p f s = some (v,t)) :
    execute p f s = some (v.written.reverse,t) := by
  induction f generalizing s t with
  | zero => contradiction
  | succ f ih =>
    rw [trace] at h
    obtain ⟨i,hi,he⟩ := Option.bind_eq_some_iff.mp h
    rw [execute,hi]
    simp only [Option.bind_eq_bind,Option.bind_some]
    cases ha : advance s i with
    | none =>
      rw [ha] at he
      cases he;rfl
    | some u =>
      rw [ha] at he
      obtain ⟨⟨w,j⟩,hw,eq⟩ := Option.bind_eq_some_iff.mp he
      cases eq
      simp only [ih hw,Option.bind_some,Option.pure_def]

def follow (p : Program) (s : Config) (h : Terminates p s) (a : ℕ) : Config × ℕ :=
  match hi : p[s.pc]? with
  | none => (FrameCursor.within h hi).elim
  | some i =>
    match ha : advance s i with
    | none => (s,a+1)
    | some u => follow p u (FrameCursor.later h hi ha) (a+1)
termination_by rank h
decreasing_by exact decrease h hi ha _

theorem agrees {f t : ℕ} {v : Config} (h : Terminates p s) (he : trace p f s = some (v,t))
    (a : ℕ) : follow p s h a = (v,a+t) := by
  induction f generalizing s t a with
  | zero => contradiction
  | succ f ih =>
    rw [trace] at he
    obtain ⟨i,hi,he⟩ := Option.bind_eq_some_iff.mp he
    rw [follow]
    split <;> rename_i e <;> rw [hi] at e <;> cases e
    split
    · rename_i ha
      rw [ha] at he; cases he; rfl
    · rename_i u ha
      rw [ha] at he
      obtain ⟨⟨w,j⟩,hw,eq⟩ := Option.bind_eq_some_iff.mp he
      cases eq
      rw [ih _ hw,Nat.add_assoc,Nat.add_comm 1]

end FlatnessBits.StackExit
