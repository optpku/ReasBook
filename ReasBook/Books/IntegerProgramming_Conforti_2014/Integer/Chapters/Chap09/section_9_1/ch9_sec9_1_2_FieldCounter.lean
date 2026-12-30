/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_JobShared

namespace FlatnessBits.FieldCounter
open LevelCounter LevelMarks

abbrev Tape := Option (QueueFields.Output × ℕ)

def extend (g : ℕ) (a : ℤ) (t : ℕ) (tail : Tape) : Tape := do
  let x ← field g a
  let (y,u) ← tail
  return (QueueFields.cat x y,t+u)

/-- Produce the marked word in the interval traversal itself. The second
counter includes the unsuccessful final test. No list of indices is built. -/
def stream (c : Counter) (g : ℕ) (a b : ℤ) : Tape :=
  match _h : c.next a b with
  | none => none
  | some (none,t) => some (RoutineRun.attach [] [],t)
  | some (some j,t) => extend g a t (stream c g j b)
termination_by span a b
decreasing_by
  obtain ⟨ha,hj⟩ := c.follows _h
  unfold span
  omega

def markAll (g : ℕ) (r : Option (List ℤ × ℕ)) : Tape := do
  let (js,t) ← r
  let y ← emit g js
  return (y,t)

theorem prepend (g : ℕ) (a : ℤ) (t : ℕ) (r : Option (List ℤ × ℕ)) :
    extend g a t (markAll g r) =
      markAll g (do
        let (js,u) ← r
        return (a :: js,t+u)) := by
  cases r with
  | none => unfold extend; cases field g a <;> rfl
  | some z =>
    obtain ⟨js,u⟩ := z
    simp only [markAll,extend,emit,Option.bind_eq_bind,Option.bind_some,Option.pure_def]
    cases field g a <;> cases emit g js <;> rfl

theorem fusion (c : Counter) (g : ℕ) (a b : ℤ) :
    stream c g a b = markAll g (loop c a b) := by
  rw [stream,loop]
  split
  · split <;> first | rfl | grind
  · rename_i t h
    split
    · grind
    · rename_i u e
      have he : t = u := by grind
      rw [he]
      rfl
    · grind
  · rename_i j t h
    rw [fusion c g j b,prepend]
    split <;> grind
termination_by span a b
decreasing_by
  rename_i j t h
  obtain ⟨ha,hj⟩ := c.follows h
  unfold span
  omega

end FlatnessBits.FieldCounter
