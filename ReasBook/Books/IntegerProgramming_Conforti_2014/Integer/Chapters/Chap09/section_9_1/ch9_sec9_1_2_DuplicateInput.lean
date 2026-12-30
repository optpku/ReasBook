/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_FramePair

/-! Retain the original bit string after a self-delimiting copy. Both
copies are emitted by the same program, including the framing terminator. -/
namespace FlatnessBits.DuplicateInput
open Binary Polynomial

/-- Emit the frame while transferring the input to the right stack. Move
it back to the left and emit each original bit in order. -/
def code : Program :=
  [.pop false 7 1 2, .emit true 3, .emit true 4, .emit false 5, .emit true 6,
   .push true false 0, .push true true 0, .emit false 8,
   .pop true 11 9 10, .push false false 8, .push false true 8,
   .pop false 14 12 13, .emit false 11, .emit true 11, .halt]

private def tick (r : Option (Bits × ℕ)) : Option (Bits × ℕ) := do
  let p ← r
  return (p.1, p.2 + 1)

private theorem output (x acc : Bits) :
    execute code (2 * x.length + 2) ⟨11, x, [], acc⟩ =
      some (acc.reverse ++ x, 2 * x.length + 2) := by
  induction x generalizing acc with
  | nil => rw [List.append_nil]; rfl
  | cons b x ih =>
    let f := 2 * x.length + 2
    have e : execute code (f + 2) ⟨11, b :: x, [], acc⟩ =
        tick (tick (execute code f ⟨11, x, [], b :: acc⟩)) := by cases b <;> rfl
    rw [List.length_cons, show 2 * (x.length + 1) + 2 = f + 2 by unfold f; omega, e]
    unfold f
    rw [ih, List.reverse_cons, List.append_assoc, List.singleton_append]
    rfl

private theorem restore (x r acc : Bits) :
    execute code (2 * x.length + 4 * r.length + 3) ⟨8, x, r, acc⟩ =
      some (acc.reverse ++ r.reverse ++ x, 2 * x.length + 4 * r.length + 3) := by
  induction r generalizing x with
  | nil =>
    have e : execute code (2 * x.length + 2 + 1) ⟨8, x, [], acc⟩ =
        tick (execute code (2 * x.length + 2) ⟨11, x, [], acc⟩) := rfl
    simp only [List.length_nil, mul_zero, add_zero, List.reverse_nil, List.append_nil]
    rw [e, output]
    rfl
  | cons b r ih =>
    let f := 2 * (b :: x).length + 4 * r.length + 3
    have e : execute code (f + 2) ⟨8, x, b :: r, acc⟩ =
        tick (tick (execute code f ⟨8, b :: x, r, acc⟩)) := by cases b <;> rfl
    rw [show 2 * x.length + 4 * (b :: r).length + 3 = f + 2 by
      unfold f; simp only [List.length_cons]; omega, e]
    unfold f
    rw [ih]
    simp [tick]

private theorem duplicate (x r acc : Bits) :
    execute code (8 * x.length + 4 * r.length + 5) ⟨0, x, r, acc⟩ =
      some (acc.reverse ++ frame x ++ r.reverse ++ x, 8 * x.length + 4 * r.length + 5) := by
  induction x generalizing r acc with
  | nil =>
    have e : execute code (4 * r.length + 3 + 2) ⟨0, [], r, acc⟩ =
        tick (tick (execute code (4 * r.length + 3) ⟨8, [], r, false :: acc⟩)) := rfl
    have h := restore [] r (false :: acc)
    simp only [List.length_nil, mul_zero, zero_add] at h ⊢
    rw [e, h, List.reverse_cons]
    rfl
  | cons b x ih =>
    let f := 8 * x.length + 4 * (b :: r).length + 5
    have e : execute code (f + 4) ⟨0, b :: x, r, acc⟩ =
        tick (tick (tick (tick (execute code f ⟨0, x, b :: r, b :: true :: acc⟩)))) := by
      cases b <;> rfl
    rw [show 8 * (b :: x).length + 4 * r.length + 5 = f + 4 by
      unfold f; simp only [List.length_cons]; omega, e]
    unfold f
    rw [ih, frame]
    simp [tick]

theorem execution (x : Bits) :
    run code x (8 * x.length + 5) = some (frame x ++ x, 8 * x.length + 5) := by
  simpa only [run, List.length_nil, List.reverse_nil, List.nil_append, List.append_nil,
    mul_zero, add_zero] using duplicate x [] []

noncomputable def solver : Solver := ⟨code, 8 * X + 5⟩

theorem produces (x : Bits) : solver.Produces x (frame x ++ x) := by
  refine ⟨8 * x.length + 5, ?_⟩
  simpa only [solver, eval_add, eval_mul, eval_X, eval_ofNat] using execution x

end FlatnessBits.DuplicateInput
