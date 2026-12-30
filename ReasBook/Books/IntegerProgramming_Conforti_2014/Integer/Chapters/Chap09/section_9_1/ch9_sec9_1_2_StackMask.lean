/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_CanonicalStacks
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_StackTrace

/-! The mask returns the multiplicand on its original stack. Neither
the zero seed nor an iteration relies on sharing the input list. -/
namespace FlatnessBits.StackMask
open ReadDigits (trace)

def code (b : Bool) : Program :=
  [.pop false 5 1 2, .emit false 3, .emit b 4, .push true false 0,
   .push true true 0, .pop true 8 6 7, .push false false 5, .push false true 5, .halt]

private def inc (p : Option (Bits × Bits × ℕ)) := do
  let (a, b, t) ← p
  return (a, b, t + 1)

theorem restore (b : Bool) (ys xs acc : Bits) :
    trace (code b) (2 * ys.length + 2) ⟨5, xs, ys, acc⟩ =
      some (acc.reverse, ys.reverse ++ xs, 2 * ys.length + 2) := by
  induction ys generalizing xs with
  | nil => rfl
  | cons x ys ih =>
    let f := 2 * ys.length + 2
    have e : trace (code b) (f + 2) ⟨5, xs, x :: ys, acc⟩ =
        inc (inc (trace (code b) f ⟨5, x :: xs, ys, acc⟩)) := by cases x <;> rfl
    rw [List.length_cons, show 2 * (ys.length + 1) + 2 = f + 2 by unfold f; omega, e]
    unfold f
    rw [ih, List.reverse_cons, List.append_assoc]
    rfl

def mask (b : Bool) (xs : Bits) := xs.map (fun x ↦ b && x)

theorem forward (b : Bool) (xs stack acc : Bits) :
    trace (code b) (5 * xs.length + 2 * stack.length + 3) ⟨0, xs, stack, acc⟩ =
      some (acc.reverse ++ mask b xs, stack.reverse ++ xs, 5 * xs.length + 2 * stack.length + 3) := by
  induction xs generalizing stack acc with
  | nil =>
    have e : trace (code b) (2 * stack.length + 2 + 1) ⟨0, [], stack, acc⟩ =
        inc (trace (code b) (2 * stack.length + 2) ⟨5, [], stack, acc⟩) := rfl
    simp only [List.length_nil, Nat.mul_zero, Nat.zero_add, mask, List.map_nil, List.append_nil]
    rw [e, restore, List.append_nil]
    rfl
  | cons x xs ih =>
    let f := 5 * xs.length + 2 * (x :: stack).length + 3
    have e : trace (code b) (f + 3) ⟨0, x :: xs, stack, acc⟩ =
        inc (inc (inc (trace (code b) f ⟨0, xs, x :: stack, (b && x) :: acc⟩))) := by
      cases b <;> cases x <;> rfl
    rw [List.length_cons, show 5 * (xs.length + 1) + 2 * stack.length + 3 = f + 3 by
      unfold f; rw [List.length_cons]; omega, e]
    unfold f
    rw [ih, List.reverse_cons, List.reverse_cons, List.append_assoc, List.append_assoc]
    rfl

def bounded (b : Bool) (xs : Bits) := trace (code b) (5 * xs.length + 3) ⟨0, xs, [], []⟩

theorem bounded_spec (b : Bool) (xs : Bits) :
    bounded b xs = some (if b then xs else List.replicate xs.length false, xs, 5 * xs.length + 3) := by
  have e : mask b xs = if b then xs else List.replicate xs.length false := by
    induction xs with
    | nil => simp [mask]
    | cons x xs ih =>
      change (b && x) :: mask b xs = _
      rw [ih]
      cases b <;> simp [List.replicate_succ]
  simpa [bounded, e] using forward b xs [] []

/-- Only the termination proof uses a length. Both outputs are
produced by following the program counter to the halt instruction. -/
def run (b : Bool) (xs : Bits) : Option (Bits × Bits × ℕ) :=
  some (StackTrace.walk (code b) ⟨0, xs, [], []⟩
    (StackTrace.terminates (bounded_spec b xs)) 0)

theorem execution (b : Bool) (xs : Bits) :
    run b xs = some (if b then xs else List.replicate xs.length false, xs, 5 * xs.length + 3) := by
  have h := bounded_spec b xs
  unfold bounded at h
  rw [run, StackTrace.simulate _ h, Nat.zero_add]

theorem copy (xs : Bits) :
    run true xs = some (xs, xs, 5 * xs.length + 3) := execution true xs

end FlatnessBits.StackMask
