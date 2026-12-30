/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_5.ch9_sec9_5_exercise_9_10_Adder
import Mathlib.Tactic.Ring

/-! Addition on two stacks, both operands presented in little-endian order.
Each round temporarily moves the tail of the first word to the other stack,
consumes the next bit of the second word, emits the result bit and rebuilds
the frame. No reversal of either input word is needed outside the machine. -/
namespace FlatnessBits.FrameAdder
open Binary

/-- Registers 0–3 read the head with the incoming carry. Instructions 4–15
move the tail with the partial sum in control. Instructions 16–24 read the
other bit, emit, and push the end marker. Instructions 25–32 restore the
frame. Instruction 33 halts. The invalid address 34 rejects malformed reads. -/
def code : Program :=
  [.pop false 34 33 2, .pop false 34 33 3,
   .pop false 34 4 5, .pop false 34 5 6,
   .pop false 34 16 7, .pop false 34 17 8, .pop false 34 18 9,
   .pop false 34 10 11, .pop false 34 12 13, .pop false 34 14 15,
   .push true false 4, .push true true 4,
   .push true false 5, .push true true 5,
   .push true false 6, .push true true 6,
   .pop false 34 19 20, .pop false 34 20 21, .pop false 34 21 22,
   .emit false 23, .emit true 23, .emit false 24, .emit true 24,
   .push false false 25, .push false false 26,
   .pop true 0 27 28, .pop true 1 29 30,
   .push false false 31, .push false true 31,
   .push false false 32, .push false true 32,
   .push false true 25, .push false true 26, .halt]

def budget (w : ℕ) := 3 * w * w + 4 * w + 2

def add (x y : Bits) := run code (frame x ++ y) (budget x.length)

private def start (c : Bool) : ℕ := if c then 1 else 0
private def forward (a c : Bool) : ℕ := if c then (if a then 6 else 5) else (if a then 5 else 4)
private def back (c : Bool) : ℕ := if c then 26 else 25
private def carry (c : Bool) : ℤ := if c then 1 else 0
private def digit (a b c : Bool) : Bool := (a ^^ b) ^^ c
private def next (a b c : Bool) : Bool := (a && b) || (c && (a || b))

private theorem sum_digit (x y : ℤ) (c : Bool) :
    low (x + y + carry c) = digit (low x) (low y) c ∧
    (x + y + carry c) / 2 = x / 2 + y / 2 + carry (next (low x) (low y) c) := by
  cases c <;> by_cases hx : x % 2 = 1 <;> by_cases hy : y % 2 = 1 <;>
    simp [low, hx, hy, digit, next, carry] <;> omega

private def tick (r : Option (Bits × ℕ)) : Option (Bits × ℕ) := do
  let a ← r
  return (a.1, a.2 + 1)

private theorem restore (c : Bool) (xs zs ys acc out : Bits) (t : ℕ)
    (h : execute code t ⟨start c, frame (xs.reverse ++ zs) ++ ys, [], acc⟩ = some (out, t)) :
    execute code (t + 1 + 3 * xs.length) ⟨back c, frame zs ++ ys, xs, acc⟩ =
      some (out, t + 1 + 3 * xs.length) := by
  induction xs generalizing zs with
  | nil =>
    simp only [List.reverse_nil, List.nil_append] at h
    have e : execute code (t + 1) ⟨back c, frame zs ++ ys, [], acc⟩ =
        tick (execute code t ⟨start c, frame zs ++ ys, [], acc⟩) := by cases c <;> rfl
    rw [List.length_nil, mul_zero, Nat.add_zero, e, h]
    rfl
  | cons b xs ih =>
    rw [List.reverse_cons, List.append_assoc, List.singleton_append] at h
    have e : execute code (t + 1 + 3 * xs.length + 3) ⟨back c, frame zs ++ ys, b :: xs, acc⟩ =
        tick (tick (tick (execute code (t + 1 + 3 * xs.length)
          ⟨back c, frame (b :: zs) ++ ys, xs, acc⟩))) := by cases c <;> cases b <;> rfl
    rw [List.length_cons, Nat.mul_succ, ← Nat.add_assoc, e, ih _ h]
    rfl

private theorem transfer (a b c : Bool) (xs zs ys acc out : Bits) (t : ℕ)
    (h : execute code t
      ⟨back (next a b c), frame [] ++ ys, xs.reverse ++ zs, digit a b c :: acc⟩ = some (out, t)) :
    execute code (t + 4 + 3 * xs.length)
      ⟨forward a c, frame xs ++ (b :: ys), zs, acc⟩ = some (out, t + 4 + 3 * xs.length) := by
  induction xs generalizing zs with
  | nil =>
    simp only [List.reverse_nil, List.nil_append] at h
    have e : execute code (t + 4) ⟨forward a c, frame [] ++ (b :: ys), zs, acc⟩ =
        tick (tick (tick (tick (execute code t
          ⟨back (next a b c), frame [] ++ ys, zs, digit a b c :: acc⟩)))) := by
      cases a <;> cases b <;> cases c <;> rfl
    rw [List.length_nil, mul_zero, Nat.add_zero, e, h]
    rfl
  | cons d xs ih =>
    rw [List.reverse_cons, List.append_assoc, List.singleton_append] at h
    have e : execute code (t + 4 + 3 * xs.length + 3)
        ⟨forward a c, frame (d :: xs) ++ (b :: ys), zs, acc⟩ =
        tick (tick (tick (execute code (t + 4 + 3 * xs.length)
          ⟨forward a c, frame xs ++ (b :: ys), d :: zs, acc⟩))) := by
      cases a <;> cases c <;> cases d <;> rfl
    rw [List.length_cons, Nat.mul_succ, ← Nat.add_assoc, e, ih _ h]
    rfl

private theorem round_step (a b c : Bool) (xs ys acc out : Bits) (t : ℕ)
    (h : execute code t ⟨start (next a b c), frame xs ++ ys, [], digit a b c :: acc⟩ =
        some (out, t)) :
    execute code (t + 1 + 3 * xs.length + 4 + 3 * xs.length + 2)
        ⟨start c, frame (a :: xs) ++ (b :: ys), [], acc⟩ =
      some (out, t + 1 + 3 * xs.length + 4 + 3 * xs.length + 2) := by
  have h₁ := restore (next a b c) xs.reverse [] ys (digit a b c :: acc) out t
    (by simpa only [List.reverse_reverse, List.append_nil] using h)
  rw [List.length_reverse] at h₁
  have h₂ := transfer a b c xs [] ys acc out _ (by rw [List.append_nil]; exact h₁)
  let s := t + 1 + 3 * xs.length + 4 + 3 * xs.length
  have e : execute code (s + 2) ⟨start c, frame (a :: xs) ++ (b :: ys), [], acc⟩ =
      tick (tick (execute code s ⟨forward a c, frame xs ++ (b :: ys), [], acc⟩)) := by
    cases c <;> cases a <;> rfl
  rw [e, h₂]
  rfl

private theorem loop (w : ℕ) (x y : ℤ) (c : Bool) (acc : Bits) :
    execute code (budget w) ⟨start c, frame (word w x) ++ word w y, [], acc⟩ =
      some (acc.reverse ++ word w (x + y + carry c), budget w) := by
  induction w generalizing x y c acc with
  | zero =>
    simp only [word, List.append_nil]
    cases c <;> rfl
  | succ w ih =>
    rw [word, word, word, (sum_digit x y c).1, (sum_digit x y c).2]
    rw [show budget (w + 1) =
        budget w + 1 + 3 * (word w (x / 2)).length + 4 + 3 * (word w (x / 2)).length + 2 by
      rw [word_length]; unfold budget; ring]
    apply round_step
    simpa only [List.reverse_cons, List.append_assoc, List.singleton_append] using
      ih (x/2) (y/2) (next (low x) (low y) c) (digit (low x) (low y) c :: acc)

theorem add_word (w : ℕ) (x y : ℤ) :
    add (word w x) (word w y) = some (word w (x + y), budget w) := by
  unfold add run
  rw [word_length]
  simpa [start, carry] using loop w x y false []

theorem add_too_short (w : ℕ) (x y : ℤ) {f : ℕ} (hf : f < budget w) :
    run code (frame (word w x) ++ word w y) f = none := by
  have he := add_word w x y
  rw [add, word_length] at he
  cases h : run code (frame (word w x) ++ word w y) f with
  | none => rfl
  | some v =>
    obtain rfl := run_unique h he
    exact False.elim ((not_le.mpr hf) (cost_bounds h).2.1)

end FlatnessBits.FrameAdder
