/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_5.ch9_sec9_5_exercise_9_10_Word

/-! A single two-stack program for fixed-width addition. The first operand
is framed MSB first, followed by the second operand LSB first. The input
format is internal to reconstruction. Every pop, push, emit and halt is charged. -/
namespace FlatnessBits.Binary

def frame : Bits → Bits
  | [] => [false]
  | b :: bs => true :: b :: frame bs

def addInput (x y : Bits) : Bits := frame x.reverse ++ y

/-- Locations 0–3 load the right stack. Locations 4 and 5 distinguish the
carry, 6–8 the partial sum, and 9–12 the sum of three bits. -/
def addProgram : Program :=
  [.pop false 14 4 1, .pop false 14 2 3, .push true false 0, .push true true 0,
   .pop true 13 6 7, .pop true 13 7 8,
   .pop false 14 9 10, .pop false 14 10 11, .pop false 14 11 12,
   .emit false 4, .emit true 4, .emit false 5, .emit true 5, .halt]

def addCost (w : ℕ) := 6 * w + 3
def add (x y : Bits) := run addProgram (addInput x y) (addCost x.length)

private def carryPC (c : Bool) := if c then 5 else 4
private def carryVal (c : Bool) : ℤ := if c then 1 else 0
private def digit (a b c : Bool) : Bool := (a ^^ b) ^^ c
private def next (a b c : Bool) : Bool := (a && b) || (c && (a || b))

private theorem sum_digit (x y : ℤ) (c : Bool) :
    low (x + y + carryVal c) = digit (low x) (low y) c ∧
    (x + y + carryVal c) / 2 =
      x / 2 + y / 2 + carryVal (next (low x) (low y) c) := by
  cases c <;> by_cases hx : x % 2 = 1 <;> by_cases hy : y % 2 = 1 <;>
    simp [low, hx, hy, digit, next, carryVal] <;> omega

private def tick (r : Option (Bits × ℕ)) : Option (Bits × ℕ) := do
  let a ← r
  return (a.1, a.2 + 1)

private theorem step (a b c : Bool) (xs ys acc out : Bits) (f k : ℕ)
    (h : execute addProgram f
        ⟨carryPC (next a b c), ys, xs, digit a b c :: acc⟩ = some (out, k)) :
    execute addProgram (f + 3) ⟨carryPC c, b :: ys, a :: xs, acc⟩ = some (out, k + 3) := by
  have he : execute addProgram (f + 3) ⟨carryPC c, b :: ys, a :: xs, acc⟩ =
      tick (tick (tick (execute addProgram f
        ⟨carryPC (next a b c), ys, xs, digit a b c :: acc⟩))) := by
    cases a <;> cases b <;> cases c <;> rfl
  rw [he, h]
  rfl

private theorem add_loop (w : ℕ) (x y : ℤ) (c : Bool) (acc : Bits) :
    execute addProgram (3 * w + 2) ⟨carryPC c, word w y, word w x, acc⟩ =
      some (acc.reverse ++ word w (x + y + carryVal c), 3 * w + 2) := by
  induction w generalizing x y c acc with
  | zero =>
    simp only [word, List.append_nil]
    cases c <;> rfl
  | succ w ih =>
    rw [show 3 * (w + 1) + 2 = 3 * w + 2 + 3 by omega, word, word, word,
      (sum_digit x y c).1, (sum_digit x y c).2]
    apply step
    simpa only [List.reverse_cons, List.append_assoc, List.singleton_append] using
      ih (x/2) (y/2) (next (low x) (low y) c) (digit (low x) (low y) c :: acc)

private theorem load (xs ys stack out : Bits) (f k : ℕ)
    (h : execute addProgram f ⟨4, ys, xs.reverse ++ stack, []⟩ = some (out, k)) :
    execute addProgram (f + 1 + 3 * xs.length) ⟨0, frame xs ++ ys, stack, []⟩ =
      some (out, k + 1 + 3 * xs.length) := by
  induction xs generalizing stack with
  | nil =>
    simp only [List.reverse_nil, List.nil_append] at h
    simp only [List.length_nil, mul_zero, Nat.add_zero, execute]
    change (do let r ← execute addProgram f ⟨4, ys, stack, []⟩; pure (r.1, r.2 + 1)) = _
    rw [h]; rfl
  | cons b xs ih =>
    rw [List.reverse_cons, List.append_assoc, List.singleton_append] at h
    have ht := ih (b :: stack) h
    rw [List.length_cons, Nat.mul_succ, ← Nat.add_assoc, ← Nat.add_assoc]
    have he : execute addProgram (f + 1 + 3 * xs.length + 3)
        ⟨0, frame (b :: xs) ++ ys, stack, []⟩ =
        tick (tick (tick (execute addProgram (f + 1 + 3 * xs.length)
          ⟨0, frame xs ++ ys, b :: stack, []⟩))) := by cases b <;> rfl
    rw [he, ht]
    rfl

theorem add_word (w : ℕ) (x y : ℤ) :
    add (word w x) (word w y) = some (word w (x + y), addCost w) := by
  have h := add_loop w x y false []
  have hl := load (word w x).reverse (word w y) [] (word w (x + y)) (3 * w + 2) (3 * w + 2)
    (by simpa [carryPC, carryVal] using h)
  rw [List.length_reverse, word_length, show 3 * w + 2 + 1 + 3 * w = addCost w by unfold addCost; omega] at hl
  unfold add
  rw [word_length]
  exact hl

theorem add_too_short (w : ℕ) (x y : ℤ) {f : ℕ} (hf : f < addCost w) :
    run addProgram (addInput (word w x) (word w y)) f = none := by
  have he := add_word w x y
  rw [add, word_length] at he
  cases h : run addProgram (addInput (word w x) (word w y)) f with
  | none => rfl
  | some v =>
    obtain rfl := run_unique h he
    exact False.elim ((not_le.mpr hf) (cost_bounds h).2.1)

end FlatnessBits.Binary
