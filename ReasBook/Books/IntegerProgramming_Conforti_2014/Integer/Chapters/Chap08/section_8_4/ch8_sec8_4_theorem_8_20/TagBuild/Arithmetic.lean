/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap08.section_8_4.ch8_sec8_4_theorem_8_20.Assembly.Run
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap08.section_8_4.ch8_sec8_4_theorem_8_20.Control.Digits

/-! Canonical low-bit-first registers. Carries and borrows are in {0,1}.
Only positions in the short label ranges use unary zero/succ counters. -/
namespace CuttingStockProblem.Cells820.TagBuild
open BitRun
abbrev enc := Control.word

theorem enc_bits (x : ℕ) : enc x = x.bits := by
  induction x using Nat.binaryRec' with
  | zero => exact (Control.word_nil 0).mpr rfl
  | bit b x h ih =>
    rw [Nat.bits_append_bit x b h]
    change Control.word _ = _
    rw [Control.word]
    cases b <;> simp [Nat.bit, ← ih, enc] <;> grind

def plusW (x y : Word) : Work Word :=
  let t := Control.ripple x y 0
  ⟨t.1,t.2⟩

lemma plus_spec (x y w : ℕ) (hx : x < 2^w) (hy : y < 2^w) :
    (plusW (enc x) (enc y)).out = enc (x+y) ∧ (plusW (enc x) (enc y)).steps ≤ w+1 := by
  obtain ⟨e,c⟩ := Control.add_spec x y 0 (by decide) w hx hy
  simp only [plusW, enc, Control.ripple_eq x y 0 (by decide), e, Nat.add_zero, true_and]
  exact c

@[simp] lemma plus_out (x y : ℕ) : (plusW (enc x) (enc y)).out = enc (x+y) :=
  (plus_spec x y (max x y) (lt_of_le_of_lt (le_max_left _ _) Nat.lt_two_pow_self)
    (lt_of_le_of_lt (le_max_right _ _) Nat.lt_two_pow_self)).1

/-- On underflow discard all lower bits and set the flag to false. -/
def borrow : Word → Word → ℕ → Work (Word × Bool)
  | [],y,c => pure ([], decide (y = [] ∧ c = 0))
  | b::xs,y,c => do
    let t := Control.bit y + c
    let u := Control.bit [b]
    let r ← borrow xs y.tail (if u < t then 1 else 0)
    return (if r.2 then Control.write ((u+2-t)%2) r.1 else [], r.2)

theorem borrow_spec (x y c w : ℕ) (hc : c ≤ 1) (hx : x < 2^w) :
    (borrow (enc x) (enc y) c).out = (enc (x-(y+c)),decide (y+c ≤ x)) ∧
    (borrow (enc x) (enc y) c).steps ≤ 2*w+1 := by
  induction w generalizing x y c
  all_goals
    by_cases hz : x = 0
    · subst x
      simp [enc,(Control.word_nil 0).mpr rfl,borrow]
  · simp at hx; contradiction
  · rename_i w ih
    rw [pow_succ] at hx
    let a := if x%2 < y%2+c then 1 else 0
    obtain ⟨e,h⟩ := ih (x/2) (y/2) a (by unfold a; split <;> decide) (by omega)
    have hh : enc x = decide (x%2 = 1) :: enc (x/2) := by
      unfold enc; rw [Control.word,if_neg hz]
    have bb : Control.bit [decide (x%2 = 1)] = x%2 := by
      by_cases h' : x%2 = 1
      · simp [h',Control.bit]
      · simp [show x%2 = 0 by omega,Control.bit]
    have h₁ : Control.bit (enc y) = y%2 := Control.bit_word y
    have h₂ : (enc y).tail = enc (y/2) := Control.tail_word y
    rw [hh,borrow]
    simp only [bb,h₁,h₂,bind_out,pure_out,bind_steps,pure_steps,← show a = (if x%2 < y%2+c then 1 else 0) from rfl,e]
    constructor
    · have hf : y/2+a ≤ x/2 ↔ y+c ≤ x := by unfold a; split <;> omega
      simp only [hf,decide_eq_true_eq]
      split
      · rw [Control.write_word _ _ (by omega)]
        congr 2
        unfold a; split <;> omega
      · rw [show x-(y+c) = 0 by omega]
        exact Prod.ext ((Control.word_nil 0).mpr rfl).symm rfl
    · omega

def minusW (x y : Word) : Work Word := do return (← borrow x y 0).1
def leW (x y : Word) : Work Bool := do return (← borrow y x 0).2

@[simp] lemma minus_out (x y : ℕ) : (minusW (enc x) (enc y)).out = enc (x-y) := by
  simp only [minusW,bind_out,pure_out,(borrow_spec x y 0 x (by decide) Nat.lt_two_pow_self).1,
    Nat.add_zero]

@[simp] lemma le_out (x y : ℕ) : (leW (enc x) (enc y)).out = decide (x ≤ y) := by
  simp only [leW,bind_out,pure_out,(borrow_spec y x 0 y (by decide) Nat.lt_two_pow_self).1,
    Nat.add_zero]

lemma minus_steps (x y w : ℕ) (hx : x < 2^w) : (minusW (enc x) (enc y)).steps ≤ 2*w+3 := by
  have := (borrow_spec x y 0 w (by decide) hx).2
  simp only [minusW,bind_steps,pure_steps]; omega

lemma le_steps (x y w : ℕ) (hy : y < 2^w) : (leW (enc x) (enc y)).steps ≤ 2*w+3 := by
  have := (borrow_spec y x 0 w (by decide) hy).2
  simp only [leW,bind_steps,pure_steps]; omega

end CuttingStockProblem.Cells820.TagBuild
