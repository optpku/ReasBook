/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_theorem_9_7.BitMachine

/-! A little-endian counter. Keep every high zero so that decrement never
changes the length of the word. Exhaustion includes the empty word. -/
namespace FlatnessBits.CounterBits

def value : Bits → ℕ
  | [] => 0
  | false :: xs => 2 * value xs
  | true :: xs => 2 * value xs + 1

def pred : Bits → Option Bits
  | [] => none
  | true :: xs => some (false :: xs)
  | false :: xs => (pred xs).map (fun ys ↦ true :: ys)

theorem bits (n : ℕ) : value n.bits = n := by
  induction n using Nat.binaryRec' with
  | zero => rfl
  | bit b n h ih =>
    rw [Nat.bits_append_bit n b h]
    cases b <;> simp [value, ih, Nat.bit, two_mul]

theorem zero {xs : Bits} : pred xs = none ↔ value xs = 0 := by
  induction xs with
  | nil => simp [pred, value]
  | cons b xs ih => cases b <;> simp [pred, value, ih]

theorem spec {xs ys : Bits} (h : pred xs = some ys) :
    value xs = value ys + 1 ∧ ys.length = xs.length := by
  induction xs generalizing ys with
  | nil => simp [pred] at h
  | cons b xs ih =>
    cases b with
    | true =>
      simp only [pred, Option.some.injEq] at h
      subst ys
      simp [value]
    | false =>
      rw [pred, Option.map_eq_some_iff] at h
      obtain ⟨zs, hz, rfl⟩ := h
      obtain ⟨hv, hl⟩ := ih hz
      simp only [value, List.length_cons, hl, hv]
      exact ⟨by omega, trivial⟩

end FlatnessBits.CounterBits
