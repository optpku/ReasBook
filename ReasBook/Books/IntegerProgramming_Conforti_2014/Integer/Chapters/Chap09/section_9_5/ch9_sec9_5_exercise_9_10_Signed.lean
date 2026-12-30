/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_5.ch9_sec9_5_exercise_9_10_Word

/-! The high bit of a little-endian two's-complement word has negative
weight. At every earlier position, the remaining signed word is doubled. -/
namespace FlatnessBits.Binary

def decode : Bits → ℤ
  | [] => 0
  | b :: rest =>
    if rest.isEmpty then (if b then -1 else 0)
    else (if b then 1 else 0) + 2 * decode rest

theorem decode_word_range (k : ℕ) (z : ℤ)
    (hl : -(2 : ℤ) ^ k ≤ z) (hu : z < (2 : ℤ) ^ k) :
    decode (word (k + 1) z) = z := by
  induction k generalizing z with
  | zero =>
    rw [pow_zero] at hl hu
    have h : z = -1 ∨ z = 0 := by omega
    rcases h with rfl | rfl <;> decide
  | succ k ih =>
    rw [pow_succ] at hl hu
    have h := ih (z / 2) (by omega) (by omega)
    have he : (word (k + 1) (z / 2)).isEmpty = false := by
      rw [word]
      rfl
    rw [word, decode, he, h]
    simp only [Bool.false_eq_true, ↓reduceIte, low, decide_eq_true_eq]
    split <;> omega

theorem decode_word (w : ℕ) (z : ℤ) (h : EncodingSize.integer z ≤ w) :
    decode (word w z) = z := by
  rw [EncodingSize.integer_eq] at h
  cases w with
  | zero => omega
  | succ k =>
    have h₁ : z.natAbs < 2^k := Nat.size_le.mp (by omega)
    have h₂ : (z.natAbs : ℤ) < (2 : ℤ) ^ k := by exact_mod_cast h₁
    exact decode_word_range k z (by omega) (by omega)

end FlatnessBits.Binary
