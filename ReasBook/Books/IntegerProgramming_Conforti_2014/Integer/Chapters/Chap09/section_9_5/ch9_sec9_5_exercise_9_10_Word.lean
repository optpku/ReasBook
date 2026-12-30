/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_theorem_9_7.BitMachine

/-! Fixed-width intermediate words for the integer arithmetic of (9.9).
Bits are in increasing order of significance. -/
namespace FlatnessBits.Binary

def low (x : ℤ) : Bool := decide (x % 2 = 1)

def word : ℕ → ℤ → Bits
  | 0, _ => []
  | w + 1, x => low x :: word w (x / 2)

@[simp] theorem word_length (w : ℕ) (x : ℤ) : (word w x).length = w := by
  induction w generalizing x <;> simp [word, *]

end FlatnessBits.Binary
