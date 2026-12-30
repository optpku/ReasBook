/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_WordMagnitude
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_WordZero

/-! Normalize the denominator sign on two's-complement words. A zero
denominator has a separate successful receipt with no output pair. -/
namespace FlatnessBits.DenSign
open Binary

def run (x y : Bits) : Option (Option (Bits × Bits) × ℕ) := do
  let (negative, den, t) ← WordMagnitude.run y
  let (zero, u) ← WordZero.test den
  let (opposite, v) ← WordMagnitude.neg x
  return ((if zero then none else some ((if negative then opposite else x), den)), t + u + v)

def cost (w : ℕ) := 6 * w + 10

theorem execution (w : ℕ) (a b : ℤ) (hb : EncodingSize.integer b ≤ w) :
    run (word w a) (word w b) = some ((if b = 0 then none
      else some (word w (if b < 0 then -a else a), word w (b.natAbs : ℤ))), cost w) := by
  have h : b.natAbs.size + 1 ≤ w := by rw [EncodingSize.integer_eq] at hb; omega
  have hc : WordMagnitude.cost w + (w + 3) + WordMagnitude.negCost w = cost w := by
    unfold cost WordMagnitude.cost WordMagnitude.negCost
    omega
  simp only [run, WordMagnitude.execution w b hb, WordZero.execution w b.natAbs h,
    WordMagnitude.neg_all, Option.bind_eq_bind, Option.bind, Option.pure_def,
    decide_eq_true_eq, Int.natAbs_eq_zero, hc]
  split_ifs <;> rfl

theorem value (a b : ℤ) :
    Rat.divInt (if b < 0 then -a else a) (b.natAbs : ℤ) = Rat.divInt a b := by
  by_cases h : b < 0
  · simp [h, abs_of_neg h]
  · simp [h, abs_of_nonneg (le_of_not_gt h)]

end FlatnessBits.DenSign
