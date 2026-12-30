/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_ReadSystem

/-! Count the remainder rounds of Euclidean reduction. This bound only
counts rounds, independently of the instruction cost of each division. -/

namespace FlatnessBits.GcdRounds

def rounds (a b : ℕ) : ℕ :=
  if h : b = 0 then 0 else 1 + rounds b (a % b)
termination_by b
decreasing_by exact Nat.mod_lt _ (Nat.pos_of_ne_zero h)

theorem stop (a : ℕ) : rounds a 0 = 0 := by
  rw [rounds, dif_pos rfl]

theorem step (a b : ℕ) (hb : b ≠ 0) : rounds a b = 1 + rounds b (a % b) := by
  rw [rounds, dif_neg hb]

/-- The second remainder is strictly smaller than half the old divisor. -/
theorem half (b r : ℕ) (hr : 0 < r) (hlt : r < b) : 2 * (b % r) < b := by
  have hq : 1 ≤ b / r := Nat.div_pos hlt.le hr
  have hm : r ≤ r * (b / r) := Nat.le_mul_of_pos_right r hq
  have he := Nat.mod_add_div b r
  have hs := Nat.mod_lt b hr
  omega

theorem bound (a b : ℕ) : rounds a b ≤ 2 * b.size := by
  induction b using Nat.strong_induction_on generalizing a with
  | h b ih =>
    by_cases hb : b = 0
    · rw [hb, stop]
      exact Nat.zero_le _
    have hp := Nat.pos_of_ne_zero hb
    have hs := Nat.size_pos.mpr hp
    rw [step a b hb]
    by_cases hr : a % b = 0
    · rw [hr, stop]
      omega
    have ht := half b _ (Nat.pos_of_ne_zero hr) (Nat.mod_lt a hp)
    have hu : (b % (a % b)).size ≤ b.size - 1 := by
      apply Nat.size_le.mpr
      have h := Nat.lt_size_self b
      rw [show b.size = b.size - 1 + 1 by omega, pow_succ] at h
      omega
    have hi := ih (b % (a % b)) (by omega) (a % b)
    rw [step b _ hr]
    omega

end FlatnessBits.GcdRounds
