/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap01.section_1_3.ch1_sec1_3_1_definition_1_12
import Mathlib.Data.Rat.Floor

/-! Signed lengths for the integer levels in Exercise 9.10. -/
namespace FlatnessBits.EndpointSize

theorem between {a b j : ℤ} (ha : a ≤ j) (hb : j ≤ b) :
    EncodingSize.integer j ≤ max (EncodingSize.integer a) (EncodingSize.integer b) := by
  simp only [EncodingSize.integer_eq]
  by_cases h : j ≤ 0
  · exact le_max_of_le_left (Nat.add_le_add_right (Nat.size_le_size (show j.natAbs ≤ a.natAbs by
      omega)) 1)
  · exact le_max_of_le_right (Nat.add_le_add_right (Nat.size_le_size (show j.natAbs ≤ b.natAbs by
      omega)) 1)

/-- A monotone integer rounding which fixes integers stays between the
two signed values of the numerator's magnitude. -/
theorem rounded (f : ℚ → ℤ) (hf : Monotone f) (hfix : ∀ z : ℤ, f z = z) (q : ℚ) :
    EncodingSize.integer (f q) ≤ EncodingSize.rational q := by
  have h : (1 : ℚ) ≤ q.den := by exact_mod_cast q.den_pos
  have bound : |q| ≤ ((|q.num| : ℤ) : ℚ) := by
    calc
      |q| = |(q.num : ℚ) / q.den| := by rw [Rat.num_div_den]
      _ = |(q.num : ℚ)| / q.den := by rw [abs_div, abs_of_pos (zero_lt_one.trans_le h)]
      _ ≤ |(q.num : ℚ)| := div_le_self (abs_nonneg _) h
      _ = _ := Int.cast_abs.symm
  obtain ⟨hl, hu⟩ := abs_le.mp bound
  rw [← Int.cast_neg] at hl
  have lo := hf hl
  have hi := hf hu
  rw [hfix] at lo hi
  refine (between lo hi).trans ?_
  simp only [EncodingSize.integer_eq, EncodingSize.rational_eq, Int.natAbs_neg,
    Int.natAbs_abs, max_self]
  omega

theorem floor (q : ℚ) : EncodingSize.integer ⌊q⌋ ≤ EncodingSize.rational q + 1 :=
  Nat.le_succ_of_le (rounded Int.floor Int.floor_mono Int.floor_intCast q)

theorem ceil (q : ℚ) : EncodingSize.integer ⌈q⌉ ≤ EncodingSize.rational q + 1 :=
  Nat.le_succ_of_le (rounded Int.ceil Int.ceil_mono Int.ceil_intCast q)

end FlatnessBits.EndpointSize
