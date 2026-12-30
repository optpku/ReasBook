/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_RoundedHit

namespace FlatnessBits.Rounded
open scoped Matrix
open Central
open BallSpace BallGain BallBox Columns FlatnessSupport
variable {m n : ℕ}
variable (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)

open Precision

def points (l : ℕ) := path (15 + l * 11) (normalAt A b) (count n l) (initial (Index n) (radiusBits n l))

theorem points_count (l : ℕ) : (points A b l).length = count n l :=
  path_length _ _ _ _

theorem wins_at (hi : (interior (rational_matrix_polyhedron A b)).Nonempty)
    (hc : IsCompact (rational_matrix_polyhedron A b)) (l : ℕ) (hl : bits A b ≤ l) :
    ∃ z ∈ points A b l, Wins A b z := by
  obtain ⟨w,hw,hs⟩ := oracle_box A b hi hc l hl
  have hw' (i) : |w i| + ((2 : ℝ) ^ (15 + l * 11))⁻¹ ≤ 2 ^ (l + 2) := by
    have hu : ((2 : ℝ) ^ (15 + l * 11))⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
    rw [pow_add (2 : ℝ) l 2]
    linarith [hw i,one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := l)]
  have hk : (Fintype.card (Index n) : ℝ) * 2 ^ (l + 2) ≤ 2 ^ radiusBits n l := by
    rw [dimension,radiusBits,pow_add 2 (dim n)]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact_mod_cast (show dim n < 2 ^ dim n from Nat.lt_two_pow_self).le
  have h := forced_hit _ _ _ _ _ _ hw' hk hs
  rw [dimension] at h
  exact h

def compute := Central.encode (best A b (points A b (inputBits A b)))

theorem certified (hi : (interior (rational_matrix_polyhedron A b)).Nonempty)
    (hc : IsCompact (rational_matrix_polyhedron A b)) :
    FrameRounding.Valid A b (compute A b) := by
  obtain ⟨z,hz,hw⟩ := wins_at A b hi hc _ (enough A b)
  apply output
  exact transfer A b z _ hw (monotone A b _ _ _ (Or.inr hz))

end FlatnessBits.Rounded
