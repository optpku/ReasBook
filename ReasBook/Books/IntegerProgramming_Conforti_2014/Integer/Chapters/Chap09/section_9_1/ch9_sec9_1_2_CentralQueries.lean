/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_CentralOracle

namespace FlatnessBits.Central
open scoped Matrix
open BallSpace BallGain BallBox Columns FlatnessSupport
variable {m n : ℕ}
variable (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)

open Precision

def dim (n : ℕ) := n * (n + 1)

theorem dimension (n : ℕ) : Fintype.card (Index n) = dim n := by
  simp [Index,dim]

def radiusBits (n l : ℕ) := dim n + (l + 2)
def count (n l : ℕ) := rounds (dim n) (radiusBits n l) (15 + l * 11)

def queries (l : ℕ) := history (normalAt A b) (count n l) (initial (Index n) (radiusBits n l))

theorem query_count (l : ℕ) : (queries A b l).length = count n l :=
  length _ _ _

theorem hit (hi : (interior (rational_matrix_polyhedron A b)).Nonempty)
    (hc : IsCompact (rational_matrix_polyhedron A b)) (l : ℕ) (hl : bits A b ≤ l) :
    ∃ z ∈ queries A b l, Wins A b z := by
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
  have h := forced _ _ _ _ _ _ hw' hk hs
  rw [dimension] at h
  exact h

end FlatnessBits.Central
