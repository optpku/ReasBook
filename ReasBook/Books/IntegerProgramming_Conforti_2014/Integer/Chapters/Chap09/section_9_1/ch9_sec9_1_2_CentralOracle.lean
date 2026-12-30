/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_CentralWinner

namespace FlatnessBits.Central
open scoped Matrix
open BallSpace BallGain BallBox Columns FlatnessSupport
variable {m n : ℕ}
variable (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)

open BallCut Precision

theorem better (u : Space n ℝ) (hu : Preserved A b (mat u) (vec u))
    (z : Space n ℚ) (hz : ¬ Wins A b z) :
    col (normalAt A b z) ⬝ᵥ (u - col z) < 0 := by
  have he : mat (col z) = realMat (mat z) := by
    ext i j
    by_cases h : i < j <;> simp [mat,col,realMat,h]
  rw [dotProduct_sub,sub_neg]
  unfold normalAt col
  rw [BallSpace.evaluate,BallSpace.evaluate]
  change _ < score _ (mat (col z)) (col (vec z))
  rw [he]
  exact improves A b _ _ hu z hz

theorem oracle_box (hi : (interior (rational_matrix_polyhedron A b)).Nonempty)
    (hc : IsCompact (rational_matrix_polyhedron A b))
    (l : ℕ) (hl : bits A b ≤ l) :
    ∃ w : Space n ℝ, (∀ i, |w i| ≤ 2 * 2 ^ l) ∧
      Separates (normalAt A b) (Wins A b) w (((2 : ℝ) ^ (15 + l * 11))⁻¹) := by
  obtain ⟨w,hb,hu⟩ := region A b hi hc
  have he : ((2 : ℝ) ^ (15 + l * 11))⁻¹ ≤ width A b := by
    rw [width_eq]
    unfold BallBox.exponent
    gcongr
    norm_num
  refine ⟨w,fun i => (hb i).trans ?_,?_⟩
  · unfold cap
    gcongr
    norm_num
  intro z hz
  have ha (x : Space n ℝ) (h : ∀ i, |x i - w i| ≤ ((2 : ℝ) ^ (15 + l * 11))⁻¹) :=
    better A b x (hu x (fun i => (h i).trans he)) z hz
  refine ⟨?_,fun x hx => (ha x hx).le⟩
  intro h0
  have h := ha w (by intro i; rw [sub_self,abs_zero]; positivity)
  have hz' : col (normalAt A b z) = 0 := by ext; simp [h0,col]
  simpa [hz'] using h

end FlatnessBits.Central
