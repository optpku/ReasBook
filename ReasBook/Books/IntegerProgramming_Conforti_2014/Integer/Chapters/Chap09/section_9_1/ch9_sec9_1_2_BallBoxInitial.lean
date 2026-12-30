/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_BallObjectiveCost

/-! A small full box of direct images at the feasible vertex mean. The
mean is used only to lower bound the size of a set, never by the oracle. -/
namespace FlatnessBits.BallBox
open Columns FlatnessSupport BallGain Precision
open scoped Matrix
variable {m n : ℕ}
variable (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)

noncomputable def mean := fun j => (VertexMean.center A b j : ℝ)

theorem initial (hi : (interior (rational_matrix_polyhedron A b)).Nonempty)
    (hc : IsCompact (rational_matrix_polyhedron A b))
    (V : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ)
    (hV : ∀ j k, |V j k| ≤ mesh (cap A b))
    (hv : ∀ j, |v j - mean A b j| ≤ mesh (cap A b)) :
    directAffineEuclideanBall V v ⊆ rational_matrix_polyhedron A b := by
  let K := cap A b
  let R := A.map (Rat.castHom ℝ)
  let s := (fun i => (b i : ℝ)) - R *ᵥ mean A b
  have hK : 1 ≤ K := by unfold K; linarith [two A b]
  have hn : (n : ℝ) + 2 ≤ K := (dims A b).2
  have hn' : (n : ℝ) ≤ K := by linarith
  have eq (i) : s i = ((b i - (A *ᵥ VertexMean.center A b) i : ℚ) : ℝ) := by
    simp [s,R,mean,Matrix.mulVec,dotProduct]
  have hs (i) : 0 ≤ s i := by
    rw [eq]
    exact Rat.cast_nonneg.mpr (sub_nonneg.mpr (VertexMean.feasible A b hi hc i))
  rw [BallCut.feasible_iff]
  dsimp only
  intro i
  by_cases hz : A i = 0
  · have hR : R i = 0 := by ext; simp [R,hz]
    have he : (R * V) i = 0 := by ext; simp [Matrix.mul_apply,hR]
    change euclideanNorm ((R * V) i) ≤ (b i : ℝ) - (R *ᵥ v) i
    simpa [s,he,hR,Matrix.mulVec,dotProduct,euclideanNorm] using hs i
  have hlo : 1 ≤ K * s i := by
    have hp : (2 : ℝ) ^ InitialCenter.exponent A b ≤ K :=
      pow_le_pow_right₀ (by norm_num) (Nat.le_add_right _ 2)
    apply le_trans _ (mul_le_mul_of_nonneg_right hp (hs i))
    rw [eq]
    exact_mod_cast InitialBalls.quantitative A b hi hc i hz
  have hr : ∀ j, |R i j| ≤ K := (inputs A b).1 i
  apply inside hK (by linarith : (n : ℝ) + 1 ≤ K) 0 _ hlo
    (by simpa [euclideanNorm] using hs i)
  · unfold s
    rw [Pi.sub_apply,sub_sub_sub_cancel_left,abs_sub_comm]
    exact row_error hK hn' (R i) v (mean A b) hr hv
  · intro j
    simp only [Pi.zero_apply,mul_zero,sub_zero]
    have ht := row_error hK hn' (R i) (fun k => V k j) 0 hr (fun k => by simpa using hV k j)
    rw [dotProduct_zero,sub_zero] at ht
    exact ht

end FlatnessBits.BallBox
