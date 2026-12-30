/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_remark_9_9.Checked

/-! Exact rational test for the width bound in Remark 9.9. Only a given
direction is checked. Nonzeroness is a separate condition. -/
namespace FlatnessBits.WidthFourth
open scoped Matrix
open FlatnessSupport Columns
variable {n : ℕ}

def energy (B : Shape n) (d : Fin n → ℤ) : ℚ :=
  ∑ i, ((B.transpose *ᵥ (fun j ↦ (d j : ℚ))) i) ^ 2

def small (B : Shape n) (d : Fin n → ℤ) : Bool :=
  decide (16 * (energy B d) ^ 2 ≤ (n : ℚ) ^ 4 * 2 ^ (n * (n - 1)))

theorem energy_eq (C : Shape n) (d : Fin n → ℤ) (hc : IsUnit C.det) :
    (energy (Checked.shapeInverse C) d : ℝ) =
      (euclideanNorm (((C.map (Rat.castHom ℝ)).transpose)⁻¹ *ᵥ (Int.cast ∘ d))) ^ 2 := by
  have hinv : (C.map (Rat.castHom ℝ))⁻¹ = (C⁻¹).map (Rat.castHom ℝ) := by
    apply Matrix.inv_eq_right_inv
    let f : Matrix (Fin n) (Fin n) ℚ →+* Matrix (Fin n) (Fin n) ℝ :=
      (Rat.castHom ℝ).mapMatrix
    change f C * f (C⁻¹) = 1
    rw [← map_mul, Matrix.mul_nonsing_inv _ hc, map_one]
  rw [Checked.inverse_q _ hc, ← Matrix.transpose_nonsing_inv, hinv]
  unfold euclideanNorm
  rw [← FlatnessTransference.dotProduct_self_eq_euclideanNorm_sq]
  simp [energy, Matrix.mulVec, dotProduct, sq]

theorem exact_width (C : Shape n) (a : Fin n → ℚ) (d : Fin n → ℤ) (hc : IsUnit C.det) :
    small (Checked.shapeInverse C) d = true ↔
      directional_width (FlatnessGeometry.E C a) d ≤ ellipsoid_flatness_bound n := by
  have hd : IsUnit (C.map (Rat.castHom ℝ)).det := by
    rw [show (C.map (Rat.castHom ℝ)).det = (Rat.castHom ℝ) C.det from
      ((Rat.castHom ℝ).map_det C).symm]
    exact hc.map _
  rw [FlatnessGeometry.E, directionalWidth_euclideanEllipsoid_eq_two_mul_dualNorm _ _ hd]
  let r := euclideanNorm (((C.map (Rat.castHom ℝ)).transpose)⁻¹ *ᵥ (Int.cast ∘ d))
  have hl : 0 ≤ 2 * r := mul_nonneg (by norm_num) (euclideanNorm_nonneg _)
  have hr : 0 ≤ (n : ℝ) * factor n :=
    mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (by norm_num) _)
  have h4 : 2 * r ≤ (n : ℝ) * factor n ↔ (2 * r) ^ 4 ≤ ((n : ℝ) * factor n) ^ 4 := by
    rw [show 4 = 2 * 2 from rfl, pow_mul, pow_mul,
      sq_le_sq₀ (sq_nonneg _) (sq_nonneg _), sq_le_sq₀ hl hr]
  change _ ↔ 2 * r ≤ (n : ℝ) * factor n
  rw [h4, mul_pow, mul_pow, Checked.factor_four, show (2 : ℝ) ^ 4 = 16 by norm_num,
    show r ^ 4 = (r ^ 2) ^ 2 from pow_mul r 2 2, ← energy_eq C d hc, small, decide_eq_true_eq]
  norm_cast

end FlatnessBits.WidthFourth
