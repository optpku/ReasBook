/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_remark_9_9.GeometryBridge

/-! Chapter 9, equation (9.6). The coordinate functional after an integral
change of variables pulls back to a nonzero row in the original coordinates. -/
open scoped Matrix

namespace FlatnessBits.RowWidth

variable {n : ℕ}

theorem row_ne_zero (U V : Matrix (Fin n) (Fin n) ℤ) (hUV : U * V = 1) (i : Fin n) :
    U i ≠ 0 := by
  intro h
  have hi := congrArg (fun A : Matrix (Fin n) (Fin n) ℤ ↦ A i i) hUV
  simp [Matrix.mul_apply, h] at hi

theorem pullback (C : Matrix (Fin n) (Fin n) ℚ)
    (U V : Matrix (Fin n) (Fin n) ℤ) (hUV : U * V = 1) (hVU : V * U = 1) (i : Fin n) :
    U i ≠ 0 ∧
      (((C * V.map (Int.castRingHom ℚ)).map (Rat.castHom ℝ)).transpose)⁻¹ *ᵥ Pi.single i 1 =
      ((C.map (Rat.castHom ℝ)).transpose)⁻¹ *ᵥ (Int.cast ∘ U i) := by
  refine ⟨row_ne_zero U V hUV i, ?_⟩
  let f : Matrix (Fin n) (Fin n) ℤ →+* Matrix (Fin n) (Fin n) ℝ :=
    (Rat.castHom ℝ).mapMatrix.comp (Int.castRingHom ℚ).mapMatrix
  have hi : (f V)⁻¹ = f U := by
    apply Matrix.inv_eq_right_inv
    rw [← map_mul, hVU, map_one]
  have hc : (f U).transpose.col i = (Int.cast ∘ U i : Fin n → ℝ) := by
    funext j
    change ((((U i j : ℤ) : ℚ) : ℝ)) = (U i j : ℝ)
    simp
  rw [Matrix.map_mul, Matrix.transpose_mul, Matrix.mul_inv_rev]
  change (((C.map (Rat.castHom ℝ)).transpose)⁻¹ * (f V).transpose⁻¹) *ᵥ Pi.single i 1 = _
  rw [← Matrix.transpose_nonsing_inv (f V), hi, ← Matrix.mulVec_mulVec, Matrix.mulVec_single_one, hc]

theorem width (C : Matrix (Fin n) (Fin n) ℚ) (a : Fin n → ℚ)
    (U V : Matrix (Fin n) (Fin n) ℤ) (hC : IsUnit C.det)
    (hUV : U * V = 1) (hVU : V * U = 1) (i : Fin n) :
    directional_width (FlatnessGeometry.E C a) (U i) =
      2 * ‖(WithLp.toLp 2 (((((C * V.map (Int.castRingHom ℚ)).map (Rat.castHom ℝ)).transpose)⁻¹)
        *ᵥ Pi.single i 1) : EuclideanSpace ℝ (Fin n))‖ := by
  have hd : IsUnit (C.map (Rat.castHom ℝ)).det := by
    rw [show (C.map (Rat.castHom ℝ)).det = (Rat.castHom ℝ) C.det from
      ((Rat.castHom ℝ).map_det C).symm]
    exact hC.map _
  rw [FlatnessGeometry.E, FlatnessSupport.directionalWidth_euclideanEllipsoid_eq_two_mul_dualNorm
    _ _ hd, (pullback C U V hUV hVU i).2]
  rfl

end FlatnessBits.RowWidth
