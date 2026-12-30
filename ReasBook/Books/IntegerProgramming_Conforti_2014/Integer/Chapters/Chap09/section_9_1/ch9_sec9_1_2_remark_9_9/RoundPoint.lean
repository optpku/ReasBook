/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_remark_9_9.GeometryBridge

/-! Conforti, Cornuéjols and Zambelli, p. 360, inequality (9.7).
The change of coordinates and its inverse are supplied as integer matrices. -/

namespace FlatnessBits.RoundPoint

open scoped Matrix
open FlatnessGeometry FlatnessSupport

variable {n : ℕ}

/-- Round each coordinate of Ua and apply the supplied inverse V. -/
def point (a : Fin n → ℚ) (U V : Matrix (Fin n) (Fin n) ℤ) : Fin n → ℤ :=
  V *ᵥ (fun i ↦ round ((U.map (Int.castRingHom ℚ) *ᵥ a) i))

private theorem columns (B : Matrix (Fin n) (Fin n) ℝ) (e : Fin n → ℝ)
    (he : ∀ j, |e j| ≤ 1 / 2) :
    euclideanNorm (B *ᵥ e) ≤ (1 / 2 : ℝ) * ∑ j, euclideanNorm (B.col j) := by
  have h : B *ᵥ e = ∑ j, e j • B.col j := by
    funext i
    simp [Matrix.mulVec, dotProduct, Finset.sum_apply, Matrix.col_apply, mul_comm]
  rw [h, euclideanNorm, WithLp.toLp_sum, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
  intro j _
  rw [WithLp.toLp_smul, norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (he j) (euclideanNorm_nonneg _)

/-- The Euclidean error is at most half the sum of column norms of CV. -/
theorem error_bound (C : Matrix (Fin n) (Fin n) ℚ) (a : Fin n → ℚ)
    (U V : Matrix (Fin n) (Fin n) ℤ) (hVU : V * U = 1) :
    euclideanNorm (C.map (Rat.castHom ℝ) *ᵥ
       (Int.cast ∘ point a U V - fun i ↦ (a i : ℝ))) ≤
      (1 / 2 : ℝ) * ∑ j, euclideanNorm
        (((C * V.map (Int.castRingHom ℚ)).map (Rat.castHom ℝ)).col j) := by
  let t := U.map (Int.castRingHom ℚ) *ᵥ a
  let w : Fin n → ℤ := fun j ↦ round (t j)
  let e : Fin n → ℝ := fun j ↦ (w j : ℝ) - (t j : ℝ)
  have he (j : Fin n) : |e j| ≤ 1 / 2 := by
    unfold e w
    rw [abs_sub_comm]
    have h := (Rat.cast_le (K := ℝ)).mpr (abs_sub_round (t j))
    simpa using h
  let R := V.map (Int.castRingHom ℝ)
  have hr : R * U.map (Int.castRingHom ℝ) = 1 := by
    unfold R
    rw [← Matrix.map_mul,hVU]
    ext i j
    simp [Matrix.one_apply,apply_ite]
  have ht : (fun j ↦ (t j : ℝ)) = U.map (Int.castRingHom ℝ) *ᵥ
      (fun i ↦ (a i : ℝ)) := by
    funext j
    simp [t,Matrix.mulVec,dotProduct]
  have hw : Int.cast ∘ point a U V = R *ᵥ (fun j ↦ (w j : ℝ)) := by
    funext j
    exact RingHom.map_mulVec (Int.castRingHom ℝ) V w j
  have hc : (C * V.map (Int.castRingHom ℚ)).map (Rat.castHom ℝ) =
      C.map (Rat.castHom ℝ) * R := by
    ext i j
    simp [R,Matrix.mul_apply]
  have herr : R *ᵥ e = Int.cast ∘ point a U V - fun i ↦ (a i : ℝ) := by
    change R *ᵥ ((fun j ↦ (w j : ℝ)) - fun j ↦ (t j : ℝ)) = _
    rw [Matrix.mulVec_sub,ht,Matrix.mulVec_mulVec,hr,Matrix.one_mulVec,hw]
  rw [← herr, Matrix.mulVec_mulVec, ← hc]
  exact columns _ _ he

theorem long (C : Matrix (Fin n) (Fin n) ℚ) (a : Fin n → ℚ)
    (U V : Matrix (Fin n) (Fin n) ℤ) (hVU : V * U = 1)
    (hx : Int.cast ∘ point a U V ∉ FlatnessGeometry.E C a) :
    2 < ∑ j, ‖(WithLp.toLp 2 (((C * V.map (Int.castRingHom ℚ)).map
      (Rat.castHom ℝ)).col j) : EuclideanSpace ℝ (Fin n))‖ := by
  rw [mem_E] at hx
  have h := (lt_of_not_ge hx).trans_le (error_bound C a U V hVU)
  unfold euclideanNorm at h
  linarith

end FlatnessBits.RoundPoint
