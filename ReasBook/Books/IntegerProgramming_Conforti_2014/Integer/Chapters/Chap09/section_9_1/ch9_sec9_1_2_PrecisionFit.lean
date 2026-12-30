/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_PrecisionRows

namespace FlatnessBits.Precision
open Moment FlatnessSupport
open scoped Matrix
variable {m n : ℕ} {H : ℝ}

theorem scale_bound (n : ℕ) : |1 - shrink n| ≤ 1 := by
  unfold shrink
  have h : 1 ≤ 4 * (n + 1 : ℝ)^2 := by nlinarith [show (0:ℝ) ≤ n by positivity]
  exact abs_le.mpr ⟨by linarith [(div_le_one (by positivity)).mpr h],
    sub_le_self _ (by positivity)⟩

theorem fit (hH : 1 ≤ H) (hm : (m : ℝ) ≤ H) (hn : (n : ℝ) + 1 ≤ H)
    (R : Matrix (Fin m) (Fin n) ℝ) (d : Fin m → ℝ)
    (B D : Matrix (Fin n) (Fin n) ℝ) (c a : Fin n → ℝ) (w v : Fin m → ℝ)
    (hr : ∀ i j, |R i j| ≤ H) (hw : ∀ i, |w i| ≤ H)
    (hD : ∀ i j, |D i j - (1 - shrink n) * B i j| ≤ mesh H)
    (ha : ∀ i, |a i - c i| ≤ mesh H) (hv : ∀ i, |v i - w i| ≤ mesh H)
    (hv0 : ∀ i, 0 ≤ v i) :
    let U := (1 - shrink n) • (R * B)
    let s := d - R *ᵥ c
    let t := d - R *ᵥ a
    (∀ i, |s i| ≤ H) → (∀ i, R i ≠ 0 → 1 ≤ H * s i) →
    (∀ i, euclideanNorm ((R * B) i) ≤ s i) →
    mass s w + (n + 1 : ℝ) * residue U s w < n + 1 / 2 →
    IsUnit D.det ∧ (∀ i, euclideanNorm ((R * D) i) ≤ t i) ∧
    residue (R * D) t v < 1 ∧ mass t v + (n + 1 : ℝ) * residue (R * D) t v < n + 1 := by
  intro U s t hs hlo hu he
  have hn' : (n:ℝ) ≤ H := by linarith
  have h0 : 0 < H := by linarith
  have hb (i j) : |U i j| ≤ H := by
    simp only [U,Matrix.smul_apply,smul_eq_mul,abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (scale_bound n)).trans
      ((coord _ j).trans ((hu i).trans ((le_abs_self _).trans (hs i))))
  have hd (i j) : |(R * D) i j - U i j| ≤ eps H := by
    unfold U
    rw [← Matrix.mul_smul]
    exact row_error hH hn' (R i) (fun k => D k j) (fun k => (1 - shrink n) * B k j)
      (hr i) (fun k => hD k j)
  have ht (i) : |t i - s i| ≤ eps H := by
    simp only [s,t,Pi.sub_apply,sub_sub_sub_cancel_left]
    rw [abs_sub_comm]
    exact row_error hH hn' (R i) a c (hr i) ha
  have hp : mesh H ≤ eps H := by
    unfold mesh eps
    exact one_div_le_one_div_of_le (by positivity)
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hH (by decide : 6 ≤ 8)) (by norm_num))
  have h := tolerant hH hm hn U (R * D) s t w v hb hs hw hd ht
    (fun i => (hv i).trans hp) hv0 he
  refine ⟨nonsingular R D t v h.1, fun i => ?_, h⟩
  by_cases hz : R i = 0
  · have ez (X : Matrix (Fin n) (Fin n) ℝ) : (R * X) i = 0 := by
      ext; simp [Matrix.mul_apply,hz]
    simpa [s,t,ez,Matrix.mulVec,hz,dotProduct] using hu i
  exact inside hH hn _ _ (hlo i hz) (hu i) (ht i) (hd i)

end FlatnessBits.Precision
