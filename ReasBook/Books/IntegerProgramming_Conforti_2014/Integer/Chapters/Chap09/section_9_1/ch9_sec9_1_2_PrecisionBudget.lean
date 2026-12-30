/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_PrecisionError

namespace FlatnessBits.Precision
open Moment FlatnessSupport
open scoped Matrix
variable {m n : ℕ} {H : ℝ}

noncomputable def eps (H : ℝ) := 1 / (128 * H ^ 6)

theorem eps_one (hH : 1 ≤ H) : eps H ≤ 1 :=
  one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1)
    (show 1 ≤ 128 * H ^ 6 by have := one_le_pow₀ hH (n := 6); linarith) |>.trans (by norm_num)

theorem allowance (hH : 1 ≤ H) (hm : (m : ℝ) ≤ H) (hn : (n : ℝ) + 1 ≤ H) :
    let B := (m : ℝ) * (7 * H ^ 2 * eps H)
    B + (n + 1 : ℝ) * ((n + n * (n : ℝ)) * B) ≤ 1 / 2 := by
  intro B
  have h0 : 0 < H := zero_lt_one.trans_le hH
  have hp : 0 ≤ eps H := by unfold eps; positivity
  have hb : B ≤ H * (7 * H ^ 2 * eps H) := by unfold B; gcongr
  have hb0 : 0 ≤ B := by unfold B; positivity
  have h2 : (n + n * (n : ℝ)) ≤ H ^ 2 := by
    nlinarith [show 0 ≤ (n : ℝ) by positivity]
  calc
    _ ≤ H^3 * B + H * (H^2 * B) := by
      apply add_le_add (le_mul_of_one_le_left hb0 (one_le_pow₀ hH))
      gcongr
    _ = 2 * H^3 * B := by ring
    _ ≤ 2 * H^3 * (H * (7 * H ^ 2 * eps H)) := by gcongr
    _ ≤ 1 / 2 := by unfold eps; field_simp; norm_num

theorem tolerant (hH : 1 ≤ H) (hm : (m : ℝ) ≤ H) (hn : (n : ℝ) + 1 ≤ H)
    (U V : Matrix (Fin m) (Fin n) ℝ) (s t w v : Fin m → ℝ)
    (hu : ∀ i j, |U i j| ≤ H) (hs : ∀ i, |s i| ≤ H) (hw : ∀ i, |w i| ≤ H)
    (hd : ∀ i j, |V i j - U i j| ≤ eps H) (ht : ∀ i, |t i - s i| ≤ eps H)
    (hv : ∀ i, |v i - w i| ≤ eps H) (hv0 : ∀ i, 0 ≤ v i)
    (he : mass s w + (n + 1 : ℝ) * residue U s w < n + 1 / 2) :
    residue V t v < 1 ∧ mass t v + (n + 1 : ℝ) * residue V t v < n + 1 := by
  obtain ⟨h1,h2⟩ := perturb hH (eps_one hH) U V s t w v hu hs hw hd ht hv
  have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ n+1)
  have h4 := allowance hH hm hn
  dsimp only at h4
  have h5 : mass t v + (n + 1 : ℝ) * residue V t v < n + 1 := by
    linarith only [h1,h3,h4,he]
  have h6 : 0 ≤ mass t v := Finset.sum_nonneg fun i _ => mul_nonneg (hv0 i) (sq_nonneg _)
  exact ⟨lt_of_mul_lt_mul_left (a := (n : ℝ)+1) (by linarith) (by positivity),h5⟩

theorem nonsingular (R : Matrix (Fin m) (Fin n) ℝ) (D : Matrix (Fin n) (Fin n) ℝ)
    (s w : Fin m → ℝ) (h : residue (R * D) s w < 1) : IsUnit D.det := by
  rw [isUnit_iff_ne_zero]
  intro he
  obtain ⟨x,hx,hz⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr he
  let y := (euclideanNorm x)⁻¹ • x
  have hy : euclideanNorm y = 1 := by
    unfold y
    rw [euclideanNorm_smul,abs_inv,abs_of_nonneg (euclideanNorm_nonneg _),
      inv_mul_cancel₀ (euclideanNorm_eq_zero.not.mpr hx)]
  have hy0 : (R * D) *ᵥ y = 0 := by
    unfold y
    rw [← Matrix.mulVec_mulVec,Matrix.mulVec_smul,hz,smul_zero,Matrix.mulVec_zero]
  have hall (i : Fin m) : (R * D) i ⬝ᵥ y = 0 := congrFun hy0 i
  have e := bound_error (R * D) s w y (t := 1) le_rfl
    (fun j => (norm_le_pi_norm y j).trans ((norm_le_euclideanNorm y).trans hy.le))
  simp only [hy,hall,zero_pow (by decide : 2 ≠ 0),mul_zero,Finset.sum_const_zero,
    one_pow,sub_zero,add_zero,mul_one] at e
  exact h.not_ge e

end FlatnessBits.Precision
