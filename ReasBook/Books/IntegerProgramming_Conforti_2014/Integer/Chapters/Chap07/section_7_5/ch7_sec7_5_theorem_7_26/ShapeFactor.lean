/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap07.section_7_5.ch7_sec7_5_theorem_7_26.ShapePanel

/-! A rational square factor up to an absolute constant. The same
normalization routine already used in a central cut suffices. -/
namespace EllipsoidCut.Grid.ShapePanel
open EncodingSize FixedQuery FlatnessBits FlatnessBits.Columns
open scoped Matrix
variable {n : ℕ} {Q : Shape n}

def ratio (x : ℚ) := x / normalization 2 x

lemma estimate {x : ℚ} (h : 0 < x) :
    0 < ratio x ∧ x ≤ 4*(ratio x)^2 ∧ (ratio x)^2 ≤ 4*x := by
  let r := normalization 2 x
  have hp : 0 < (x:ℝ) := by exact_mod_cast h
  obtain ⟨hr,he⟩ := normalization_spec (p:=2) (by decide) h
  have hh : |1-Real.sqrt (x:ℝ)/(r:ℝ)| ≤ 1/2 := by simpa [r] using he
  have ht : 0 < (r:ℝ) := hr
  have lo : 1/2 ≤ Real.sqrt (x:ℝ)/(r:ℝ) := by linarith [(abs_le.mp hh).2]
  have hi : Real.sqrt (x:ℝ)/(r:ℝ) ≤ 2 := by linarith [(abs_le.mp hh).1]
  have h₁ := pow_le_pow_left₀ (by positivity) ((le_div_iff₀ ht).mp lo) 2
  have h₂ := pow_le_pow_left₀ (Real.sqrt_nonneg _) ((div_le_iff₀ ht).mp hi) 2
  rw [Real.sq_sqrt hp.le] at h₁ h₂
  have h₃ : r^2 ≤ 4*x := by
    exact_mod_cast (show (r:ℝ)^2 ≤ 4*x by nlinarith only [h₁])
  have h₄ : x ≤ 4*r^2 := by
    exact_mod_cast (show (x:ℝ) ≤ 4*(r:ℝ)^2 by nlinarith only [h₂])
  have h₅ : 0 < r := by exact_mod_cast ht
  change 0 < x/r ∧ x ≤ 4*(x/r)^2 ∧ (x/r)^2 ≤ 4*x
  rw [div_pow,← mul_div_assoc,le_div_iff₀ (by positivity),div_le_iff₀ (by positivity)]
  exact ⟨by positivity,by nlinarith only [mul_le_mul_of_nonneg_left h₃ h.le],
    by nlinarith only [mul_le_mul_of_nonneg_left h₄ h.le]⟩

noncomputable def factorMap (Q : Shape n) : Shape n :=
  Matrix.diagonal (fun i => (normalization 2 (energy Q i))⁻¹) * ((X Q)ᵀ * Q)

lemma transformed (hq : (realMat Q).PosDef) :
    factorMap Q * X Q = Matrix.diagonal (fun i => ratio (energy Q i)) := by
  rw [factorMap,Matrix.mul_assoc,Matrix.mul_assoc,gram hq,Matrix.diagonal_mul_diagonal]
  congr 1
  ext i
  simp [ratio,div_eq_inv_mul]

lemma det_energy (hq : (realMat Q).PosDef) :
    ∏ i, energy Q i = Q.det := by
  rw [← Matrix.det_diagonal,← gram hq,Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose,
    det_X hq,one_mul,mul_one]

lemma det_factor (hq : (realMat Q).PosDef) :
    (factorMap Q).det = ∏ i, ratio (energy Q i) := by
  rw [← Matrix.det_diagonal,← transformed hq,Matrix.det_mul,det_X hq,mul_one]

lemma nonsingular (hq : (realMat Q).PosDef) : IsUnit (factorMap Q).det := by
  rw [det_factor hq]
  exact isUnit_iff_ne_zero.mpr
    (Finset.prod_pos (fun i _ => (estimate (energy_pos hq i)).1)).ne'

lemma det_bound (hq : (realMat Q).PosDef) :
    (factorMap Q).det^2 ≤ 4^n * Q.det := by
  rw [det_factor hq,← Finset.prod_pow,← det_energy hq]
  have h := Finset.prod_le_prod (s:=Finset.univ) (fun i _ => sq_nonneg (ratio (energy Q i)))
    (fun i _ => (estimate (energy_pos hq i)).2.2)
  simpa [Finset.prod_mul_distrib] using h

lemma dominate (hq : (realMat Q).PosDef) (a : Vec n) :
    a ⬝ᵥ Q *ᵥ a ≤ 4*((factorMap Q *ᵥ a) ⬝ᵥ (factorMap Q *ᵥ a)) := by
  let y := (X Q)⁻¹ *ᵥ a
  have hy : a = X Q *ᵥ y := by
    unfold y
    rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _
      (show IsUnit (X Q).det by rw [det_X hq]; exact isUnit_one),Matrix.one_mulVec]
  rw [hy,Matrix.mulVec_mulVec y Q (X Q),Matrix.mulVec_mulVec y (factorMap Q) (X Q),transformed hq]
  have eq : (X Q *ᵥ y) ⬝ᵥ (Q * X Q) *ᵥ y = y ⬝ᵥ Matrix.diagonal (energy Q) *ᵥ y := by
    rw [← gram hq,← Matrix.mulVec_mulVec y (X Q)ᵀ (Q * X Q),Matrix.dotProduct_mulVec y (X Q)ᵀ,Matrix.vecMul_transpose]
  rw [eq,dotProduct,dotProduct,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [Matrix.mulVec_diagonal,Matrix.mulVec_diagonal]
  nlinarith only [mul_le_mul_of_nonneg_right (estimate (energy_pos hq i)).2.1
    (sq_nonneg (y i))]

end EllipsoidCut.Grid.ShapePanel
