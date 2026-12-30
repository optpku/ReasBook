/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap07.section_7_5.ch7_sec7_5_theorem_7_26.FreeFamily
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_Staged
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_ForwardIterate

/-! The terminal support matrix is a quadratic form, whereas Chapter 9
takes a rational matrix representing a linear map. Ordinary elimination
on its leading panels gives the change of coordinates for this conversion. -/
namespace EllipsoidCut.Grid.ShapePanel
open EncodingSize FixedQuery FlatnessBits FlatnessBits.Forward FlatnessBits.Columns
open scoped Matrix
variable {n : ℕ} {Q : Shape n}

lemma positive (hq : (realMat Q).PosDef) {v : Vec n} (hv : v ≠ 0) :
    0 < v ⬝ᵥ Q *ᵥ v := by
  have hn : realVec v ≠ 0 := by
    intro h
    apply hv
    ext i
    exact_mod_cast (show (v i : ℝ) = 0 from congrFun h i)
  have hp : 0 < realVec v ⬝ᵥ realMat Q *ᵥ realVec v := by
    simpa using hq.dotProduct_mulVec_pos hn
  rw [← cast_quad] at hp
  exact_mod_cast hp

lemma symmetric (hq : (realMat Q).PosDef) : Qᵀ = Q := by
  ext i j
  have h := congrArg (fun A : M n => A i j) hq.isHermitian.eq
  simpa [realMat] using h

lemma units (hq : (realMat Q).PosDef) (k : ℕ) : IsUnit (panel Q k).det := by
  apply isUnit_iff_ne_zero.mpr
  intro h
  obtain ⟨v,hv,he⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
  apply (positive hq hv).ne'
  refine Finset.sum_eq_zero fun i _ => ?_
  have hi := congrFun he i
  by_cases hk : i.val < k
  · have hr : (Q *ᵥ v) i = 0 := by
      simpa only [Matrix.mulVec,dotProduct,panel,Matrix.of_apply,if_pos hk,Pi.zero_apply] using hi
    rw [hr,mul_zero]
  · have hr : ((1 : Shape n) *ᵥ v) i = 0 := by
      simpa only [Matrix.mulVec,dotProduct,panel,Matrix.of_apply,if_neg hk,Pi.zero_apply] using hi
    rw [Matrix.one_mulVec] at hr
    rw [hr,zero_mul]

noncomputable def X (Q : Shape n) : Shape n :=
  Matrix.of fun i j => (panel Q j.val)⁻¹ i j

lemma upper (hq : (realMat Q).PosDef) {i j : Fin n} (h : j ≤ i) :
    X Q i j = if i = j then 1 else 0 := by
  have e := congrArg (fun A : Shape n => A i j) (Matrix.mul_nonsing_inv _ (units hq j.val))
  change (panel Q j.val)⁻¹ i j = _
  simpa [Matrix.mul_apply,panel,not_lt.mpr h,Matrix.one_apply,ite_mul] using e

lemma lower (hq : (realMat Q).PosDef) {i j : Fin n} (h : i < j) :
    (Q * X Q) i j = 0 := by
  have e := congrArg (fun A : Shape n => A i j) (Matrix.mul_nonsing_inv _ (units hq j.val))
  simpa [Matrix.mul_apply,panel,h,Matrix.one_apply,h.ne,X] using e

lemma det_X (hq : (realMat Q).PosDef) : (X Q).det = 1 := by
  have hu : (X Q).BlockTriangular id := by
    intro i j h
    change j < i at h
    rw [upper hq h.le,if_neg h.ne']
  rw [Matrix.det_of_upperTriangular hu]
  simp [upper hq]

noncomputable def energy (Q : Shape n) (i : Fin n) := (Q * X Q) i i

lemma gram_upper (hq : (realMat Q).PosDef) {i j : Fin n} (h : i ≤ j) :
    ((X Q)ᵀ * (Q * X Q)) i j = if i = j then energy Q i else 0 := by
  rw [Matrix.mul_apply,Finset.sum_eq_single i]
  · rw [Matrix.transpose_apply,upper hq le_rfl,if_pos rfl,one_mul]
    rcases h.eq_or_lt with rfl|hl
    · exact (if_pos rfl).symm
    · rw [lower hq hl,if_neg hl.ne]
  · intro k _ hk
    rw [Matrix.transpose_apply]
    rcases lt_or_gt_of_ne hk with h₁|h₁
    · rw [lower hq (h₁.trans_le h),mul_zero]
    · rw [upper hq h₁.le,if_neg hk,zero_mul]
  · simp

lemma gram (hq : (realMat Q).PosDef) :
    (X Q)ᵀ * (Q * X Q) = Matrix.diagonal (energy Q) := by
  have he : ((X Q)ᵀ * (Q * X Q))ᵀ = (X Q)ᵀ * (Q * X Q) := by
    rw [Matrix.transpose_mul,Matrix.transpose_mul,Matrix.transpose_transpose,symmetric hq,
      Matrix.mul_assoc]
  ext i j
  rw [Matrix.diagonal_apply]
  rcases le_or_gt i j with h|h
  · exact gram_upper hq h
  · rw [← he,Matrix.transpose_apply,gram_upper hq h.le,if_neg h.ne,if_neg h.ne']

lemma energy_pos (hq : (realMat Q).PosDef) (i : Fin n) : 0 < energy Q i := by
  have hn : (X Q).col i ≠ 0 := by
    intro h
    have := congrFun h i
    simp [Matrix.col_apply,upper hq] at this
  have hp := positive hq hn
  change 0 < ((X Q)ᵀ * (Q * X Q)) i i at hp
  simpa [gram hq] using hp

end EllipsoidCut.Grid.ShapePanel
