/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_theorem_9_7.Transference
import Mathlib.Data.List.MinMax

/-! Theorem 9.8, p. 360. The argument only needs a column of maximal
norm, so the program records its index without permuting the matrices.
All comparisons use exact rational squared norms. -/
open scoped Matrix
open FlatnessTransference

namespace FlatnessBits.Columns
variable {n : ℕ}

abbrev Shape (n : ℕ) := Matrix (Fin n) (Fin n) ℚ
abbrev ZMatrix (n : ℕ) := Matrix (Fin n) (Fin n) ℤ

def change (C : Shape n) (V : ZMatrix n) : Shape n :=
  C * V.map (Int.castRingHom ℚ)

def square (B : Shape n) (i : Fin n) : ℚ := B.col i ⬝ᵥ B.col i
def longest (B : Shape n) := (List.finRange n).argmax (square B)

noncomputable def len (B : Shape n) (i : Fin n) : ℝ :=
  ‖(WithLp.toLp 2 ((B.map (Rat.castHom ℝ)).col i) : EuclideanSpace ℝ (Fin n))‖

theorem square_spec (B : Shape n) (i : Fin n) :
    (square B i : ℝ) = (len B i)^2 := by
  unfold len
  rw [← dotProduct_self_eq_euclideanNorm_sq]
  simp [square, dotProduct, Matrix.col_apply]

theorem maximal (B : Shape n) {i : Fin n} (h : longest B = some i) (j : Fin n) :
    len B j ≤ len B i := by
  have hs : square B j ≤ square B i := List.le_of_mem_argmax (List.mem_finRange j) h
  have hr : (square B j : ℝ) ≤ (square B i : ℝ) := by exact_mod_cast hs
  rw [square_spec, square_spec] at hr
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hr

theorem longest_long (B : Shape n) (h : 2 < ∑ j, len B j) :
    ∃ i, longest B = some i ∧ 2 < (n : ℝ) * len B i := by
  cases hi : longest B with
  | none =>
    have hn : n = 0 := by
      simpa using congrArg List.length (List.argmax_eq_none.mp hi)
    subst n
    norm_num at h
  | some i =>
    refine ⟨i, rfl, h.trans_le ?_⟩
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun j _ ↦ maximal B hi j)

noncomputable def factor (n : ℕ) : ℝ :=
  Real.rpow 2 (((n : ℝ) * (n - 1)) / 4)

def ProductBound (B : Shape n) : Prop :=
  (∏ i, len B i) ≤ factor n * |(B.map (Rat.castHom ℝ)).det|

theorem of_printed (C : RationalBasis n) (V : ZMatrix n) (hv : IsUnit V.det)
    (h : PrintedReduced (C.basisAfterUnimodular V hv)) :
    ProductBound (change C.basisMatrix V) := by
  let b := C.basisAfterUnimodular V hv
  have he : basisMatrix b = (change C.basisMatrix V).map (Rat.castHom ℝ) := by
    ext i j
    have hj := basisMatrix_col_toLp b j
    rw [show b j = _ from C.basisAfterUnimodular_apply V hv j] at hj
    exact congrArg (fun x : EuclideanSpace ℝ (Fin n) ↦ x i) hj
  have hc (j : Fin n) : len (change C.basisMatrix V) j = ‖b j‖ := by
    unfold len
    rw [← he, basisMatrix_col_toLp]
  unfold ProductBound
  simp only [hc, ← he]
  simpa only [factor, basisMatrix, Module.Basis.det_apply] using
    printedBasisNormProduct_le_absDet b h

end FlatnessBits.Columns

namespace FlatnessBits.Columns
variable {n : ℕ}

noncomputable def dual (B : Shape n) (i : Fin n) : ℝ :=
  ‖(WithLp.toLp 2 (((B.map (Rat.castHom ℝ)).transpose)⁻¹ *ᵥ Pi.single i 1) :
    EuclideanSpace ℝ (Fin n))‖

theorem dual_product (B : Shape n) (hB : IsUnit (B.map (Rat.castHom ℝ)).det)
    (hp : ProductBound B) (i : Fin n) :
    dual B i * len B i ≤ factor n := by
  let M := B.map (Rat.castHom ℝ)
  have hd : 0 < |M.det| := abs_pos.mpr hB.ne_zero
  have hc : dual B i * |M.det| ≤ ∏ j ∈ Finset.univ.erase i, len B j :=
    inverseTransposeColumn_norm_mul_absDet_le_productErase M hB i
  apply le_of_mul_le_mul_right _ hd
  calc
    dual B i * len B i * |M.det| = len B i * (dual B i * |M.det|) := by ring
    _ ≤ len B i * ∏ j ∈ Finset.univ.erase i, len B j :=
      mul_le_mul_of_nonneg_left hc (norm_nonneg _)
    _ = ∏ j, len B j := Finset.mul_prod_erase _ _ (Finset.mem_univ i)
    _ ≤ factor n * |M.det| := hp

theorem longest_dual (B : Shape n) (hB : IsUnit (B.map (Rat.castHom ℝ)).det)
    (hp : ProductBound B) (h : 2 < ∑ j, len B j) :
    ∃ i, longest B = some i ∧ 2 * dual B i ≤ (n : ℝ) * factor n := by
  obtain ⟨i,hi,hl⟩ := longest_long B h
  refine ⟨i,hi,?_⟩
  calc
    _ ≤ (n * len B i) * dual B i := mul_le_mul_of_nonneg_right hl.le (norm_nonneg _)
    _ = (n : ℝ) * (dual B i * len B i) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (dual_product B hB hp i) (Nat.cast_nonneg _)

theorem changed_unit (C : RationalBasis n) (V : ZMatrix n) (hv : IsUnit V.det) :
    IsUnit ((change C.basisMatrix V).map (Rat.castHom ℝ)).det :=
  C.unimodularChange_isUnit_det V hv

end FlatnessBits.Columns
