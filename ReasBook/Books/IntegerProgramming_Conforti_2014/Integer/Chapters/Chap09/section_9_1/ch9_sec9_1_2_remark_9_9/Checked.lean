/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_remark_9_9.AnswerSize

/-! Executable checks for the data used in Remark 9.9. Taking fourth powers
removes both square roots and the quarter exponent in the printed bound.
These reference computations use determinant expansion. No polynomial
running time for this implementation is asserted. -/
namespace FlatnessBits.Checked
open Columns FromReduction FlatnessGeometry

variable {n : ℕ}

def integerInverse (V : ZMatrix n) : ZMatrix n := V.det • V.adjugate
def shapeInverse (C : Shape n) : Shape n := C.det⁻¹ • C.adjugate

theorem inverse_z (V : ZMatrix n) (hv : IsUnit V.det) : integerInverse V = V⁻¹ := by
  symm
  apply Matrix.inv_eq_right_inv
  rw [integerInverse, Matrix.mul_smul, Matrix.mul_adjugate, smul_smul]
  rcases Int.isUnit_iff.mp hv with h | h <;> simp [h]

theorem inverse_q (C : Shape n) (hc : IsUnit C.det) : shapeInverse C = C⁻¹ := by
  symm
  apply Matrix.inv_eq_right_inv
  rw [shapeInverse, Matrix.mul_smul, Matrix.mul_adjugate, smul_smul,
    inv_mul_cancel₀ hc.ne_zero, one_smul]

def productTest (B : Shape n) : Bool :=
  decide ((∏ i, square B i)^2 ≤ (2 : ℚ)^(n * (n - 1)) * B.det^4)

theorem factor_four (n : ℕ) : (factor n)^4 = (2 : ℝ)^(n * (n-1)) := by
  change ((2 : ℝ)^(((n : ℝ)*(n-1))/4))^4 = _
  rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_natCast]
  congr 1
  cases n with
  | zero => norm_num
  | succ k =>
    simp only [Nat.succ_sub_one, Nat.cast_mul, Nat.cast_succ, add_sub_cancel_right]
    norm_num

theorem product_iff (B : Shape n) : productTest B = true ↔ ProductBound B := by
  have hl : 0 ≤ ∏ i, len B i := Finset.prod_nonneg fun _ _ ↦ norm_nonneg _
  have hr : 0 ≤ factor n * |(B.map (Rat.castHom ℝ)).det| :=
    mul_nonneg (Real.rpow_nonneg (by norm_num) _) (abs_nonneg _)
  have h4 : ProductBound B ↔
      ((∏ i, len B i)^2)^2 ≤ (factor n * |(B.map (Rat.castHom ℝ)).det|)^4 := by
    rw [show 4 = 2*2 from rfl, pow_mul,
      sq_le_sq₀ (sq_nonneg _) (sq_nonneg _), sq_le_sq₀ hl hr]
    rfl
  rw [h4, mul_pow, factor_four, ← Finset.prod_pow, Even.pow_abs (by decide : Even 4),
    show (B.map (Rat.castHom ℝ)).det = (Rat.castHom ℝ) B.det from
      ((Rat.castHom ℝ).map_det B).symm]
  simp only [← square_spec, Rat.coe_castHom]
  rw [productTest, decide_eq_true_eq]
  norm_cast

def admissible (C : Shape n) (V : ZMatrix n) : Bool :=
  decide (C.det ≠ 0) && decide (V.det = 1 ∨ V.det = -1) && productTest (change C V)

theorem admissible_iff (C : Shape n) (V : ZMatrix n) :
    admissible C V = true ↔ IsUnit C.det ∧ IsUnit V.det ∧ ProductBound (change C V) := by
  simp only [admissible, Bool.and_eq_true, decide_eq_true_eq, product_iff, Int.isUnit_iff,
    isUnit_iff_ne_zero, and_assoc]

def run (C : Shape n) (a : Fin n → ℚ) (V : ZMatrix n) : Option Bits :=
  if admissible C V then some (encodeAnswer (solve C a (integerInverse V) V)) else none

theorem run_spec (C : Shape n) (a : Fin n → ℚ) (V : ZMatrix n) {z : Bits}
    (h : run C a V = some z) :
    (∃ d : Cert (E C a), z = encodeSharp d) ∧
    z.length ≤ 2 * max (AnswerSize.pointBound a (integerInverse V) V)
      (RestoreSize.matrixSize (integerInverse V)) + 1 := by
  unfold run at h
  split at h
  · rename_i ok
    obtain ⟨hc,hv,hp⟩ := (admissible_iff _ _).mp ok
    cases h
    refine ⟨?_,AnswerSize.output_bits _ _ _ _⟩
    rw [inverse_z V hv]
    exact solve_correct C a _ _ hc (Matrix.nonsing_inv_mul V hv) (Matrix.mul_nonsing_inv V hv) hp
  · contradiction

/-- One admissible change for every center, from the bounded path in 9.6. -/
theorem exists_run (C : Shape n) (hc : IsUnit C.det) :
    ∃ V : ZMatrix n, admissible C V = true ∧ ∀ a, ∃ d : Cert (E C a),
      run C a V = some (encodeSharp d) := by
  obtain ⟨_,_,V,_,_,hv,_,_,_,_,_,_,hp,_⟩ := all_centers (⟨C,hc⟩ : RationalBasis n)
  have ok := (admissible_iff C V).mpr ⟨hc,hv,hp⟩
  refine ⟨V,ok,fun a ↦ ?_⟩
  obtain ⟨d,hd⟩ := solve_correct C a _ _ hc
    (Matrix.nonsing_inv_mul V hv) (Matrix.mul_nonsing_inv V hv) hp
  exact ⟨d,by rw [run, if_pos ok, inverse_z V hv, hd]⟩

theorem image_run (C : Shape n) (hc : IsUnit C.det) :
    ∃ V : ZMatrix n, ∀ a, ∃ d : Cert (rational_ellipsoid C a),
      run (shapeInverse C) a V = some (encodeSharp d) := by
  obtain ⟨V,_,hs⟩ := exists_run C⁻¹ (Matrix.isUnit_nonsing_inv_det C hc)
  refine ⟨V,fun a ↦ ?_⟩
  rw [image_eq_E_inv hc, inverse_q C hc]
  exact hs a

end FlatnessBits.Checked
