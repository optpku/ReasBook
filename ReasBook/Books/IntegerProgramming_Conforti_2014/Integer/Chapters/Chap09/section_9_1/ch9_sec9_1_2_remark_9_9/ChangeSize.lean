/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_remark_9_9.Checked

/-! Encoding lengths for Remark 9.9. A successful rational product
test already bounds both change matrices in terms of the original input.
No bound here concerns time spent finding a change of coordinates. -/
open scoped Matrix
open FlatnessSupport Conforti96

namespace FlatnessBits.ChangeSize
open Columns
variable {n : ℕ} (B : RationalBasis n) (U V : ZMatrix n)

theorem denominator (i j : Fin n) :
    ((change B.basisMatrix V) i j).den ≤ 2^B.encodingSize := by
  apply le_trans _ (common_le B)
  apply Nat.le_of_dvd (common_pos B)
  rw [change, Matrix.mul_apply]
  apply sum_den
  intro k
  apply (Rat.mul_den_dvd _ _).trans
  simpa using common_dvd B i k

theorem coordinate_abs (x : Fin n → ℝ) (i : Fin n) : |x i| ≤ euclideanNorm x := by
  rw [← Real.norm_eq_abs]
  exact (norm_le_pi_norm _ _).trans (norm_le_euclideanNorm _)

theorem length_lower (hv : IsUnit V.det) (i : Fin n) :
    1 ≤ len (change B.basisMatrix V) i * (2:ℝ)^B.encodingSize := by
  let D := change B.basisMatrix V
  have hD : IsUnit D.det := by
    unfold D change
    rw [Matrix.det_mul]
    apply B.2.mul
    rw [show (V.map (Int.castRingHom ℚ)).det = (Int.castRingHom ℚ) V.det from
      ((Int.castRingHom ℚ).map_det V).symm]
    exact hv.map _
  have hn : D.col i ≠ 0 := by
    rw [← Matrix.mulVec_single_one]
    intro hz
    have h := Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det D).mpr hD)
      (hz.trans (Matrix.mulVec_zero D).symm)
    simpa using congrFun h i
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hn
  let q := D j i
  have hq : q ≠ 0 := hj
  have hu : (1:ℝ) ≤ |(q.num : ℝ)| := by
    have ht := Rat.num_ne_zero.mpr hq
    have : 1 ≤ |q.num| := by rw [← Int.natCast_natAbs]; omega
    exact_mod_cast this
  have ht : (q.den : ℝ) ≤ (2:ℝ)^B.encodingSize := by exact_mod_cast denominator B V j i
  have hq' : |(q : ℝ)| ≤ len D i := coordinate_abs ((D.map (Rat.castHom ℝ)).col i) j
  have he : (q : ℝ) * q.den = q.num := by
    exact_mod_cast ((div_eq_iff (by positivity : (q.den : ℚ) ≠ 0)).mp (Rat.num_div_den q)).symm
  rw [← he, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (q.den : ℝ))] at hu
  exact hu.trans (mul_le_mul hq' ht (by positivity) (norm_nonneg _))

theorem dual_bound (hv : IsUnit V.det) (hp : ProductBound (change B.basisMatrix V)) (i : Fin n) :
    dual (change B.basisMatrix V) i ≤ (2:ℝ)^(n*n+B.encodingSize) := by
  have hf : factor n ≤ (2:ℝ)^(n*n) := by
    rw [← Real.rpow_natCast, Nat.cast_mul]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    nlinarith [show 0 ≤ (n:ℝ) by positivity]
  let D := change B.basisMatrix V
  calc
    _ ≤ dual D i * (len D i * (2:ℝ)^B.encodingSize) :=
      le_mul_of_one_le_right (norm_nonneg _) (length_lower B V hv i)
    _ ≤ _ := by
      rw [← mul_assoc, pow_add]
      exact mul_le_mul_of_nonneg_right
        ((dual_product D (changed_unit B V hv) hp i).trans hf) (by positivity)

def exponent : ℕ := n + (B.encodingSize + (n*n+B.encodingSize))

theorem row_entry (hu : U * V = 1) (hv : V * U = 1)
    (hp : ProductBound (change B.basisMatrix V)) (i j : Fin n) :
    (U i j).natAbs ≤ 2^exponent B := by
  let D := change B.basisMatrix V
  let M := (B.basisMatrix.map (Rat.castHom ℝ)).transpose
  let y := ((D.map (Rat.castHom ℝ)).transpose)⁻¹ *ᵥ Pi.single i 1
  have hi : IsUnit M.det := by
    dsimp only [M]
    rw [Matrix.det_transpose, show (B.basisMatrix.map (Rat.castHom ℝ)).det =
      (Rat.castHom ℝ) B.basisMatrix.det from ((Rat.castHom ℝ).map_det _).symm]
    exact B.2.map _
  have he : M *ᵥ y = (Int.cast ∘ U i : Fin n → ℝ) := by
    have hy : y = M⁻¹ *ᵥ (Int.cast ∘ U i) := (RowWidth.pullback _ U V hu hv i).2
    rw [hy, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hi, Matrix.one_mulVec]
  have hy : euclideanNorm y ≤ (2:ℝ)^(n*n+B.encodingSize) :=
    dual_bound B V (Matrix.isUnit_det_of_left_inverse hu) hp i
  have hn : (n:ℝ) ≤ (2:ℝ)^n := by exact_mod_cast (Nat.lt_two_pow_self (n:=n)).le
  have h : |(U i j : ℝ)| ≤ (2:ℝ)^exponent B := by
    change |(Int.cast ∘ U i : Fin n → ℝ) j| ≤ _
    rw [← he, Matrix.mulVec, dotProduct, exponent, pow_add, pow_add 2 B.encodingSize]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _k : Fin n, ((2:ℝ)^B.encodingSize * 2^(n*n+B.encodingSize)) := by
        apply Finset.sum_le_sum
        intro k _
        have hm : |M j k| ≤ (2:ℝ)^B.encodingSize := by
          change |((B.basisMatrix k j : ℚ) : ℝ)| ≤ _
          exact_mod_cast coeff_le B k j
        rw [abs_mul]
        exact mul_le_mul hm ((coordinate_abs y k).trans hy) (abs_nonneg _) (by positivity)
      _ ≤ _ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right hn (by positivity)
  have hz : |U i j| ≤ ((2^exponent B : ℕ) : ℤ) := by exact_mod_cast h
  rw [← Int.natCast_natAbs] at hz
  exact_mod_cast hz

theorem change_entry (hu : U * V = 1) (hv : V * U = 1)
    (hp : ProductBound (change B.basisMatrix V)) (i j : Fin n) :
    (V i j).natAbs ≤ 2^((n+exponent B)*n) := by
  have hz : IsUnit U.det := Matrix.isUnit_det_of_right_inverse hu
  have he : V = Checked.integerInverse U := by
    rw [Checked.inverse_z U hz, Matrix.inv_eq_right_inv hu]
  have ht : (U.adjugate i j).natAbs ≤ 2^((n+exponent B)*n) := by
    rw [Matrix.adjugate_apply]
    refine (det_bound (U.updateRow j (Pi.single i 1)) (exponent B) ?_).trans (by simp)
    intro k l
    rw [Matrix.updateRow_apply]
    split
    · simp only [Pi.single_apply]
      split
      · exact Nat.one_le_two_pow
      · exact Nat.zero_le _
    · exact row_entry B U V hu hv hp k l
  rw [he, Checked.integerInverse, Matrix.smul_apply, smul_eq_mul, Int.natAbs_mul]
  rcases Int.isUnit_iff.mp hz with h | h <;> simpa [h] using ht

theorem matrix_size {D : ZMatrix n} {k : ℕ} (h : ∀ i j, (D i j).natAbs ≤ 2 ^ k) :
    RestoreSize.matrixSize D ≤ n * (n * (k + 2)) := by
  calc
    _ ≤ ∑ _i : Fin n, ∑ _j : Fin n, (k+2) := by
      refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
      rw [EncodingSize.integer_eq]
      have hs : (D i j).natAbs.size ≤ k+1 :=
        Nat.size_le.mpr ((h i j).trans_lt (by rw [pow_succ]; exact lt_mul_of_one_lt_right (by positivity) (by decide)))
      omega
    _ = _ := by simp

def rowBound := n * (n * (exponent B + 2))
def changeBound := n * (n * ((n + exponent B) * n + 2))

theorem matrix_sizes (hu : U * V = 1) (hv : V * U = 1)
    (hp : ProductBound (change B.basisMatrix V)) :
    RestoreSize.matrixSize U ≤ rowBound B ∧ RestoreSize.matrixSize V ≤ changeBound B :=
  ⟨matrix_size (row_entry B U V hu hv hp), matrix_size (change_entry B U V hu hv hp)⟩

def pointBudget (a : Fin n → ℚ) : ℕ :=
  n * (changeBound B + n + (n * (3 + 2 * EncodingSize.rationalVector a) + 2 * rowBound B))

theorem point_budget (hu : U * V = 1) (hv : V * U = 1)
    (hp : ProductBound (change B.basisMatrix V)) (a : Fin n → ℚ) :
    AnswerSize.pointBound a U V ≤ pointBudget B a := by
  obtain ⟨hU,hV⟩ := matrix_sizes B U V hu hv hp
  unfold AnswerSize.pointBound AnswerSize.coordinateBound pointBudget
  gcongr

theorem checked_bits (a : Fin n → ℚ) {z : Bits} (hz : Checked.run B.basisMatrix a V = some z) :
    z.length ≤ 2 * (pointBudget B a + rowBound B) + 1 := by
  apply (Checked.run_spec _ _ _ hz).2.trans
  have ok : Checked.admissible B.basisMatrix V = true := by
    unfold Checked.run at hz
    split at hz
    · assumption
    · contradiction
  obtain ⟨_,hv,hp⟩ := (Checked.admissible_iff _ _).mp ok
  rw [Checked.inverse_z V hv]
  have hl := Matrix.nonsing_inv_mul V hv
  have hr := Matrix.mul_nonsing_inv V hv
  have := point_budget B V⁻¹ V hl hr hp a
  have := (matrix_sizes B V⁻¹ V hl hr hp).1
  omega

open Polynomial

/-- A single polynomial in the original encoding length for every dimension.
The only quantity being bounded is the number of output bits. -/
def sizeFormula {R : Type} [Semiring R] (t : R) : R :=
  let e := t + (t + (t * t + t))
  let u := t * (t * (e + 2))
  let v := t * (t * ((t + e) * t + 2))
  let p := t * (v + t + (t * (3 + 2 * t) + 2 * u))
  2 * (p + u) + 1

noncomputable abbrev outputPolynomial : Polynomial ℕ := sizeFormula X

theorem eval_output (s : ℕ) : outputPolynomial.eval s = sizeFormula s := by
  simp only [outputPolynomial, sizeFormula, eval_add, eval_mul, eval_X, eval_one, eval_ofNat]

theorem output_length (a : Fin n → ℚ) {z : Bits} (hz : Checked.run B.basisMatrix a V = some z) :
    z.length ≤ outputPolynomial.eval (rational_linear_system_encoding_size B.basisMatrix a) := by
  apply (checked_bits B V a hz).trans
  let s := rational_linear_system_encoding_size B.basisMatrix a
  have hB : B.encodingSize ≤ s := Nat.le_add_right _ _
  have ha : EncodingSize.rationalVector a ≤ s := Nat.le_add_left _ _
  have hn := (vector_size_ge a).trans ha
  change _ ≤ outputPolynomial.eval s
  rw [eval_output]
  simp only [sizeFormula, pointBudget, rowBound, changeBound, exponent]
  gcongr

theorem exists_short_answer (a : Fin n → ℚ) :
    ∃ (V : ZMatrix n) (d : FromReduction.Cert (FlatnessGeometry.E B.basisMatrix a)),
      Checked.run B.basisMatrix a V = some (encodeSharp d) ∧
      (encodeSharp d).length ≤ outputPolynomial.eval
        (rational_linear_system_encoding_size B.basisMatrix a) := by
  obtain ⟨V,_,hv⟩ := Checked.exists_run B.basisMatrix B.2
  obtain ⟨d,hd⟩ := hv a
  exact ⟨V,d,hd,output_length B V a hd⟩

end FlatnessBits.ChangeSize
