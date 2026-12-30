/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_RationalOrthogonal
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_VertexLength
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_5.ch9_sec9_5_exercise_9_10_RestoreSize

/-! Encoding length at a size-reduced representative of Theorem 9.6.
Only the integral prefix determinants and condition (i) are used here. -/
namespace Conforti96.PrintedLength
open InnerProductSpace FlatnessBits Polynomial
variable {n : ℕ} (B : RationalBasis n) (V : Change n) (hv : IsUnit V.det)

theorem scaled (k : Fin n) :
    (B.prefixGramDet V k : ℝ) = ∏ i ∈ Finset.Iic k,
      ((B.rationalGramMatrix.den : ℝ) *
        ‖gramSchmidt ℝ (B.basisAfterUnimodular V hv) i‖^2) := by
  rw [B.prefixGramDet_cast_real V hv, Finset.prod_subtype (p := fun i ↦ i ∈ Set.Iic k)
    _ (fun _ ↦ Finset.mem_Iic), Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ]

theorem orthogonal (hp : phi B V ≤ phi B 1) (k : Fin n) :
    ‖gramSchmidt ℝ (B.basisAfterUnimodular V hv) k‖^2 ≤ (phi B 1 : ℝ) := by
  let b := B.basisAfterUnimodular V hv
  let d : ℝ := B.rationalGramMatrix.den
  let f (i : Fin n) := d * ‖gramSchmidt ℝ b i‖^2
  have hd : 1 ≤ d := by
    unfold d
    exact_mod_cast (show 1 ≤ B.rationalGramMatrix.den from
      Nat.pos_of_ne_zero B.rationalGramMatrix.den_ne_zero)
  have hprev : 1 ≤ ∏ i ∈ Finset.Iio k, f i := by
    by_cases h : (Finset.Iio k).Nonempty
    · let l := (Finset.Iio k).max' h
      have hl : l < k := Finset.mem_Iio.mp (Finset.max'_mem _ h)
      have he : Finset.Iio k = Finset.Iic l := by
        ext i
        rw [Finset.mem_Iic]
        exact ⟨fun hi ↦ Finset.le_max' _ _ hi, fun hi ↦ Finset.mem_Iio.mpr (hi.trans_lt hl)⟩
      rw [he]
      change 1 ≤ ∏ i ∈ Finset.Iic l, ((B.rationalGramMatrix.den : ℝ) *
        ‖gramSchmidt ℝ (B.basisAfterUnimodular V hv) i‖^2)
      rw [← scaled]
      exact_mod_cast (show 1 ≤ B.prefixGramDet V l from B.prefixGramDet_pos V hv l)
    · simp [Finset.not_nonempty_iff_eq_empty.mp h]
  have hle : (B.prefixGramDet V k).natAbs ≤ phi B 1 :=
    (Finset.single_le_prod' (s := Finset.univ) (f := fun i ↦ (B.prefixGramDet V i).natAbs)
      (fun i _ ↦ Int.natAbs_pos.mpr (B.prefixGramDet_pos V hv i).ne') (Finset.mem_univ k)).trans hp
  have he : (B.prefixGramDet V k : ℝ) = ∏ i ∈ Finset.Iic k, f i := scaled B V hv k
  rw [Finset.Iic_eq_cons_Iio, Finset.prod_cons] at he
  calc
    _ ≤ f k := le_mul_of_one_le_left (sq_nonneg _) hd
    _ ≤ (B.prefixGramDet V k : ℝ) := he.symm ▸
      le_mul_of_one_le_right (mul_nonneg (zero_le_one.trans hd) (sq_nonneg _)) hprev
    _ ≤ _ := by
      have : B.prefixGramDet V k ≤ (phi B 1 : ℤ) := by omega
      exact_mod_cast this

theorem column (hp : phi B V ≤ phi B 1)
    (hc : basis_reduction_condition_i (B.basisAfterUnimodular V hv)) (j : Fin n) :
    ‖B.basisAfterUnimodular V hv j‖ ≤ ((n : ℝ) + 1) * phi B 1 := by
  let b := B.basisAfterUnimodular V hv
  let g := gramSchmidt ℝ b
  have hg (i : Fin n) : ‖g i‖ ≤ (phi B 1 : ℝ) := by
    have h : ‖g i‖^2 ≤ (phi B 1 : ℝ) := orthogonal B V hv hp i
    have h1 : (1 : ℝ) ≤ phi B 1 := by
      exact_mod_cast (show 1 ≤ phi B 1 from positive B 1 (by simp))
    nlinarith
  have he : b j = g j + ∑ i ∈ Finset.Iio j, (ℝ ∙ g i).starProjection (b j) :=
    (sub_eq_iff_eq_add.mp (gramSchmidt_def ℝ b j).symm)
  have hproj (i : Fin n) (hi : i ∈ Finset.Iio j) :
      ‖(ℝ ∙ g i).starProjection (b j)‖ ≤ (phi B 1 : ℝ) := by
    have h : |gram_schmidt_coefficient b j i| ≤ 1/2 := hc (Finset.mem_Iio.mp hi)
    simp only [gram_schmidt_coefficient, coe_gramSchmidtBasis] at h
    rw [Submodule.starProjection_singleton, norm_smul, Real.norm_eq_abs, real_inner_comm]
    simp only [RCLike.ofReal_real_eq_id, id_eq]
    exact (mul_le_of_le_one_left (norm_nonneg _) (h.trans (by norm_num))).trans (hg i)
  change ‖b j‖ ≤ _
  rw [he]
  refine (norm_add_le _ _).trans ((add_le_add (hg j) ((norm_sum_le _ _).trans
    (Finset.sum_le_sum hproj))).trans ?_)
  simp only [Finset.sum_const, nsmul_eq_mul]
  have hcard : ((Finset.Iio j).card : ℝ) ≤ n := by exact_mod_cast
    (show (Finset.Iio j).card ≤ n by simp)
  rw [add_mul, one_mul, add_comm (phi B 1 : ℝ)]
  gcongr

noncomputable def inverse (A : RationalBasis n) : RationalBasis n :=
  ⟨A.basisMatrix⁻¹, by
    rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv]
    exact A.nonsingular.inv⟩

theorem entry (hp : phi B V ≤ phi B 1)
    (hc : basis_reduction_condition_i (B.basisAfterUnimodular V hv)) (i j : Fin n) :
    (V i j).natAbs ≤ n * (2 ^ (inverse B).encodingSize * ((n + 1) * phi B 1)) := by
  let Y := B.basisMatrix * V.map (Int.castRingHom ℚ)
  have hy (k : Fin n) : |Y k j| ≤ ((n : ℚ) + 1) * phi B 1 := by
    have h := (PiLp.norm_apply_le (B.basisAfterUnimodular V hv j) k).trans
      (column B V hv hp hc j)
    rw [B.basisAfterUnimodular_apply V hv] at h
    change ‖(Y k j : ℝ)‖ ≤ _ at h
    rw [Real.norm_eq_abs] at h
    exact_mod_cast h
  have he : (inverse B).basisMatrix * Y = V.map (Int.castRingHom ℚ) := by
    change B.basisMatrix⁻¹ * (B.basisMatrix * _) = _
    rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ B.nonsingular, Matrix.one_mul]
  have hh : |(V i j : ℚ)| ≤ (n : ℚ) *
      (2 ^ (inverse B).encodingSize * (((n : ℚ) + 1) * phi B 1)) := by
    change |(V.map (Int.castRingHom ℚ)) i j| ≤ _
    rw [← he, Matrix.mul_apply]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have ht := Finset.sum_le_sum (s := Finset.univ) (fun k _ ↦
      mul_le_mul (coeff_le (inverse B) i k) (hy k) (abs_nonneg _) (by positivity))
    simpa only [abs_mul, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
      using ht
  have hz : |V i j| ≤ ((n * (2 ^ (inverse B).encodingSize * ((n + 1) * phi B 1)) : ℕ) : ℤ) :=
    by exact_mod_cast hh
  rw [← Int.natCast_natAbs] at hz
  exact_mod_cast hz

theorem dimension : n ≤ B.encodingSize := by
  by_cases hn : n = 0
  · omega
  let i : Fin n := ⟨0, Nat.pos_of_ne_zero hn⟩
  rw [B.encodingSize_eq_sum]
  refine le_trans ?_ (Finset.single_le_sum (f := fun k ↦
    ∑ j, EncodingSize.rational (B.basisMatrix k j)) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i))
  have h (j : Fin n) : 1 ≤ EncodingSize.rational (B.basisMatrix i j) := by
    rw [EncodingSize.rational_eq]
    omega
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun j _ ↦ h j)

noncomputable def digits (p : Polynomial ℕ) : Polynomial ℕ :=
  X + (p + ((X + 1) + ((X + (X + 4 * X)) * X) * X)) + 2

theorem entry_size (hp : phi B V ≤ phi B 1)
    (hc : basis_reduction_condition_i (B.basisAfterUnimodular V hv))
    (p : Polynomial ℕ) (hs : (inverse B).encodingSize ≤ p.eval B.encodingSize) (i j : Fin n) :
    EncodingSize.integer (V i j) ≤ (digits p).eval B.encodingSize := by
  let s := B.encodingSize
  have hn : n ≤ s := dimension B
  have he := (entry B V hv hp hc i j).trans (Nat.mul_le_mul
    (hn.trans Nat.lt_two_pow_self.le) (Nat.mul_le_mul
      (Nat.pow_le_pow_right (by decide) hs) (Nat.mul_le_mul
        ((Nat.succ_le_succ hn).trans Nat.lt_two_pow_self.le) (initial B))))
  have hi : (V i j).natAbs ≤ 2 ^ (s + (p.eval s + ((s + 1) + ((s + (s + 4 * s)) * s) * s))) := by
    simp only [pow_add]
    refine he.trans ?_
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right (by decide)
        (Nat.mul_le_mul (Nat.mul_le_mul (Nat.add_le_add hn (Nat.add_le_add hn le_rfl)) hn) hn))))
  rw [EncodingSize.integer_eq]
  simp only [digits, eval_add, eval_mul, eval_X, eval_ofNat, eval_one]
  refine Nat.add_le_add_right (Nat.size_le.mpr ?_) 1
  rw [pow_succ]
  exact hi.trans_lt (lt_mul_of_one_lt_right (by positivity) (by decide))

theorem polynomial : ∃ p : Polynomial ℕ, ∀ {n : ℕ} (B : RationalBasis n) (V : Change n)
    (hv : IsUnit V.det), phi B V ≤ phi B 1 →
    basis_reduction_condition_i (B.basisAfterUnimodular V hv) →
    RestoreSize.matrixSize V ≤ p.eval B.encodingSize := by
  obtain ⟨p, hp⟩ := rational_matrix_inverse_encoding_size_is_polynomially_bounded
  refine ⟨X * (X * digits p), ?_⟩
  intro n B V hv hphi hc
  have hs : (inverse B).encodingSize ≤ p.eval B.encodingSize := hp n B.basisMatrix B.nonsingular
  have hn := dimension B
  calc
    _ ≤ ∑ _i : Fin n, ∑ _j : Fin n, (digits p).eval B.encodingSize :=
      Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ entry_size B V hv hphi hc p hs i j
    _ = n * (n * (digits p).eval B.encodingSize) := by simp
    _ ≤ _ := by
      rw [eval_mul, eval_X, eval_mul, eval_X]
      exact Nat.mul_le_mul hn (Nat.mul_le_mul_right _ hn)

end Conforti96.PrintedLength
