/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.NumberTheory.NumberField.Discriminant.Basic
public import Mathlib.NumberTheory.NumberField.Units.Basic
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
public import Mathlib.Analysis.Real.Sqrt

/-! # Lemma 5.40 · Keune, *Number Fields* -/

@[expose] public section

universe u

noncomputable section

open scoped NumberField Matrix IntermediateField ComplexConjugate

namespace NumberField

variable {K : Type u} [Field K] [NumberField K]

/-- The real inequality controlling the three-embedding determinant. -/
private theorem cubic_discriminant_real_bound (r s t : ℝ) (hrs : r * s = 1) (hsq : s ^ 2 < 1) :
    (1-t^2)*(r+s-2*t)^2 < r^2+6 := by
  let y := r + s
  let b := y*t+2*(1-t^2)
  have hy : y^2 = r^2 + 2 + s^2 := by
    dsimp [y]
    linear_combination 2 * hrs
  have he : (1-t^2)*(y-2*t)^2 = y^2+4-(4*t^2+b^2) := by dsimp [b]; ring
  change (1-t^2)*(y-2*t)^2 < r^2+6
  rw [he, hy]
  suffices herr : s^2 < 4*t^2+b^2 by linarith
  by_cases hsmall : s^2 < 4*t^2
  · linarith [sq_nonneg b]
  · push Not at hsmall
    have hs' : y*s = 1+s^2 := by dsimp [y]; linear_combination hrs
    have hb : (y^2+4)*(4*t^2+b^2) = (4*t+y*b)^2+(4*(1-t^2))^2 := by
      dsimp [b]; ring
    have hb2 : (y^2+4)*s^2 = (1+s^2)^2+4*s^2 := by
      rw [← hs']
      ring
    have hlt : (1+s^2)^2+4*s^2 < (4-s^2)^2 := by nlinarith only [hsq]
    have hmd : (4-s^2)^2 ≤ (4*(1-t^2))^2 := by
      apply pow_le_pow_left₀ (by linarith : 0 ≤ 4-s^2) _ 2
      linarith
    have hm : (y^2+4)*s^2 < (y^2+4)*(4*t^2+b^2) := by
      rw [hb2, hb]
      linarith [hlt.trans_le hmd, sq_nonneg (4*t+y*b)]
    exact lt_of_mul_lt_mul_left hm (by positivity)

/-- Bound the squared norm of the Vandermonde product when the real modulus times
the squared complex modulus is one. -/
private theorem cubic_discriminant_vandermonde_bound (a x : ℝ) (z : ℂ) (ha : 1 < a) (hx : |x| = a)
    (h : a * Complex.normSq z = 1) :
    Complex.normSq (z - (x : ℂ)) ^ 2 * Complex.normSq (conj z - z) < 4*a^3+24 := by
  let m := √a
  have hm : m^2 = a := Real.sq_sqrt (by linarith)
  let r := m*x
  let s := r⁻¹
  let t := m*z.re
  have hx2 : x^2 = a^2 := by rw [← hx, sq_abs]
  have hr2 : r^2 = a^3 := by dsimp [r]; rw [mul_pow, hm, hx2]; ring
  have hr : 1 < r^2 := by rw [hr2]; exact one_lt_pow₀ ha (by norm_num)
  have hr0 : r ≠ 0 := by rintro he; simp [he] at hr; linarith only [hr]
  have hrs : r*s = 1 := mul_inv_cancel₀ hr0
  have hs : s^2 < 1 := by
    dsimp [s]; rw [inv_pow]
    exact inv_lt_one_of_one_lt₀ hr
  have hz : a*(z.re^2+z.im^2) = 1 := by simpa [Complex.normSq_apply, pow_two] using h
  have hdiff : a*Complex.normSq (z - (x : ℂ)) = r*(r+s-2*t) := by
    rw [Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, sub_zero]
    dsimp [t]
    have hcross : r*m = a*x := by dsimp [r]; linear_combination x*hm
    have hrsq : r*r = a*x^2 := by dsimp [r]; linear_combination x^2*hm
    calc
      _ = a*(z.re^2+z.im^2) + a*x^2 - 2*(a*x)*z.re := by ring
      _ = r*(r+s-2*(m*z.re)) := by
        rw [hz, ← hrsq, ← hcross, ← hrs]
        ring
  have hconj : a*Complex.normSq (conj z - z) = 4*(1-t^2) := by
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.conj_re, sub_self, mul_zero,
      Complex.sub_im, Complex.conj_im, zero_add]
    dsimp [t]
    linear_combination 4 * hz + (4*z.re^2) * hm
  have he :
      Complex.normSq (z - (x : ℂ)) ^ 2 * Complex.normSq (conj z - z) =
        4*((1-t^2)*(r+s-2*t)^2) := by
    apply (mul_left_cancel₀ (a := a^3) (by positivity))
    calc
      _ = (a*Complex.normSq (z - (x : ℂ)))^2 * (a*Complex.normSq (conj z-z)) := by ring
      _ = _ := by rw [hdiff, hconj, mul_pow, hr2]; ring
  rw [he]
  have haux := cubic_discriminant_real_bound r s t hrs hs
  rw [hr2] at haux
  linarith

theorem abs_discr_lt_four_mul_cube_add_twenty_four (hdeg : Module.finrank ℚ K = 3)
    (hnr : InfinitePlace.nrRealPlaces K = 1) {w : InfinitePlace K}
    (hw : InfinitePlace.IsReal w) {ν : (𝓞 K)ˣ} (hν : 1 < w ν) :
    |(NumberField.discr K : ℝ)| < 4 * (w ν) ^ 3 + 24 := by
  classical
  have hc : InfinitePlace.nrComplexPlaces K = 1 := by
    have hh := InfinitePlace.card_add_two_mul_card_eq_rank K
    omega
  obtain ⟨⟨v,hv⟩⟩ : Nonempty {v : InfinitePlace K // v.IsComplex} :=
    Fintype.card_pos_iff.mp (by simp [hc])
  let ar : K →+* ℂ := w.embedding
  let ac : K →+* ℂ := v.embedding
  let ab : K →+* ℂ := ComplexEmbedding.conjugate ac
  have hreal : ComplexEmbedding.IsReal ar := InfinitePlace.isReal_iff.mp hw
  have hcomplex : ¬ComplexEmbedding.IsReal ac := InfinitePlace.isComplex_iff.mp hv
  have hcomplex' : ¬ComplexEmbedding.IsReal ab := fun hh =>
    hcomplex (ComplexEmbedding.isReal_conjugate_iff.mp hh)
  let f : Fin 3 → (K →ₐ[ℚ] ℂ) := ![RingHom.equivRatAlgHom ar,
    RingHom.equivRatAlgHom ac, RingHom.equivRatAlgHom ab]
  have h₁ : ar ≠ ac := fun e => hcomplex (e ▸ hreal)
  have h₂ : ar ≠ ab := fun e => hcomplex' (e ▸ hreal)
  have h₃ : ac ≠ ab := fun e => hcomplex (ComplexEmbedding.isReal_iff.mpr e.symm)
  have hi : Function.Injective f := by
    intro i j e
    fin_cases i <;> fin_cases j <;> try rfl
    all_goals
      have he := RingHom.equivRatAlgHom.injective (by exact e)
      exfalso
      first | exact h₁ he | exact h₂ he | exact h₃ he |
        exact h₁ he.symm | exact h₂ he.symm | exact h₃ he.symm
  let e : Fin 3 ≃ (K →ₐ[ℚ] ℂ) := Equiv.ofBijective f <|
    (Fintype.bijective_iff_injective_and_card f).2
      ⟨hi, by simp [AlgHom.card, hdeg]⟩
  let u : K := ν
  let x : ℝ := (ar u).re
  let z : ℂ := ac u
  let a : ℝ := w ν
  have hxu : ar u = (x : ℂ) := by
    apply (Complex.re_add_im (ar u)).symm.trans
    have ht : (ar u).im = 0 := Complex.conj_eq_iff_im.mp
      (RingHom.congr_fun (ComplexEmbedding.isReal_iff.mp hreal) u)
    simp [x, ht]
  have hxa : |x| = a := by
    have htmp : ‖ar u‖ = a := InfinitePlace.norm_embedding_eq w u
    rwa [hxu, Complex.norm_real, Real.norm_eq_abs] at htmp
  have hprod : a * Complex.normSq z = 1 := by
    have hnorm : ‖algebraMap ℚ ℂ (Algebra.norm ℚ u)‖ = 1  := by
      change ‖(Algebra.norm ℚ u : ℂ)‖ = 1
      rw [Complex.norm_ratCast, ← Rat.cast_abs]
      change ((|Algebra.norm ℚ (ν : K)| : ℚ) : ℝ) = 1
      rw [Units.norm, Rat.cast_one]
    rw [Algebra.norm_eq_prod_embeddings ℚ ℂ u,
      ← Fintype.prod_equiv e (fun i => e i u) (fun g : K →ₐ[ℚ] ℂ => g u) (fun _ => rfl)] at hnorm
    rw [Fin.prod_univ_three] at hnorm
    change ‖ar u * z * (ComplexEmbedding.conjugate ac) u‖ = 1 at hnorm
    simpa [map_mul, norm_mul, hxu, Complex.norm_real, Real.norm_eq_abs, hxa, z,
      ← Complex.normSq_eq_norm_sq, ← pow_two, mul_assoc] using hnorm
  have hz_lt : ‖z‖ < a := by
    have hz : a * ‖z‖ ^ 2 = 1 := by simpa [Complex.normSq_eq_norm_sq] using hprod
    by_contra! h
    have hza := one_lt_pow₀ (hν.trans_le h) (by norm_num : 2 ≠ 0)
    nlinarith [mul_le_mul_of_nonneg_right hν.le (sq_nonneg ‖z‖)]
  have hax : ar u ≠ z := by
    apply_fun Norm.norm
    rw [hxu, Complex.norm_real, Real.norm_eq_abs, hxa]
    exact ne_of_gt hz_lt
  have hnonrat : u ∉ (⊥ : IntermediateField ℚ K) := by
    intro hu
    obtain ⟨q,hq⟩ := IntermediateField.mem_bot.mp hu
    apply hax
    change ar u = ac u
    rw [← hq]
    simp [ar, ac]
  letI := IntermediateField.isSimpleOrder_of_finrank_prime ℚ K (by rw [hdeg]; decide)
  have hu : ℚ⟮u⟯ = (⊤ : IntermediateField ℚ K) := by
    rcases eq_bot_or_eq_top ℚ⟮u⟯ with hh | hh
    · exact (hnonrat (hh ▸ IntermediateField.mem_adjoin_simple_self ℚ u)).elim
    · exact hh
  have hzinj : z ≠ conj z := by
    intro heq
    let T : IntermediateField ℚ K := ⊤
    let g := (RingHom.equivRatAlgHom ac).comp T.val
    let g' := (RingHom.equivRatAlgHom ab).comp T.val
    have hgg : g = g' := by
      apply IntermediateField.algHom_ext_of_eq_adjoin ℚ hu.symm
      intro y hy
      obtain rfl : y = u := Set.mem_singleton_iff.mp hy
      exact heq
    exact h₃ <| RingHom.ext fun q =>
      DFunLike.congr_fun hgg ⟨q, IntermediateField.mem_top⟩
  have hax' : ar u ≠ conj z := by
    apply_fun Norm.norm
    rw [hxu, Complex.norm_real, Real.norm_eq_abs, hxa, Complex.norm_conj]
    exact ne_of_gt hz_lt
  let family : Fin 3 → K := fun i => u ^ i.val
  let δ := (z - ar u) * (conj z - ar u) * (conj z - z)
  have hδ : δ ≠ 0 := mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hax.symm)
    (sub_ne_zero.mpr hax'.symm)) (sub_ne_zero.mpr hzinj.symm)
  have hd :
      algebraMap ℚ ℂ (Algebra.discr ℚ family) = δ^2 := by
    rw [Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two ℚ ℂ family e]
    congr 1
    rw [Matrix.det_fin_three]
    change (ar (u^0) * (ac (u^1)) * (ab (u^2))
      - ar (u^0) * (ab (u^1)) * (ac (u^2))
      - ac (u^0) * (ar (u^1)) * (ab (u^2))
      + ac (u^0) * (ab (u^1)) * (ar (u^2))
      + ab (u^0) * (ar (u^1)) * (ac (u^2))
      - ab (u^0) * (ac (u^1)) * (ar (u^2))) = δ
    simp only [map_pow, pow_zero, pow_one, map_one, one_mul, δ, z, ab, ComplexEmbedding.conjugate_coe_eq]
    ring
  let bZ := Module.finBasisOfFinrankEq ℤ (𝓞 K) (n := 3) (by
    rw [RingOfIntegers.rank, hdeg])
  let bQ := bZ.localizationLocalization ℚ (nonZeroDivisors ℤ) K
  let M : Matrix (Fin 3) (Fin 3) ℤ := fun i j => bZ.repr ((ν : 𝓞 K)^j.val) i
  have hfamily : family = bQ ᵥ* (M.map (algebraMap ℤ ℚ)).map (algebraMap ℚ K) := by
    ext j
    have hrepr := congrArg (algebraMap (𝓞 K) K)
      (bZ.sum_repr ((ν : 𝓞 K)^j.val))
    simp only [map_sum, map_pow] at hrepr
    simpa [Matrix.vecMul, dotProduct, Matrix.map_apply, family, M, bQ, u,
      Module.Basis.localizationLocalization_apply, Algebra.smul_def, mul_comm,
      ← IsScalarTower.algebraMap_apply] using hrepr.symm
  have hf : Algebra.discr ℚ family = (algebraMap ℤ ℚ M.det)^2 * algebraMap ℤ ℚ (discr K) := by
    rw [hfamily, Algebra.discr_of_matrix_vecMul]
    rw [show (M.map (algebraMap ℤ ℚ)).det = algebraMap ℤ ℚ M.det from
      (RingHom.map_det (algebraMap ℤ ℚ) M).symm]
    rw [Algebra.discr_localizationLocalization ℤ (nonZeroDivisors ℤ) K, discr_eq_discr]
  have hM : M.det ≠ 0 := by
    rintro hzero
    rw [hf, hzero, map_zero, zero_pow (by decide : 2 ≠ 0), zero_mul, map_zero] at hd
    exact hδ (eq_zero_of_pow_eq_zero hd.symm)
  have hMd : (1 : ℝ) ≤ (M.det : ℝ)^2 := by
    have h₄ : 0 < M.det^2 := sq_pos_of_ne_zero hM
    exact_mod_cast (show (1 : ℤ) ≤ M.det^2 by omega)
  have hDQ :
      |(NumberField.discr K : ℝ)| ≤ |(Algebra.discr ℚ family : ℝ)| := by
    rw [hf]
    push_cast
    rw [abs_mul]
    change |(discr K : ℝ)| ≤ |((M.det : ℚ) : ℝ)^2| * |((discr K : ℚ) : ℝ)|
    simp only [Rat.cast_intCast, abs_of_nonneg (sq_nonneg (M.det : ℝ))]
    simpa using mul_le_mul_of_nonneg_right hMd (abs_nonneg (discr K : ℝ))
  have hnormδ : |(Algebra.discr ℚ family : ℝ)| = Complex.normSq δ := by
    have hnorm := congrArg Norm.norm hd
    change ‖(Algebra.discr ℚ family : ℂ)‖ = ‖δ ^ 2‖ at hnorm
    rwa [Complex.normSq_eq_norm_sq, ← norm_pow, ← Complex.norm_ratCast]
  have hprodδ : Complex.normSq δ =
      Complex.normSq (z - (x : ℂ)) ^ 2 * Complex.normSq (conj z - z) := by
    have H : conj z - (x : ℂ) = conj (z - (x : ℂ)) := by simp
    simp only [δ, hxu, Complex.normSq_mul, H, Complex.normSq_conj, pow_two]
  rw [hnormδ, hprodδ] at hDQ
  exact hDQ.trans_lt (cubic_discriminant_vandermonde_bound _ _ _ hν hxa hprod)

end NumberField
