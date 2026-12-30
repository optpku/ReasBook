/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_remark_9_9.Checked
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_Rounding

/-! Theorem 9.7(2), existence of rational data. Move the John center by less
than one quarter of the available slack in the normalized coordinates.
This is a geometric existence proof, without an algorithm for finding the center. -/

open scoped Matrix
open FlatnessGeometry FlatnessSupport

namespace FlatnessBits.RationalCenter
variable {n : ℕ}

theorem nearby (L : Matrix (Fin n) (Fin n) ℝ) (a : Fin n → ℝ)
    {δ : ℝ} (hd : 0 < δ) :
    ∃ q : Fin n → ℚ, euclideanNorm (L *ᵥ ((fun i ↦ (q i : ℝ)) - a)) < δ := by
  have hc : Continuous (fun x ↦ L *ᵥ (x - a)) := by
    apply continuous_pi
    intro i
    simp only [Matrix.mulVec, dotProduct, Pi.sub_apply]
    fun_prop
  have hr : DenseRange (fun q : Fin n → ℚ ↦ fun i ↦ (q i : ℝ)) :=
    DenseRange.piMap (f := fun _ : Fin n ↦ (Rat.cast : ℚ → ℝ)) (fun _ ↦ Rat.denseRange_cast)
  exact hr.exists_mem_open
    (isOpen_lt (continuous_euclideanNorm.comp hc) (continuous_const (y := δ)))
    ⟨a, by simpa [euclideanNorm] using hd⟩

theorem scaled_iff (A : Matrix (Fin n) (Fin n) ℝ) (ha : IsUnit A.det) (a x : Fin n → ℝ)
    {r : ℝ} (hr : 0 < r) :
    x ∈ directAffineEuclideanBall (r • A) a ↔ euclideanNorm (A⁻¹ *ᵥ (x - a)) ≤ r := by
  constructor
  · rintro ⟨u,hu,rfl⟩
    change euclideanNorm u ≤ 1 at hu
    rw [add_sub_cancel_left, Matrix.smul_mulVec, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ ha, Matrix.one_mulVec, euclideanNorm_smul, abs_of_pos hr]
    exact mul_le_of_le_one_right hr.le hu
  · intro hx
    refine ⟨r⁻¹ • (A⁻¹ *ᵥ (x - a)), ?_, ?_⟩
    · change euclideanNorm _ ≤ 1
      rwa [euclideanNorm_smul, abs_of_pos (inv_pos.mpr hr), inv_mul_le_iff₀ hr, mul_one]
    · dsimp only
      rw [Matrix.smul_mulVec, Matrix.mulVec_smul, smul_inv_smul₀ hr.ne',
        Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ ha, Matrix.one_mulVec, add_sub_cancel]

theorem shift (L : Matrix (Fin n) (Fin n) ℝ) (x a b : Fin n → ℝ) :
    euclideanNorm (L *ᵥ (x - b)) ≤ euclideanNorm (L *ᵥ (x - a)) + euclideanNorm (L *ᵥ (a - b)) := by
  calc
    _ = euclideanNorm (L *ᵥ (x - a) + L *ᵥ (a - b)) := by rw [← Matrix.mulVec_add, sub_add_sub_cancel]
    _ ≤ _ := by rw [euclideanNorm, WithLp.toLp_add]; exact norm_add_le _ _

theorem move (A : Matrix (Fin n) (Fin n) ℝ) (ha : IsUnit A.det) (a b : Fin n → ℝ)
    {K : Set (Fin n → ℝ)}
    (hin : directAffineEuclideanBall A a ⊆ K)
    (hout : K ⊆ (fun x ↦ a + (n : ℝ) • (x - a)) '' directAffineEuclideanBall A a)
    {δ : ℝ} (hd : 4 * ((n : ℝ) + 1) * δ = 1) (hpos : 0 < δ)
    (hb : euclideanNorm (A⁻¹ *ᵥ (b - a)) < δ) :
    directAffineEuclideanBall ((1 - δ) • A) b ⊆ K ∧
      K ⊆ (fun x ↦ b + ((n : ℝ) + 1) • (x - b)) '' directAffineEuclideanBall ((1 - 2 * δ) • A) b := by
  have hn : (0 : ℝ) ≤ n := by positivity
  have ht : 0 < (n : ℝ) + 1 := by positivity
  have hd' : δ ≤ 1/4 := by nlinarith
  have hm (x : Fin n → ℝ) := scaled_iff A ha a x zero_lt_one
  simp only [one_smul] at hm
  constructor
  · intro x hx
    apply hin
    apply (hm x).mpr
    have hx' := (scaled_iff A ha b x (show 0 < 1 - δ by linarith)).mp hx
    linarith [shift A⁻¹ x b a]
  · intro x hx
    have hxa : euclideanNorm (A⁻¹ *ᵥ (x - a)) ≤ n := by
      obtain ⟨y,hy,rfl⟩ := hout hx
      rw [add_sub_cancel_left, Matrix.mulVec_smul, euclideanNorm_smul, abs_of_nonneg hn]
      exact mul_le_of_le_one_right hn ((hm y).mp hy)
    have hab : euclideanNorm (A⁻¹ *ᵥ (a - b)) < δ := by
      rw [← neg_sub b a, Matrix.mulVec_neg, euclideanNorm, WithLp.toLp_neg, norm_neg]
      exact hb
    refine ⟨b + ((n : ℝ) + 1)⁻¹ • (x - b), ?_, ?_⟩
    · apply (scaled_iff A ha b _ (show 0 < 1 - 2 * δ by linarith)).mpr
      rw [add_sub_cancel_left, Matrix.mulVec_smul, euclideanNorm_smul,
        abs_of_pos (inv_pos.mpr ht), inv_mul_le_iff₀ ht]
      linarith [shift A⁻¹ x a b]
    · dsimp only
      rw [add_sub_cancel_left, smul_inv_smul₀ ht.ne', add_sub_cancel]

open Columns

theorem rational_data (K : ConvexBody (Fin n → ℝ)) (hfull : (interior (K : Set (Fin n → ℝ))).Nonempty) :
    ∃ (C : Shape n) (q : Fin n → ℚ), IsUnit C.det ∧ E (innerMatrix C) q ⊆ (K : Set (Fin n → ℝ)) ∧
      (K : Set (Fin n → ℝ)) ⊆ E C q := by
  by_cases hn : n = 0
  · subst n
    refine ⟨1,0,by simp,?_,?_⟩
    · obtain ⟨x,hx⟩ := hfull
      intro y _
      rw [Subsingleton.elim y x]
      exact interior_subset hx
    · intro y _
      rw [mem_E, show y = (fun i ↦ (((0 : Fin 0 → ℚ) i) : ℝ)) from Subsingleton.elim _ _]
      rw [sub_self, Matrix.mulVec_zero, euclideanNorm_eq_zero.mpr rfl]
      norm_num
  obtain ⟨A,a,ha,hin,hmax⟩ := existsDetMaximalDirectAffineEuclideanBall K hfull
  obtain ⟨hunit,hdet⟩ := normalizedBody_unitBall_subset_and_detMaximal K A a ha hin hmax
  have ht := normalizedContactMomentTarget_mem_convexHull_of_normalizedDetMaximal
    (normalizedBody K A a) hn (isCompact_normalizedBody K A a ha)
    (convex_normalizedBody K A a) hunit hdet
  have hout := (directAffineEuclideanBall_sandwich_of_target_mem_convexHull
    K A a hn ha hin ht).2
  let δ : ℝ := (4 * ((n : ℝ) + 1))⁻¹
  have hpos : 0 < δ := by unfold δ; positivity
  have hd : 4 * ((n : ℝ) + 1) * δ = 1 := mul_inv_cancel₀ (by positivity)
  have hsmall : δ ≤ 1/4 := by nlinarith [show (0 : ℝ) ≤ n by positivity]
  obtain ⟨q,hq⟩ := nearby A⁻¹ a hpos
  let b := fun i ↦ (q i : ℝ)
  obtain ⟨hinner,houter⟩ := move A ha a b hin hout hd hpos hq
  obtain ⟨D,hu,hlo,hhi⟩ := existsRationalEllipsoid_between_scaledDirectBalls A b ha
    (σ := 1 - 2 * δ) (τ := 1 - δ) (by linarith) (by linarith) (by linarith)
  let C : Shape n := ((n : ℚ) + 1)⁻¹ • D
  have he : innerMatrix C = D := smul_inv_smul₀ (by positivity : (n : ℚ) + 1 ≠ 0) _
  have hc : IsUnit C.det := by
    rw [show C = ((n : ℚ) + 1)⁻¹ • D from rfl, Matrix.det_smul]
    exact (isUnit_iff_ne_zero.mpr (by positivity)).mul hu
  refine ⟨C,q,hc,?_,?_⟩
  · rw [he]
    exact hhi.trans hinner
  · rw [outer_eq_dilation,he]
    exact houter.trans (Set.image_mono hlo)

theorem polyhedron_data {m : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)
    (hi : (interior (rational_matrix_polyhedron A b)).Nonempty)
    (hk : IsCompact (rational_matrix_polyhedron A b)) :
    ∃ (C : Shape n) (q : Fin n → ℚ) (V : ZMatrix n),
      IsUnit C.det ∧ E (innerMatrix C) q ⊆ rational_matrix_polyhedron A b ∧
      rational_matrix_polyhedron A b ⊆ E C q ∧ Checked.admissible (innerMatrix C) V = true ∧
      ∃ c : Sum (IntegralPointCertificate (rational_matrix_polyhedron A b))
        (FlatDirectionCertificate (rational_matrix_polyhedron A b)),
        Checked.run (innerMatrix C) q V = some (encodeCertificate c) := by
  obtain ⟨C,q,hc,hin,hout⟩ := rational_data (rationalMatrixPolyhedronConvexBody A b hi hk) hi
  obtain ⟨V,hv,hs⟩ := Checked.exists_run _ (innerMatrix_nonsingular hc)
  obtain ⟨d,hd⟩ := hs q
  refine ⟨C,q,V,hc,hin,hout,hv,liftCertificate hc hin hout d,?_⟩
  rw [encodeCertificate, liftCertificate_preserves_data]
  exact hd

/-- If the supplied rational matrix identities check, pass the actual
inner ellipsoid to the second stage. No real arithmetic is performed. -/
def checkedAnswer {m : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)
    (w : Rounding.Witness m n) (V : ZMatrix n) : Option Bits :=
  if Rounding.check A b w then Checked.run (innerMatrix w.C) w.a V else none

theorem checkedAnswer_sound {m : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)
    (w : Rounding.Witness m n) (V : ZMatrix n) {z : Bits}
    (hz : checkedAnswer A b w V = some z) :
    ∃ c : Sum (IntegralPointCertificate (rational_matrix_polyhedron A b))
      (FlatDirectionCertificate (rational_matrix_polyhedron A b)), z = encodeCertificate c := by
  unfold checkedAnswer at hz
  split at hz
  · rename_i ok
    obtain ⟨hc,hin,hout⟩ := Rounding.sound A b w ok
    obtain ⟨⟨d,hd⟩,_⟩ := Checked.run_spec _ _ _ hz
    refine ⟨liftCertificate hc hin hout d,?_⟩
    rw [encodeCertificate, liftCertificate_preserves_data]
    exact hd
  · contradiction

theorem checkedAnswer_available {m : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)
    (w : Rounding.Witness m n) (ok : Rounding.check A b w = true) :
    ∃ V z, checkedAnswer A b w V = some z := by
  have hc := (Rounding.sound A b w ok).1
  obtain ⟨V,_,hs⟩ := Checked.exists_run _ (innerMatrix_nonsingular hc)
  obtain ⟨d,hd⟩ := hs w.a
  exact ⟨V,encodeSharp d,by rw [checkedAnswer, if_pos ok, hd]⟩

end FlatnessBits.RationalCenter
