/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_RationalCenter

/-! Theorem 9.7(2). Reserve slack on both sides of the rational approximation.
This proves strict geometric containment without a complexity assertion. -/
open scoped Matrix
open FlatnessGeometry FlatnessSupport

namespace FlatnessBits.StrictRounding
open Columns RationalCenter
variable {n : ℕ}

theorem nested (A : Matrix (Fin n) (Fin n) ℝ) (ha : IsUnit A.det) (b : Fin n → ℝ)
    {r s : ℝ} (hr : 0 < r) (hrs : r < s) :
    directAffineEuclideanBall (r • A) b ⊆ interior (directAffineEuclideanBall (s • A) b) := by
  let f (x : Fin n → ℝ) := euclideanNorm (A⁻¹ *ᵥ (x - b))
  have hf : Continuous f := continuous_euclideanNorm.comp
    (Continuous.matrix_mulVec continuous_const (continuous_id.sub continuous_const))
  have hop : IsOpen {x | f x < s} := isOpen_lt hf continuous_const
  have hsub : {x | f x < s} ⊆ directAffineEuclideanBall (s • A) b :=
    fun x hx ↦ (scaled_iff A ha b x (hr.trans hrs)).mpr (le_of_lt hx)
  exact fun x hx ↦ interior_maximal hsub hop (((scaled_iff A ha b x hr).mp hx).trans_lt hrs)

theorem dilate_interior (b : Fin n → ℝ) {t : ℝ} (ht : t ≠ 0)
    (S : Set (Fin n → ℝ)) :
    (fun x ↦ b + t • (x - b)) '' interior S ⊆
      interior ((fun x ↦ b + t • (x - b)) '' S) := by
  let g (x : Fin n → ℝ) := b + t⁻¹ • (x - b)
  have hg : Continuous g := by unfold g; fun_prop
  have hsub : g ⁻¹' interior S ⊆ (fun x ↦ b + t • (x - b)) '' S := by
    intro x hx
    refine ⟨g x, interior_subset hx, ?_⟩
    simp only [g, add_sub_cancel_left, smul_inv_smul₀ ht, add_sub_cancel]
  rintro _ ⟨x,hx,rfl⟩
  apply interior_maximal hsub (isOpen_interior.preimage hg)
  change g _ ∈ interior S
  simpa only [g, add_sub_cancel_left, inv_smul_smul₀ ht, add_sub_cancel] using hx

theorem exists_data (K : ConvexBody (Fin n → ℝ))
    (hfull : (interior (K : Set (Fin n → ℝ))).Nonempty) :
    ∃ (C : Columns.Shape n) (q : Fin n → ℚ), IsUnit C.det ∧
      E (innerMatrix C) q ⊆ interior (K : Set (Fin n → ℝ)) ∧
      (K : Set (Fin n → ℝ)) ⊆ interior (E C q) := by
  by_cases hn : n = 0
  · subst n
    obtain ⟨C,q,hC,hin,hout⟩ := rational_data K hfull
    refine ⟨C,q,hC,?_,?_⟩
    · obtain ⟨x,hx⟩ := hfull
      intro y _
      rwa [Subsingleton.elim y x]
    · intro y _
      exact interior_mono hout (by
        obtain ⟨x,hx⟩ := hfull
        rwa [Subsingleton.elim y x])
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
    (σ := 1 - 5 * δ / 3) (τ := 1 - 4 * δ / 3) (by linarith) (by linarith) (by linarith)
  let C : Shape n := ((n : ℚ) + 1)⁻¹ • D
  have he : innerMatrix C = D := smul_inv_smul₀ (by positivity : (n : ℚ) + 1 ≠ 0) _
  have hc : IsUnit C.det := by
    rw [show C = ((n : ℚ) + 1)⁻¹ • D from rfl, Matrix.det_smul]
    exact (isUnit_iff_ne_zero.mpr (by positivity)).mul hu
  refine ⟨C,q,hc,?_,?_⟩
  · rw [he]
    exact hhi.trans ((nested A ha b (by linarith) (by linarith)).trans (interior_mono hinner))
  · rw [outer_eq_dilation,he]
    have hs : directAffineEuclideanBall ((1 - 2 * δ) • A) b ⊆ interior (E D q) :=
      (nested A ha b (by linarith) (by linarith)).trans (interior_mono hlo)
    exact houter.trans ((Set.image_mono hs).trans (dilate_interior b (by positivity) (E D q)))

end FlatnessBits.StrictRounding
