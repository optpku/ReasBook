/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_MomentCheck

/-! Identify a supporting contact of the normalized polytope with an
actual inequality. Zero rows are allowed but never chosen as contacts. -/
namespace FlatnessBits.Moment
open Filter Topology FlatnessSupport
open scoped Matrix
variable {m n : ℕ} (U : Matrix (Fin m) (Fin n) ℝ) (s : Fin m → ℝ)

theorem row_norm (h : ∀ y, euclideanNorm y ≤ 1 → U *ᵥ y ≤ s) (i : Fin m) :
    euclideanNorm (U i) ≤ s i := by
  by_cases hz : euclideanNorm (U i) = 0
  · rw [hz]
    simpa using
      h 0 (by simp [euclideanNorm]) i
  have he : euclideanNorm ((euclideanNorm (U i))⁻¹ • U i) ≤ 1 := by
    rw [euclideanNorm_smul,abs_inv,abs_of_nonneg (euclideanNorm_nonneg _),inv_mul_cancel₀ hz]
  have hi : U i ⬝ᵥ (euclideanNorm (U i))⁻¹ • U i ≤ s i := h _ he i
  rwa [dotProduct_smul,smul_eq_mul,dotProduct_self_eq_euclideanNorm_sq,sq,
    ← mul_assoc,inv_mul_cancel₀ hz,one_mul] at hi

theorem contact_row (h : ∀ i, euclideanNorm (U i) ≤ s i)
    {u : Fin n → ℝ} (hu : euclideanNorm u = 1)
    (hs : ∀ x, U *ᵥ x ≤ s → u ⬝ᵥ x ≤ 1) :
    ∃ i, 0 < s i ∧ U i = s i • u := by
  have he : u ⬝ᵥ u = 1 := by rw [dotProduct_self_eq_euclideanNorm_sq,hu,one_pow]
  have hn (i : Fin m) := (euclideanNorm_nonneg _).trans (h i)
  have ha : ∃ i, 0 < s i ∧ U i ⬝ᵥ u = s i := by
    by_contra! hno
    have hf : ∀ᶠ t : ℝ in 𝓝 1, ∀ i, t * (U i ⬝ᵥ u) ≤ s i := by
      apply eventually_all.mpr
      intro i
      rcases (hn i).eq_or_lt with hi|hi
      · have hz := euclideanNorm_eq_zero.mp (le_antisymm ((h i).trans hi.ge)
          (euclideanNorm_nonneg _))
        simp [hz,← hi]
      have hd : U i ⬝ᵥ u ≤ s i := (le_abs_self _).trans
        ((abs_dotProduct_le_euclideanNorm_mul _ _).trans (by rw [hu,mul_one]; exact h i))
      have hc : ContinuousAt (fun t : ℝ => t * (U i ⬝ᵥ u)) 1 := by fun_prop
      exact (hc.eventually_lt (continuousAt_const (y := s i))
        (by simpa using lt_of_le_of_ne hd (hno i hi))).mono fun _ ht => ht.le
    obtain ⟨t,ht,hgt⟩ := ((hf.filter_mono (nhdsWithin_le_nhds (s := Set.Ioi 1))).and
      eventually_mem_nhdsWithin).exists
    have ht' := hs (t • u) (fun i => by
      change U i ⬝ᵥ t • u ≤ s i
      rw [dotProduct_smul,smul_eq_mul]
      exact ht i)
    rw [dotProduct_smul,smul_eq_mul,he,mul_one] at ht'
    exact (not_lt.mpr ht') hgt
  obtain ⟨i,hi,hii⟩ := ha
  refine ⟨i,hi,sub_eq_zero.mp (euclideanNorm_eq_zero.mp ?_)⟩
  have hl := (sq_le_sq₀ (euclideanNorm_nonneg _) hi.le).mpr (h i)
  have hsq : euclideanNorm (U i - s i • u) ^ 2 ≤ 0 := by
    rw [← dotProduct_self_eq_euclideanNorm_sq,sub_dotProduct,dotProduct_sub,
      smul_dotProduct,dotProduct_sub,dotProduct_smul,dotProduct_smul,
      smul_eq_mul,smul_eq_mul,smul_eq_mul,dotProduct_comm u (U i),hii,he,
      dotProduct_self_eq_euclideanNorm_sq]
    linarith
  nlinarith

end FlatnessBits.Moment
