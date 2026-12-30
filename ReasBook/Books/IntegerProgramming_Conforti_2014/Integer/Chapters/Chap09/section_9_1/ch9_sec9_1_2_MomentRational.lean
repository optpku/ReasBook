/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_MomentDensity

/-! Every full dimensional compact rational input admits a witness to
the finite moment check. This existence argument does not bound its size. -/
namespace FlatnessBits.Moment
open FlatnessSupport Columns
open scoped Matrix
variable {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)

theorem cast_check (U : Matrix (Fin m) (Fin n) ℚ) (s w : Fin m → ℚ)
    (hw : ∀ i, 0 ≤ w i) (h :
      let V := U.map (Rat.castHom ℝ)
      let r := fun i => (s i : ℝ)
      let z := fun i => (w i : ℝ)
      residue V r z < 1 ∧ mass r z + (n + 1 : ℝ) * residue V r z < n + 1) :
    check U s w = true := by
  let V := U.map (Rat.castHom ℝ)
  let r := fun i => (s i : ℝ)
  let z := fun i => (w i : ℝ)
  have er : residue V r z = ((residue U s w : ℚ) : ℝ) := by
    simp [residue,V,r,z,first,second,Matrix.one_apply,apply_ite Rat.cast]
  have em : mass r z = ((mass s w : ℚ) : ℝ) := by simp [mass,r,z]
  change residue V r z < 1 ∧ mass r z + (n + 1 : ℝ) * residue V r z < n + 1 at h
  rw [er,em] at h
  simp only [check,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨hw,by exact_mod_cast h.1,by exact_mod_cast h.2.le⟩

theorem complete (hi : (interior (rational_matrix_polyhedron A b)).Nonempty)
    (hc : IsCompact (rational_matrix_polyhedron A b)) :
    ∃ (M D : Shape n) (a : Fin n → ℚ) (w : Fin m → ℚ), accepts w A b M D a = true := by
  let R := A.map (Rat.castHom ℝ)
  let d := fun i => (b i : ℝ)
  obtain ⟨B,c,z,hd,hu,hw,hm,hr⟩ := real_data A b hi hc
  obtain ⟨D,a,v,hp,hs⟩ := rational_window R d (contract R d B c z hd hu hw hm hr)
  let w := fun i => |v i|
  let V := D.map (Rat.castHom ℝ)
  let q := fun i => (a i : ℝ)
  let s := b - A *ᵥ a
  have hdet : IsUnit D.det := by
    have he : IsUnit V.det := hp.1
    rw [isUnit_iff_ne_zero] at he ⊢
    intro h0
    apply he
    rw [show V.det = Rat.castHom ℝ D.det from ((Rat.castHom ℝ).map_det D).symm,h0,map_zero]
  have es : (fun i => (s i : ℝ)) = d - R *ᵥ q := by
    ext i
    simp [s,d,R,q,Matrix.mulVec,dotProduct]
  have ew : (fun i => (w i : ℝ)) = fun i => |(v i : ℝ)| := by ext; simp [w]
  have hu' (i : Fin m) : euclideanNorm ((R * V) i) ≤ (d - R *ᵥ q) i := by
    by_cases h : R i = 0
    · have hu0 : euclideanNorm ((R * B) i) ≤ (d - R *ᵥ c) i := hu i
      have ez (X : Matrix (Fin n) (Fin n) ℝ) : (R * X) i = 0 := by
        ext; simp [Matrix.mul_apply,h]
      simpa [ez,Matrix.mulVec,h,dotProduct] using hu0
    exact (hs i h).le
  refine ⟨D⁻¹,D,a,w,Bool.and_eq_true_iff.mpr ⟨?_,?_⟩⟩
  · simp only [AxisInner.result,Bool.and_eq_true,decide_eq_true_eq]
    refine ⟨Matrix.nonsing_inv_mul D hdet,fun i => ?_⟩
    have hn : euclideanNorm (((A * D).map (Rat.castHom ℝ)) i) ≤ (s i : ℝ) := by
      rw [Matrix.map_mul,show (s i : ℝ) = _ from congrFun es i]
      exact hu' i
    have hr0 := (euclideanNorm_nonneg _).trans hn
    have he := (sq_le_sq₀ (euclideanNorm_nonneg _) hr0).mpr hn
    rw [← dotProduct_self_eq_euclideanNorm_sq] at he
    refine ⟨show 0 ≤ s i by exact_mod_cast hr0,?_⟩
    apply (Rat.cast_le (K := ℝ)).mp
    simpa [s,dotProduct] using he
  · apply cast_check (A * D) s w (fun i => abs_nonneg _)
    dsimp only
    rw [Matrix.map_mul,es,ew]
    exact hp.2

end FlatnessBits.Moment
