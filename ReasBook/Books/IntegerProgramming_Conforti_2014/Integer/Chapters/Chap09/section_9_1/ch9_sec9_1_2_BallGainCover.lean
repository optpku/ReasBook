/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_BallGainExpand

/-! The strict multiplicative gap is sufficient without access to
the contact weights of a maximizing ellipsoid. -/
namespace FlatnessBits.BallGain
open FlatnessSupport
open scoped Matrix
variable {m n : ℕ}
variable (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)
  (B : Matrix (Fin n) (Fin n) ℝ) (c : Fin n → ℝ)

def Near : Prop :=
  ∀ (F : Matrix (Fin n) (Fin n) ℝ) (f : Fin n → ℝ),
    directAffineEuclideanBall F f ⊆ rational_matrix_polyhedron A b →
    |F.det| < |B.det| * gain n

theorem radius (h : directAffineEuclideanBall B c ⊆ rational_matrix_polyhedron A b)
    (he : Near A b B) (y : Fin n → ℝ) (hy : c + B *ᵥ y ∈ rational_matrix_polyhedron A b) :
    euclideanNorm y ≤ n + 1 := by
  by_contra! ht
  obtain ⟨F,f,hf,hl⟩ := escape A b B c y ht h hy
  exact (he F f hf).not_ge hl

open FlatnessGeometry Columns Moment

theorem valid (D : Shape n) (a : Fin n → ℚ) (h : BallCut.result A b D a = none)
    (he : Near A b (D.map (Rat.castHom ℝ))) :
    FrameRounding.Valid A b (system D⁻¹ a) := by
  have hs := (BallCut.all_safe A b D a).mp h
  have hb := (BallCut.safe_iff A b D a).mp hs
  have hd : IsUnit D.det := by
    have hp := he _ _ hb
    rw [isUnit_iff_ne_zero]
    intro hz
    rw [show (D.map (Rat.castHom ℝ)).det = Rat.castHom ℝ D.det from
      ((Rat.castHom ℝ).map_det D).symm,hz,map_zero,abs_zero,zero_mul] at hp
    exact (lt_irrefl _ hp)
  let M := D⁻¹
  have hi : M * D = 1 := Matrix.nonsing_inv_mul D hd
  have hu := AxisInner.unit_of_right M D hi
  have hin : AxisInner.result A b M D a = true := by
    simp only [AxisInner.result,Bool.and_eq_true,decide_eq_true_eq]
    exact ⟨hi,hs⟩
  refine ⟨outer M,a,?_,?_,?_,?_,?_⟩
  · rw [outer,Matrix.det_smul]
    exact (isUnit_iff_ne_zero.mpr (by positivity)).mul hu
  · rw [undo]
    exact ((AxisInner.correct A b M D a).mp hin).2
  · intro x hx
    let y := M.map (Rat.castHom ℝ) *ᵥ (x - fun j => (a j : ℝ))
    have eq : (fun j => (a j : ℝ)) + D.map (Rat.castHom ℝ) *ᵥ y = x := by
      unfold y M
      rw [Matrix.mulVec_mulVec,← Matrix.map_mul,Matrix.mul_nonsing_inv D hd,
        Matrix.map_one _ (map_zero _) (map_one _),Matrix.one_mulVec,add_sub_cancel]
    have hr := radius A b _ _ hb he y (by rwa [eq])
    have e : (outer M).map (Rat.castHom ℝ) = (n + 1 : ℝ)⁻¹ • M.map (Rat.castHom ℝ) := by
      ext i j
      simp [outer,Matrix.smul_apply,smul_eq_mul]
    rw [mem_E,e,Matrix.smul_mulVec,euclideanNorm_smul,abs_of_pos (by positivity),
      inv_mul_le_iff₀ (by positivity),mul_one]
    exact hr
  · rw [undo]
  · rw [undo]
    exact SystemReader.decode_encode ⟨n,n,M,a⟩

end FlatnessBits.BallGain
