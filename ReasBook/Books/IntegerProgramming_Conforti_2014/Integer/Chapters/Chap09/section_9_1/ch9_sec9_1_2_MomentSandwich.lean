/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_MomentRadius

/-! The weighted row check returns the textbook dilation. The candidate
is given in inner coordinates, matching the first stage output format. -/
namespace FlatnessBits.Moment
open FlatnessSupport FlatnessGeometry Columns
open scoped Matrix
variable {m n : ℕ} (U : Matrix (Fin m) (Fin n) ℚ) (s w : Fin m → ℚ)

def check := decide (∀ i, 0 ≤ w i) &&
  (decide (residue U s w < 1) &&
   decide (mass s w + (n + 1 : ℚ) * residue U s w ≤ n + 1))

theorem bounded (h : check U s w = true)
    (hu : ∀ i, 0 ≤ s i ∧ U i ⬝ᵥ U i ≤ s i ^ 2)
    (y : Fin n → ℝ) (hy : U.map (Rat.castHom ℝ) *ᵥ y ≤ fun i => (s i : ℝ)) :
    euclideanNorm y ≤ n + 1 := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at h
  let V := U.map (Rat.castHom ℝ)
  let r := fun i => (s i : ℝ)
  let z := fun i => (w i : ℝ)
  have er : residue V r z = ((residue U s w : ℚ) : ℝ) := by
    simp [residue,V,r,z,first,second,Matrix.one_apply,apply_ite Rat.cast]
  have em : mass r z = ((mass s w : ℚ) : ℝ) := by simp [mass,r,z]
  refine radius V r z y (fun i => by unfold z; exact_mod_cast h.1 i) ?_ hy ?_ ?_
  · intro i
    have hi : euclideanNorm (V i) ^ 2 ≤ (s i : ℝ) ^ 2 := by
      rw [← dotProduct_self_eq_euclideanNorm_sq]
      simpa [V,dotProduct] using (Rat.cast_le (K := ℝ)).mpr (hu i).2
    exact (sq_le_sq₀ (euclideanNorm_nonneg _) (by exact_mod_cast (hu i).1 : (0:ℝ) ≤ s i)).mp hi
  · rw [er]
    exact_mod_cast h.2.1
  · rw [er,em]
    exact_mod_cast h.2.2

def outer (M : Shape n) := (n + 1 : ℚ)⁻¹ • M

theorem undo (M : Shape n) : innerMatrix (outer M) = M :=
  smul_inv_smul₀ (by positivity : (n + 1 : ℚ) ≠ 0) M

variable (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)
  (M D : Shape n) (a : Fin n → ℚ)

def accepts := AxisInner.result A b M D a && check (A * D) (b - A *ᵥ a) w

theorem sandwich (h : accepts w A b M D a = true) :
    IsUnit (outer M).det ∧ innerMatrix (outer M) = M ∧
    E M a ⊆ rational_matrix_polyhedron A b ∧ rational_matrix_polyhedron A b ⊆ E (outer M) a := by
  obtain ⟨hin,hw⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨hi,hsub⟩ := (AxisInner.correct A b M D a).mp hin
  have hd := AxisInner.unit_of_right M D hi
  have hu := of_decide_eq_true (Bool.and_eq_true_iff.mp hin).2
  refine ⟨?_,undo M,hsub,?_⟩
  · rw [outer,Matrix.det_smul]
    exact (isUnit_iff_ne_zero.mpr (by positivity)).mul hd
  intro x hx
  let y := M.map (Rat.castHom ℝ) *ᵥ (x - fun j => (a j : ℝ))
  have hy : (A * D).map (Rat.castHom ℝ) *ᵥ y ≤ fun i => ((b - A *ᵥ a) i : ℝ) := by
    unfold y
    rw [Matrix.mulVec_mulVec,← Matrix.map_mul,Matrix.mul_assoc,← Matrix.inv_eq_right_inv hi,
      Matrix.nonsing_inv_mul M hd,Matrix.mul_one,Matrix.mulVec_sub]
    rw [mem_rational_matrix_polyhedron] at hx
    simp only [Pi.le_def,Pi.sub_apply,Rat.cast_sub,Matrix.mulVec,dotProduct,Rat.cast_sum,
      Rat.cast_mul,Matrix.map_apply,Rat.coe_castHom,sub_le_sub_iff_right] at hx ⊢
    exact hx
  have hb := bounded _ _ w hw hu y hy
  have he : (outer M).map (Rat.castHom ℝ) = (n + 1 : ℝ)⁻¹ • M.map (Rat.castHom ℝ) := by
    ext i j
    simp [outer,Matrix.smul_apply,smul_eq_mul]
  rw [mem_E,he,Matrix.smul_mulVec,euclideanNorm_smul,abs_of_pos (by positivity),
    inv_mul_le_iff₀ (by positivity),mul_one]
  exact hb

end FlatnessBits.Moment
