/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_PrecisionTotal

/-! Separation of a row norm constraint in the direct affine parametrization.
The tangent inequality is written without division or square roots. -/
namespace FlatnessBits.BallCut
open FlatnessSupport Columns
open scoped Matrix
variable {m n : ℕ}

def pivot (s : ℚ) : ℚ := if s ≤ 0 then 1 else s

theorem positive (s : ℚ) : 0 < pivot s := by
  unfold pivot
  split <;> linarith

theorem outside (q s : ℚ) (hq : 0 ≤ q) (h : ¬ (0 ≤ s ∧ q ≤ s ^ 2)) :
    (q + pivot s ^ 2) * s < 2 * pivot s * q := by
  unfold pivot
  split
  next hs =>
    rcases lt_or_eq_of_le hs with hneg | rfl
    · exact lt_of_lt_of_le (mul_neg_of_pos_of_neg (by positivity) hneg) (by positivity)
    · norm_num at h ⊢
      linarith
  next hs =>
    have hp : 0 < s := lt_of_not_ge hs
    have he : s ^ 2 < q := lt_of_not_ge (fun e => h ⟨hp.le,e⟩)
    linarith only [mul_lt_mul_of_pos_right he hp]

theorem support (u v : Fin n → ℝ) (r t : ℝ) (hr : 0 ≤ r)
    (hv : euclideanNorm v ≤ t) :
    2 * r * (u ⬝ᵥ v) ≤ (u ⬝ᵥ u + r ^ 2) * t := by
  have h := (le_abs_self _).trans (abs_dotProduct_le_euclideanNorm_mul u v)
  have ht := (euclideanNorm_nonneg v).trans hv
  have hu := euclideanNorm_nonneg u
  rw [dotProduct_self_eq_euclideanNorm_sq]
  calc
    _ ≤ 2 * r * (euclideanNorm u * t) :=
      mul_le_mul_of_nonneg_left (h.trans (mul_le_mul_of_nonneg_left hv hu)) (by positivity)
    _ = (2 * r * euclideanNorm u) * t := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (euclideanNorm u - r)]) ht

variable (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)
  (D : Shape n) (a : Fin n → ℚ)

theorem feasible_iff (X : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    directAffineEuclideanBall X x ⊆ rational_matrix_polyhedron A b ↔
      let R := A.map (Rat.castHom ℝ)
      ∀ i, euclideanNorm ((R * X) i) ≤ (b i : ℝ) - (R *ᵥ x) i := by
  let R := A.map (Rat.castHom ℝ)
  let s := (fun i => (b i : ℝ)) - R *ᵥ x
  have e (y : Fin n → ℝ) :
      x + X *ᵥ y ∈ rational_matrix_polyhedron A b ↔ (R * X) *ᵥ y ≤ s := by
    rw [mem_rational_matrix_polyhedron,Matrix.mulVec_add,Matrix.mulVec_mulVec]
    unfold s R
    rw [le_sub_iff_add_le,add_comm]
  constructor
  · intro h
    exact Moment.row_norm (R * X) s (fun y hy => (e y).mp (h ⟨y,hy,rfl⟩))
  · rintro h _ ⟨y,hy,rfl⟩
    apply (e y).mpr
    intro i
    exact (le_abs_self _).trans ((abs_dotProduct_le_euclideanNorm_mul ((R * X) i) y).trans
      ((mul_le_of_le_one_right (euclideanNorm_nonneg _) hy).trans (h i)))

theorem safe_iff : (∀ i, AxisInner.safe A b D a i) ↔
    directAffineEuclideanBall (D.map (Rat.castHom ℝ)) (fun i => (a i : ℝ)) ⊆
      rational_matrix_polyhedron A b := by
  rw [feasible_iff]
  apply forall_congr'
  intro i
  let v := ((A * D).map (Rat.castHom ℝ)) i
  let t := ((b - A *ᵥ a) i : ℝ)
  have e : (0 ≤ t ∧ v ⬝ᵥ v ≤ t ^ 2) ↔ euclideanNorm v ≤ t := by
    rw [dotProduct_self_eq_euclideanNorm_sq]
    have hv := euclideanNorm_nonneg v
    exact ⟨fun h => (sq_le_sq₀ hv h.1).mp h.2,fun h =>
      ⟨hv.trans h,(sq_le_sq₀ hv (hv.trans h)).mpr h⟩⟩
  apply Iff.trans _ (e.trans _)
  · have ev : v ⬝ᵥ v = (((A * D) i ⬝ᵥ (A * D) i : ℚ) : ℝ) := by
      simp only [v,dotProduct,Matrix.map_apply,Rat.coe_castHom,Rat.cast_sum,Rat.cast_mul]
    rw [ev]
    unfold t AxisInner.safe
    rw [← Rat.cast_pow]
    exact and_congr Rat.cast_nonneg.symm Rat.cast_le.symm
  · simp [v,t,Matrix.map_mul,Matrix.mulVec,dotProduct]

end FlatnessBits.BallCut
