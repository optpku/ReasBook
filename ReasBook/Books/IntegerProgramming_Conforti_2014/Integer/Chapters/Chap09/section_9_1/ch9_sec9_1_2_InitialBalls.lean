/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_InitialCenter
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_MeanSlack
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_DyadicSize
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_InnerTest

/-! Initial concentric balls for a compact full-dimensional H-polytope.
The exponent is computed from encoded data. These are coarse size bounds
and do not assert the sharper factor required of the final rounding. -/
open scoped Matrix
namespace FlatnessBits.InitialBalls
open FlatnessGeometry InitialCenter VertexMean
open Columns (Shape)
variable {m n : ℕ}

def shape (n : ℕ) (q : ℚ) : Shape n := q • (1 : Shape n)

theorem nonsingular (q : ℚ) (h : q ≠ 0) : IsUnit (shape n q).det := by
  rw [shape,Matrix.det_smul,Matrix.det_one]
  simp [h]

theorem inverse (q : ℚ) (h : q ≠ 0) : (shape n q)⁻¹ = shape n q⁻¹ := by
  apply Matrix.inv_eq_left_inv
  rw [shape,shape,Matrix.smul_mul,Matrix.one_mul,smul_smul,inv_mul_cancel₀ h,one_smul]

theorem row_square (A : Matrix (Fin m) (Fin n) ℚ) (i : Fin m) (q : ℚ) :
    (A * shape n q) i ⬝ᵥ (A * shape n q) i = q^2 * (A i ⬝ᵥ A i) := by
  rw [shape,Matrix.mul_smul,Matrix.mul_one]
  change (q • A i) ⬝ᵥ (q • A i) = _
  rw [smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,sq,mul_assoc]

theorem point_square (x a : Fin n → ℚ) (q : ℚ) :
    (∑ i, ((shape n q *ᵥ (x - a)) i)^2) = q^2 * ∑ i, (x i - a i)^2 := by
  simp only [shape,Matrix.smul_mulVec,Matrix.one_mulVec,Pi.smul_apply,smul_eq_mul,
    Pi.sub_apply,mul_pow,Finset.mul_sum]

variable (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)
def small := shape n ((2 : ℚ)^(2*exponent A b))
def large := shape n (((2 : ℚ)^exponent A b)⁻¹)

theorem quantitative (hi : (interior (rational_matrix_polyhedron A b)).Nonempty)
    (hc : IsCompact (rational_matrix_polyhedron A b)) (i : Fin m) (hz : A i ≠ 0) :
    1 ≤ (2 : ℚ)^exponent A b * (b i - (A *ᵥ center A b) i) := by
  obtain ⟨x,hx,hlt⟩ := VertexList.strict A b hi hc i hz
  have h := DyadicSize.lower _ _ (slack_bound A b x hx i) (sub_pos.mpr hlt)
  rw [exponent,width,pow_add,mul_assoc]
  refine h.trans (mul_le_mul_of_nonneg_left ((MeanSlack.row_bound A b i x hx).trans ?_)
    (by positivity))
  exact mul_le_mul_of_nonneg_right (PeakSize.count A b) (sub_nonneg.mpr (feasible A b hi hc i))

theorem inner (hi : (interior (rational_matrix_polyhedron A b)).Nonempty)
    (hc : IsCompact (rational_matrix_polyhedron A b)) :
    E (small A b) (center A b) ⊆ rational_matrix_polyhedron A b := by
  let q : ℚ := 2^(2*exponent A b)
  have hq : q ≠ 0 := by unfold q; positivity
  have hu : IsUnit (small A b).det := nonsingular q hq
  rw [← InnerTest.check_iff _ _ _ _ hu,InnerTest.check,decide_eq_true_eq,
    Checked.inverse_q _ hu,small,inverse q hq]
  refine ⟨hu.ne_zero,fun i ↦ ?_⟩
  have hs : 0 ≤ (b - A *ᵥ center A b) i := sub_nonneg.mpr (feasible A b hi hc i)
  refine ⟨hs,?_⟩
  rw [row_square]
  by_cases hz : A i = 0
  · rw [hz,zero_dotProduct,mul_zero]
    exact sq_nonneg _
  have hl : ((2 : ℚ)^exponent A b)⁻¹ ≤ (b - A *ᵥ center A b) i := by
    rw [inv_le_iff_one_le_mul₀ (by positivity),mul_comm]
    exact quantitative A b hi hc i hz
  change ((2 : ℚ)^(2*exponent A b))⁻¹ ^ 2 * (A i ⬝ᵥ A i) ≤ _
  rw [two_mul,pow_add,mul_inv,mul_pow,mul_assoc]
  exact (mul_le_of_le_one_right (by positivity)
    (DyadicSize.outer _ _ (row_bound A b i))).trans (pow_le_pow_left₀ (by positivity) hl _)

theorem outer (hc : IsCompact (rational_matrix_polyhedron A b)) :
    rational_matrix_polyhedron A b ⊆ E (large A b) (center A b) := by
  apply OuterGeometry.subset A b _ _ hc
  intro x hx
  obtain ⟨y,hy,rfl⟩ := VertexList.covers A b x hx
  rw [← VertexTest.inside_iff,VertexTest.inside,decide_eq_true_eq,large,point_square]
  rw [inv_pow, inv_mul_le_iff₀ (by positivity), mul_one, ← pow_mul]
  apply (MeanSlack.distance_bound A b y hy _ (PeakSize.coordinates A b)).trans
  apply pow_le_pow_right₀ (by norm_num)
  unfold exponent width base VertexBudget.size
  omega

theorem relation :
    small A b = ((2 : ℚ)^(3*exponent A b)) • large A b := by
  rw [small,large,shape,shape,smul_smul,show 3*exponent A b =
    2*exponent A b + exponent A b by omega,pow_add,mul_assoc,
    mul_inv_cancel₀ (by positivity),mul_one]

end FlatnessBits.InitialBalls
