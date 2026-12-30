/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_remark_9_9.Checked

/-! Executable rational intersections of ordered tuples of active rows. -/
open scoped Matrix
open FlatnessGeometry FlatnessSupport
namespace FlatnessBits.VertexTest
open Columns
variable {n m : ℕ}

def tuples (m : ℕ) : (n : ℕ) → List (Fin n → Fin m)
  | 0 => [Fin.elim0]
  | n+1 => (List.finRange m ×ˢ tuples m n).map fun z ↦ Fin.cons z.1 z.2

theorem tuples_length (m n : ℕ) : (tuples m n).length = m ^ n := by
  induction n <;> simp [tuples, List.length_product, *, pow_succ']

theorem tuples_mem (r : Fin n → Fin m) : r ∈ tuples m n := by
  induction n with
  | zero => exact List.mem_singleton.mpr (Subsingleton.elim _ _)
  | succ n ih =>
    rw [tuples]
    refine List.mem_map.mpr ⟨(r 0, Fin.tail r), List.mem_product.mpr
      ⟨List.mem_finRange _, ih _⟩, ?_⟩
    funext i
    cases i using Fin.cases <;> simp [Fin.tail]

variable (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)

def candidate (r : Fin n → Fin m) : Fin n → ℚ :=
  Checked.shapeInverse (A.submatrix r id) *ᵥ (b ∘ r)

def realVec (y : Fin n → ℚ) : Fin n → ℝ := fun i ↦ (y i : ℝ)

theorem recover (r : Fin n → Fin m) {x : Fin n → ℝ}
    (hu : IsUnit (A.submatrix r id).det)
    (hx : (A.submatrix r id).map (Rat.castHom ℝ) *ᵥ x = fun i ↦ (b (r i) : ℝ)) :
    realVec (candidate A b r) = x := by
  let D := A.submatrix r id
  have hi : IsUnit (D.map (Rat.castHom ℝ)).det := by
    rw [show (D.map (Rat.castHom ℝ)).det = (Rat.castHom ℝ) D.det from
      ((Rat.castHom ℝ).map_det D).symm]
    exact hu.map _
  have hy : A.submatrix r id *ᵥ candidate A b r = b ∘ r := by
    rw [candidate, Checked.inverse_q _ hu, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ hu, Matrix.one_mulVec]
  change D.map (Rat.castHom ℝ) *ᵥ x = _ at hx
  apply Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det _).mpr hi)
  rw [hx]
  funext i
  have h := congrArg (fun t : ℚ ↦ (t : ℝ)) (congrFun hy i)
  simpa only [D, realVec, Matrix.mulVec, dotProduct, Matrix.map_apply, Rat.coe_castHom,
    Rat.cast_sum, Rat.cast_mul, Function.comp_apply] using h

def feasible (y : Fin n → ℚ) : Bool := decide (∀ i, (A *ᵥ y) i ≤ b i)

theorem feasible_iff (y : Fin n → ℚ) :
    feasible A b y = true ↔ realVec y ∈ rational_matrix_polyhedron A b := by
  rw [feasible, decide_eq_true_eq, mem_rational_matrix_polyhedron]
  simp only [Pi.le_def, realVec, Matrix.mulVec, dotProduct, Matrix.map_apply, Rat.coe_castHom,
    ← Rat.cast_mul, ← Rat.cast_sum, Rat.cast_le]

variable (C : Shape n) (a : Fin n → ℚ)

def inside (y : Fin n → ℚ) : Bool := decide ((∑ i, ((C *ᵥ (y - a)) i)^2) ≤ 1)

theorem inside_iff (y : Fin n → ℚ) :
    inside C a y = true ↔ realVec y ∈ E C a := by
  rw [inside, decide_eq_true_eq, mem_E, euclideanNorm, EuclideanSpace.norm_eq, Real.sqrt_le_one]
  simp only [Real.norm_eq_abs, sq_abs, realVec, Matrix.mulVec, dotProduct,
    Pi.sub_apply, Matrix.map_apply, Rat.coe_castHom]
  norm_cast

def testRow (r : Fin n → Fin m) : Bool :=
  if (A.submatrix r id).det = 0 then true else
    let y := candidate A b r
    if feasible A b y then inside C a y else true

def check : Bool := (tuples m n).all (testRow A b C a)

theorem check_iff_rows : check A b C a = true ↔ ∀ r, IsUnit (A.submatrix r id).det →
    realVec (candidate A b r) ∈ rational_matrix_polyhedron A b →
    realVec (candidate A b r) ∈ E C a := by
  rw [check, List.all_eq_true]
  apply forall_congr'
  intro r
  by_cases h : (A.submatrix r id).det = 0
  · simp [testRow, h, tuples_mem]
  by_cases hf : feasible A b (candidate A b r) = true <;>
    simp [testRow, h, hf, tuples_mem, isUnit_iff_ne_zero, ← feasible_iff, ← inside_iff]

end FlatnessBits.VertexTest
