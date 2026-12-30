/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_DetExpr
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_CramerIdentity

/-! Clear the common determinant in the vertex membership tests.
Multiplying the inequalities by its square works for either sign.
All arithmetic in these expressions is evaluated on words. -/
open scoped Matrix
namespace FlatnessBits.DetRows
open FractionExpr FractionRows
open Columns (Shape)
variable {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)
  (C : Shape n) (a : Fin n → ℚ) (r : Fin n → Fin m)

def denom := DetExpr.expr (A.submatrix r id)

def coord (j : Fin n) := DetExpr.expr ((A.submatrix r id).updateCol j (b ∘ r))

def residual (i : Fin m) :=
  Expr.mul (.sub (.mul (.lit (b i)) (denom A r))
    (total (fun j ↦ .mul (.lit (A i j)) (coord A b r j)))) (denom A r)

def rows := (List.finRange m).map (residual A b r)

def shiftedRow (i : Fin n) :=
  total (fun j ↦ .mul (.lit (C i j)) (.sub (coord A b r j)
    (.mul (.lit (a j)) (denom A r))))

def gap := Expr.sub (square (denom A r)) (total (fun i ↦ square (shiftedRow A b C a r i)))

theorem denom_val : val (denom A r) = (A.submatrix r id).det := DetExpr.expr_val _

theorem coord_val (h : IsUnit (A.submatrix r id).det) (j : Fin n) :
    val (coord A b r j) = VertexTest.candidate A b r j * (A.submatrix r id).det :=
  (DetExpr.expr_val _).trans (CramerIdentity.entry _ _ _ h).symm

theorem residual_val (h : IsUnit (A.submatrix r id).det) (i : Fin m) :
    val (residual A b r i) =
      (b i - (A *ᵥ VertexTest.candidate A b r) i) * (A.submatrix r id).det ^ 2 := by
  simp only [residual,val,denom_val,total_val,coord_val A b r h,Matrix.mulVec,
    dotProduct,← mul_assoc,← Finset.sum_mul]
  ring

theorem rows_spec (h : IsUnit (A.submatrix r id).det) :
    (rows A b r).all (fun e ↦ decide (0 ≤ val e)) = true ↔
      VertexTest.feasible A b (VertexTest.candidate A b r) = true := by
  have hd := sq_pos_of_ne_zero (isUnit_iff_ne_zero.mp h)
  simp [rows,List.all_eq_true,residual_val A b r h,
    mul_nonneg_iff_of_pos_right hd,VertexTest.feasible,sub_nonneg]

theorem shifted_val (h : IsUnit (A.submatrix r id).det) (i : Fin n) :
    val (shiftedRow A b C a r i) =
      (C *ᵥ (VertexTest.candidate A b r - a)) i * (A.submatrix r id).det := by
  simp only [shiftedRow,total_val,val,coord_val A b r h,denom_val,Matrix.mulVec,
    dotProduct,Pi.sub_apply,Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

theorem gap_val (h : IsUnit (A.submatrix r id).det) :
    val (gap A b C a r) =
      (1 - ∑ i, ((C *ᵥ (VertexTest.candidate A b r - a)) i)^2) *
        (A.submatrix r id).det ^ 2 := by
  simp only [gap,val,square_val,denom_val,total_val,shifted_val A b C a r h,
    mul_pow,← Finset.sum_mul,sub_mul,one_mul]

theorem gap_spec (h : IsUnit (A.submatrix r id).det) :
    0 ≤ val (gap A b C a r) ↔
      VertexTest.inside C a (VertexTest.candidate A b r) = true := by
  rw [gap_val A b C a r h, mul_nonneg_iff_of_pos_right
    (sq_pos_of_ne_zero (isUnit_iff_ne_zero.mp h)), sub_nonneg,
    VertexTest.inside,decide_eq_true_eq]

end FlatnessBits.DetRows
