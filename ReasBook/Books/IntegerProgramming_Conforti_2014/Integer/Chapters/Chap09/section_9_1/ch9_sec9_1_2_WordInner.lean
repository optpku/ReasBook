/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_WordMembership
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_InnerTest

/-! Evaluate all inner-ellipsoid row tests by binary rational arithmetic.
The inverse is an intermediate of the existing inclusion check. Its
construction and the determinant test are outside the instruction sum. -/
open scoped Matrix
namespace FlatnessBits.WordInner
open FractionRows FractionExpr FractionEval FractionCost FlatnessGeometry
open Columns (Shape)
variable {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)
  (D : Shape n) (a : Fin n → ℚ)

def gap (i : Fin m) :=
  Expr.sub (square (slack A b a i))
    (total (fun j : Fin n ↦ square (dot (A i) (fun k ↦ D k j))))

def rows := (List.finRange m).flatMap fun i ↦ [slack A b a i, gap A b D a i]

theorem gap_val (i : Fin m) :
    val (gap A b D a i) = ((b - A *ᵥ a) i)^2 - ((A * D) i ⬝ᵥ (A * D) i) := by
  simp only [gap,val,square_val,slack_val,total_val,dot_val,Matrix.mul_apply,dotProduct,sq]

theorem rows_spec :
    (rows A b D a).all (fun e ↦ decide (0 ≤ val e)) = true ↔
      ∀ i, 0 ≤ (b - A *ᵥ a) i ∧ (A * D) i ⬝ᵥ (A * D) i ≤ (b - A *ᵥ a) i ^ 2 := by
  simp [rows,List.all_eq_true,gap_val,slack_val,sub_nonneg]

def size := n + rational_linear_system_encoding_size A b +
    rational_matrix_encoding_size D + EncodingSize.rationalVector a

def width (s : ℕ) := 2*(9*s+8) + 10 + s*(2*(9*s+8)+4)

theorem col_size (j : Fin n) :
    EncodingSize.rationalVector (fun k ↦ D k j) ≤ rational_matrix_encoding_size D := by
  unfold rational_matrix_encoding_size EncodingSize.rationalVector
  exact Finset.sum_le_sum fun i _ ↦ Finset.single_le_sum
    (f := fun k ↦ EncodingSize.rational (D i k)) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)

theorem gap_weight (i : Fin m) : weight (gap A b D a i) ≤ width (size A b D a) := by
  let s := size A b D a
  have hn : n ≤ s := by unfold s size; omega
  have hsl : weight (slack A b a i) ≤ 9*s + 8 := by
    apply (slack_weight _ _ _ _).trans
    unfold s size
    omega
  have ha : EncodingSize.rationalVector (A i) ≤ rational_matrix_encoding_size A :=
    Finset.single_le_sum (f := fun j ↦ EncodingSize.rationalVector (A j))
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
  let f (j : Fin n) := square (dot (A i) (fun k ↦ D k j))
  have hf (j : Fin n) : weight (f j) + 2 ≤ 2*(9*s+8)+4 := by
    have hd := col_size D j
    simp only [f,square,weight,dot_weight]
    unfold s size rational_linear_system_encoding_size
    omega
  have hb : (∑ j, (weight (f j) + 2)) ≤ s*(2*(9*s+8)+4) := by
    have h := Finset.sum_le_sum (s := Finset.univ) (fun j _ ↦ hf j)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,smul_eq_mul] at h
    exact h.trans (Nat.mul_le_mul_right _ hn)
  change weight (.sub (square (slack A b a i)) (total f)) ≤ width s
  rw [weight,square,weight,total_weight,width]
  omega

theorem row_bound (e : Expr) (h : e ∈ rows A b D a) : weight e ≤ width (size A b D a) := by
  obtain ⟨i,_,he⟩ := List.mem_flatMap.mp h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl|rfl
  · apply (slack_weight _ _ _ _).trans
    unfold width size
    omega
  · exact gap_weight A b D a i

def subtotal := ((rows A b D a).map steps).sum

theorem subtotal_bound :
    subtotal A b D a ≤ m * 2 * limit (width (size A b D a)) := by
  have h : (rows A b D a).length = m * 2 := by simp [rows,List.length_flatMap]
  rw [← h]
  exact sum_bound _ _ (row_bound A b D a)

variable (C : Shape n)

def test := FractionCost.run (rows A b (Checked.shapeInverse (innerMatrix C)) a)

theorem test_spec (hc : IsUnit C.det) :
    test A b a C = some (InnerTest.check A b (innerMatrix C) a,
      subtotal A b (Checked.shapeInverse (innerMatrix C)) a) := by
  rw [test, FractionCost.execution, subtotal]
  congr 2
  apply Bool.eq_iff_iff.mpr
  rw [rows_spec, InnerTest.check]
  simp [isUnit_iff_ne_zero.mp (innerMatrix_nonsingular hc)]

end FlatnessBits.WordInner
