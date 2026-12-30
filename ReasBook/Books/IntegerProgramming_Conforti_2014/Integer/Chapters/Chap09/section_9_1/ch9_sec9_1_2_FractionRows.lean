/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_FractionExpr
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_VertexTest

/-! Exact expressions for polyhedron membership and the outer ellipsoid.
Lengths count all repeated literals, including the two copies in each square. -/
open scoped Matrix
namespace FlatnessBits.FractionRows
open FractionExpr EncodingSize
variable {m n : ℕ}

def total (f : Fin n → Expr) : Expr := (List.ofFn f).foldr Expr.add (.lit 0)

theorem total_val (f : Fin n → Expr) : val (total f) = ∑ i, val (f i) := by
  induction n with
  | zero => simp [total,val]
  | succ n ih =>
    rw [total, List.ofFn_succ, List.foldr_cons, val, Fin.sum_univ_succ]
    exact congrArg (val (f 0) + ·) (ih _)

theorem total_weight (f : Fin n → Expr) :
    weight (total f) = 4 + ∑ i, (weight (f i) + 2) := by
  induction n with
  | zero =>
    have h : weight (.lit 0) = 4 := by decide
    simp [total,h]
  | succ n ih =>
    rw [total,List.ofFn_succ,List.foldr_cons,weight,Fin.sum_univ_succ]
    have h := ih (fun i ↦ f i.succ)
    unfold total at h
    rw [h]
    omega

def dot (u v : Fin n → ℚ) := total (fun j ↦ .mul (.lit (u j)) (.lit (v j)))

theorem dot_val (u v : Fin n → ℚ) : val (dot u v) = u ⬝ᵥ v := by
  simp [dot,total_val,val,dotProduct]

theorem dot_weight (u v : Fin n → ℚ) :
    weight (dot u v) = 4 + rationalVector u + rationalVector v + 8*n := by
  simp only [dot,total_weight,weight,rationalVector,Finset.sum_add_distrib,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]
  ring

def slack (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) (x : Fin n → ℚ) (i : Fin m) :=
  Expr.sub (.lit (b i)) (dot (A i) x)

theorem slack_val (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) (x : Fin n → ℚ) (i : Fin m) :
    val (slack A b x i) = (b - A *ᵥ x) i := by
  simp [slack,val,dot_val,Matrix.mulVec]

theorem slack_weight (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) (x : Fin n → ℚ)
    (i : Fin m) :
    weight (slack A b x i) ≤ rational_linear_system_encoding_size A b +
      rationalVector x + 8*n + 8 := by
  have ha : rationalVector (A i) ≤ rational_matrix_encoding_size A :=
    Finset.single_le_sum (f := fun j ↦ rationalVector (A j)) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
  have hb : EncodingSize.rational (b i) ≤ rationalVector b :=
    Finset.single_le_sum (f := fun j ↦ EncodingSize.rational (b j)) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
  rw [slack,weight,weight,dot_weight,rational_linear_system_encoding_size]
  omega

def square (e : Expr) := Expr.mul e e

theorem square_val (e : Expr) : val (square e) = val e ^ 2 := by
  rw [square,val,sq]

def shifted (u a x : Fin n → ℚ) :=
  total (fun j ↦ .mul (.lit (u j)) (.sub (.lit (x j)) (.lit (a j))))

theorem shifted_val (u a x : Fin n → ℚ) : val (shifted u a x) = u ⬝ᵥ (x-a) := by
  simp [shifted,total_val,val,dotProduct]

theorem shifted_weight (u a x : Fin n → ℚ) :
    weight (shifted u a x) =
      4 + rationalVector u + rationalVector a + rationalVector x + 12*n := by
  simp only [shifted,total_weight,weight,rationalVector,Finset.sum_add_distrib,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]
  ring

def ball (C : Matrix (Fin n) (Fin n) ℚ) (a x : Fin n → ℚ) :=
  Expr.sub (.lit 1) (total (fun i ↦ square (shifted (C i) a x)))

theorem ball_iff (C : Matrix (Fin n) (Fin n) ℚ) (a x : Fin n → ℚ) :
    0 ≤ val (ball C a x) ↔ VertexTest.inside C a x = true := by
  simp only [ball,val,total_val,square_val,shifted_val,sub_nonneg,VertexTest.inside,
    decide_eq_true_eq,Matrix.mulVec]

theorem ball_weight (C : Matrix (Fin n) (Fin n) ℚ) (a x : Fin n → ℚ) :
    weight (ball C a x) = 11 + 2*rational_matrix_encoding_size C +
      n*(12 + 2*rationalVector a + 2*rationalVector x + 24*n) := by
  have h : weight (.lit 1) = 5 := by decide
  rw [ball,weight,h,total_weight]
  simp only [square,weight,shifted_weight,rational_matrix_encoding_size,
    Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]
  ring

end FlatnessBits.FractionRows
