/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_FractionRows
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_FractionCost

/-! The membership tests used when certifying the outer inclusion.
All scalar arithmetic in the linear inequalities and in the squared norm
uses the word evaluator. Costs cover its machine calls only. -/
open scoped Matrix
namespace FlatnessBits.WordMembership
open FractionExpr FractionRows FractionEval FractionCost VertexTest
variable {m n : ℕ}

def rows (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) (x : Fin n → ℚ) :=
  (List.finRange m).map (slack A b x)

variable (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) (x : Fin n → ℚ)

def poly := FractionCost.run (rows A b x)
def polySteps := ((rows A b x).map steps).sum

theorem poly_spec : poly A b x = some (feasible A b x, polySteps A b x) := by
  rw [poly, FractionCost.execution, polySteps]
  congr 2
  apply Bool.eq_iff_iff.mpr
  simp [rows,List.all_eq_true,slack_val,feasible,sub_nonneg]

def size := rational_linear_system_encoding_size A b + EncodingSize.rationalVector x

theorem poly_bound : polySteps A b x ≤ size A b x * limit (9 * size A b x + 8) := by
  have hm := vector_size_ge b
  have hn := vector_size_ge x
  have hl : (rows A b x).length = m := by simp [rows]
  have h : ∀ e ∈ rows A b x, weight e ≤ 9 * size A b x + 8 := by
    intro e he
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp he
    apply (slack_weight A b x i).trans
    unfold size
    omega
  apply (sum_bound _ _ h).trans
  rw [hl]
  apply Nat.mul_le_mul_right
  unfold size rational_linear_system_encoding_size
  omega

theorem poly_correct :
    (∃ t, poly A b x = some (true, t) ∧
      t ≤ size A b x * limit (9 * size A b x + 8)) ↔
      realVec x ∈ rational_matrix_polyhedron A b := by
  rw [poly_spec, ← feasible_iff]
  simp [poly_bound]

variable (C : Matrix (Fin n) (Fin n) ℚ) (a : Fin n → ℚ)

def ellipsoid := test (ball C a x)
def ellipsoidSteps := steps (ball C a x)

theorem ellipsoid_spec : ellipsoid x C a = some (inside C a x, ellipsoidSteps x C a) := by
  rw [ellipsoid,test_spec,ellipsoidSteps]
  congr 2
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq,ball_iff]

def ballLimit (s : ℕ) := limit (11 + 2*s + s*(12 + 26*s))

theorem ellipsoid_bound : ellipsoidSteps x C a ≤ ballLimit (size C a x) := by
  have hn := vector_size_ge a
  apply (bound _).trans
  apply FractionCost.mono
  rw [ball_weight]
  unfold size rational_linear_system_encoding_size
  have hs : n ≤ rational_matrix_encoding_size C + EncodingSize.rationalVector a +
      EncodingSize.rationalVector x := by omega
  exact Nat.add_le_add (by omega) (Nat.mul_le_mul hs (by omega))

theorem ellipsoid_correct :
    (∃ t, ellipsoid x C a = some (true, t) ∧ t ≤ ballLimit (size C a x)) ↔
      realVec x ∈ FlatnessGeometry.E C a := by
  rw [ellipsoid_spec, ← inside_iff]
  simp [ellipsoid_bound]

end FlatnessBits.WordMembership
