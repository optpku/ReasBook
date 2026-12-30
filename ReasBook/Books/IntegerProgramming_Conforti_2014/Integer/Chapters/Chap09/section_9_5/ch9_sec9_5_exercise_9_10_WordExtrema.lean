/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_5.ch9_sec9_5_exercise_9_10_WordEndpoints
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_5.ch9_sec9_5_exercise_9_10_ProjectionPolynomial

/-! Execute real projection and extraction of the exact rational endpoints.
The same arithmetic bound covers inconsistent systems as well. -/
namespace FlatnessBits.WordExtrema
open ProjectionPolynomial
variable {m n : ℕ}

def read (s : Projection.System (n + 1)) : Option (Option (ℚ × ℚ) × ℕ) := do
  let (z,t) ← WordProjection.first s
  let (answer,u) ← WordEndpoints.run z
  return (answer,t+u)

def subtotal (s : Projection.System (n + 1)) :=
  WordProjection.cost s + WordEndpoints.cost (Projection.first s)

theorem read_spec (s : Projection.System (n + 1)) :
    read s = some (Endpoints.bounds (Projection.first s).A (Projection.first s).b,subtotal s) := by
  simp [read,WordProjection.execution,WordEndpoints.execution,subtotal]

theorem read_bound (s : Projection.System (n + 1)) (x : ℕ)
    (hr : s.m ≤ x + 2) (hk : Projection.Fits s (x + 3)) :
    subtotal s ≤ (poly n).eval x := by
  obtain ⟨w,hw,ht⟩ := ProjectionPolynomial.bound s x (Polynomial.X+2) (Polynomial.X+3)
    (by simpa using hr) (by simpa using hk)
  exact le_trans (Nat.add_le_add_left (WordEndpoints.bound _ w hw) _) ht

variable (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) (d : Fin n → ℤ)

def run := read (WordProjection.graph A b d)
def cost := subtotal (WordProjection.graph A b d)

theorem execution : run A b d = some (Projection.extrema A b d,cost A b d) :=
  read_spec _

theorem bound : cost A b d ≤ (poly n).eval (size A b d) := by
  apply read_bound _ _ _ (Projection.graph_fits A b d)
  have := vector_size_ge b
  simp only [rational_linear_system_encoding_size]
  omega

theorem certified (hc : IsCompact (rational_matrix_polyhedron A b)) :
    ∃ result t, run A b d = some (result,t) ∧
      t ≤ (poly n).eval ((system A b).length + EncodingSize.integerVector d) ∧
      match result with
      | none => rational_matrix_polyhedron A b = ∅
      | some (l,u) =>
        IsLeast (integral_direction_linear_form d '' rational_matrix_polyhedron A b) (l : ℝ) ∧
        IsGreatest (integral_direction_linear_form d '' rational_matrix_polyhedron A b) (u : ℝ) := by
  exact ⟨_,_,execution A b d,(bound A b d).trans
    (evalMono _ (Nat.add_le_add_right (size_bounds A b).1 _)),Projection.extrema_spec A b d hc⟩

end FlatnessBits.WordExtrema
