/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_5.ch9_sec9_5_exercise_9_10_Graph
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_5.ch9_sec9_5_exercise_9_10_Endpoints
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_5.ch9_sec9_5_exercise_9_10_Projection
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_5.ch9_sec9_5_exercise_9_10_Recursive

/-! Exact rational extrema for integer branching on compact systems.
This construction eliminates variables over the reals. With a fixed number
of variables the number of rows is bounded by a polynomial in the input row
count. This is not a bound on the bit cost of the complete algorithm. -/

namespace FlatnessBits.Projection

variable {m n : ℕ}
variable (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) (d : Fin n → ℤ)

def project : System 1 := first (n := n) ⟨m + 2, Graph.mat A d, Graph.rhs b⟩

theorem project_spec :
    values (project A b d) = integral_direction_linear_form d '' rational_matrix_polyhedron A b := by
  rw [project,first_values]
  exact Graph.image A b d

theorem project_size : (project A b d).m ≤ rowBound n (m + 2) :=
  first_size _ (Nat.le_refl _)

def extrema : Option (ℚ × ℚ) :=
  let s := project A b d
  Endpoints.bounds s.A s.b

theorem extrema_spec (hc : IsCompact (rational_matrix_polyhedron A b)) :
    match extrema A b d with
    | none => rational_matrix_polyhedron A b = ∅
    | some (l,u) =>
      IsLeast (integral_direction_linear_form d '' rational_matrix_polyhedron A b) (l : ℝ) ∧
      IsGreatest (integral_direction_linear_form d '' rational_matrix_polyhedron A b) (u : ℝ) := by
  let s := project A b d
  have hv : values s = _ := project_spec A b d
  have hi : IsCompact (values s) := hv.symm ▸ Graph.compact_image A b d hc
  have hs := Endpoints.bounds_spec s.A s.b (Endpoints.compact_of_image s.set hi)
  change (match Endpoints.bounds s.A s.b with
    | none => s.set = ∅
    | some (l,u) => IsLeast (values s) (l : ℝ) ∧ IsGreatest (values s) (u : ℝ)) at hs
  change (match Endpoints.bounds s.A s.b with
    | none => rational_matrix_polyhedron A b = ∅
    | some (l,u) =>
      IsLeast (integral_direction_linear_form d '' rational_matrix_polyhedron A b) (l : ℝ) ∧
      IsGreatest (integral_direction_linear_form d '' rational_matrix_polyhedron A b) (u : ℝ))
  cases h : Endpoints.bounds s.A s.b with
  | none =>
    rw [h] at hs
    have he : values s = ∅ := by unfold values; rw [show s.set = ∅ from hs, Set.image_empty]
    rw [hv] at he
    exact Set.image_eq_empty.mp he
  | some p =>
    rw [h] at hs
    rw [← hv]
    exact hs

theorem encloses (hc : IsCompact (rational_matrix_polyhedron A b)) {l u : ℚ}
    (h : extrema A b d = some (l,u)) :
    Levels.Encloses (rational_matrix_polyhedron A b) d l u := by
  have hs := extrema_spec A b d hc
  rw [h] at hs
  intro x hx
  exact ⟨hs.1.2 (Set.mem_image_of_mem _ hx), hs.2.2 (Set.mem_image_of_mem _ hx)⟩

theorem branch_count (hc : IsCompact (rational_matrix_polyhedron A b))
    (c : FlatDirectionCertificate (rational_matrix_polyhedron A b)) {l u : ℚ}
    (h : extrema A b c.1 = some (l,u)) :
    ((Levels.levels l u).length : ℝ) ≤ flat_direction_bound n + 1 := by
  have hs := extrema_spec A b c.1 hc
  rw [h] at hs
  exact Levels.flat_count c hs.1.csInf_eq.symm hs.2.csSup_eq.symm

end FlatnessBits.Projection
