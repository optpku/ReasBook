/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_LayerWirePlan

namespace FlatnessBits.LayerWireLine
open Binary BranchSearch Polynomial
open DescentControl (Eligible)
open ProjectionPolynomial (size)
variable {m n : ℕ}

open FixedProjection (direction)
open LayerWireRoute

def decideLine := route LayerWireTask.decideLine [false]

theorem decision : ∃ p : Polynomial ℕ, ∀ {m : ℕ}
    (A : Matrix (Fin m) (Fin 1) ℚ) (b : Fin m → ℚ),
    IsCompact (rational_matrix_polyhedron A b) →
    interior (rational_matrix_polyhedron A b) = ∅ →
    ∃ ok t, decideLine (system A b) = some ([ok],t) ∧
      (ok = true ↔ contains_integral_point (rational_matrix_polyhedron A b)) ∧
      t ≤ p.eval (rational_linear_system_encoding_size A b) := by
  obtain ⟨q,hq⟩ := LayerWireTask.decision
  obtain ⟨p,hp⟩ := LayerWireLimit.certified 0 LayerWireTask.decideLine [false] q
  refine ⟨p,?_⟩
  intro m A b hc hi
  let P := fun y : Bits => ∃ ok : Bool, y = [ok] ∧
    (ok = true ↔ contains_integral_point (rational_matrix_polyhedron A b))
  have hz : rational_matrix_polyhedron A b = ∅ → P [false] := by
    intro e
    exact ⟨false,rfl,by rw [contains_integral_point_iff]; simp [e]⟩
  have hf : ∀ i, scan A b = some i → ∃ y v,
      LayerWireTask.decideLine (DirectionBits.input A b (direction A i)) = some (y,v) ∧
      P y ∧ v ≤ q.eval (size A b (direction A i)) := by
    intro i h
    obtain ⟨ok,t,ht,ho,bt⟩ := hq A b hc (direction A i) (.inl ⟨i,h,rfl⟩)
    exact ⟨_,t,ht,⟨ok,rfl,ho⟩,bt⟩
  obtain ⟨_,t,ht,⟨ok,rfl,ho⟩,bt⟩ := hp A b P hc hi hz hf
  exact ⟨ok,t,ht,ho,bt⟩

end FlatnessBits.LayerWireLine
