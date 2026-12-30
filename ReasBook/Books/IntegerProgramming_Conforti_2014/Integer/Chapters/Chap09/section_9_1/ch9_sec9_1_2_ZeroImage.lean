/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_5.ch9_sec9_5_exercise_9_10_Extrema

/-! The zero functional has a finite image even on unbounded polyhedra.
Only the projected set needs compactness for endpoint extraction. -/
namespace FlatnessBits.ZeroImage
open Projection

variable {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)

theorem zero_cases :
    (extrema A b 0 = none ∧ rational_matrix_polyhedron A b = ∅) ∨
    (extrema A b 0 = some (0,0) ∧ (rational_matrix_polyhedron A b).Nonempty) := by
  let s := project A b 0
  have hv : values s = _ := project_spec A b 0
  have hz : values s ⊆ ({0} : Set ℝ) := by
    rw [hv]
    rintro _ ⟨x,_,rfl⟩
    simp [integral_direction_linear_form, dotProduct]
  have hc := (Set.finite_singleton (0 : ℝ)).subset hz
  have hs := Endpoints.bounds_spec s.A s.b (Endpoints.compact_of_image s.set hc.isCompact)
  change (match Endpoints.bounds s.A s.b with
    | none => s.set = ∅
    | some (l,u) => IsLeast (values s) (l : ℝ) ∧ IsGreatest (values s) (u : ℝ)) at hs
  unfold extrema
  cases h : Endpoints.bounds s.A s.b with
  | none =>
    rw [h] at hs
    have he : values s = ∅ := by unfold values; rw [show s.set = ∅ from hs, Set.image_empty]
    rw [hv] at he
    exact Or.inl ⟨rfl,Set.image_eq_empty.mp he⟩
  | some lu =>
    obtain ⟨l,u⟩ := lu
    rw [h] at hs
    have hl : (l : ℝ) = 0 := hz hs.1.1
    have hu : (u : ℝ) = 0 := hz hs.2.1
    have hne : (values s).Nonempty := ⟨_,hs.1.1⟩
    rw [hv] at hne
    rw [show l = 0 by exact_mod_cast hl,show u = 0 by exact_mod_cast hu]
    exact Or.inr ⟨rfl,Set.image_nonempty.mp hne⟩

theorem zero_none :
    Projection.extrema A b 0 = none ↔ rational_matrix_polyhedron A b = ∅ := by
  rcases zero_cases A b with ⟨h,e⟩ | ⟨h,e⟩
  · exact iff_of_true h e
  · exact iff_of_false (h ▸ by simp) e.ne_empty

theorem zero_pair :
    Projection.extrema A b 0 = some (0,0) ↔ (rational_matrix_polyhedron A b).Nonempty := by
  rcases zero_cases A b with ⟨h,e⟩ | ⟨h,e⟩
  · exact iff_of_false (h ▸ by simp) (fun a ↦ a.ne_empty e)
  · exact iff_of_true h e

end FlatnessBits.ZeroImage
