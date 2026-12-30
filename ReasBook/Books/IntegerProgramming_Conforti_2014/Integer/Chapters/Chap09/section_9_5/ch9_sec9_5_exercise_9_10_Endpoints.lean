/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_Interval

/-! Extract exact extrema of a compact one-dimensional rational system,
with an explicit empty result for inconsistent constraints. -/

namespace FlatnessBits.Endpoints

/-- A one-coordinate vector is recovered continuously from that coordinate. -/
theorem compact_of_image (P : Set (Fin 1 → ℝ)) (hc : IsCompact ((fun x ↦ x 0) '' P)) :
    IsCompact P := by
  let f : ℝ → Fin 1 → ℝ := fun t _ ↦ t
  have he : (fun x : Fin 1 → ℝ ↦ f (x 0)) = id := by
    funext x i
    fin_cases i
    rfl
  have h := hc.image (show Continuous f by unfold f; fun_prop)
  rwa [Set.image_image, he, Set.image_id] at h

variable {m : ℕ} (A : Matrix (Fin m) (Fin 1) ℚ) (b : Fin m → ℚ)

/-- A consistency check at the proposed lower endpoint detects contradictory
zero rows as well as lower bounds exceeding the upper bound. -/
def bounds : Option (ℚ × ℚ) :=
  let l := Interval.lo A b
  if ∀ i, l * A i 0 ≤ b i then some (l, Interval.hi A b) else none

private theorem at_lower :
    (∀ i, Interval.lo A b * A i 0 ≤ b i) ↔
      (fun _ : Fin 1 ↦ (Interval.lo A b : ℝ)) ∈ rational_matrix_polyhedron A b := by
  rw [Interval.rows]
  exact_mod_cast Iff.rfl

theorem lower_test (hc : IsCompact (rational_matrix_polyhedron A b)) :
    (∀ i, Interval.lo A b * A i 0 ≤ b i) ↔
      (rational_matrix_polyhedron A b).Nonempty := by
  rw [at_lower]
  constructor
  · exact fun h ↦ ⟨_,h⟩
  · rintro ⟨x,hx⟩
    have he := Interval.endpoints A b ⟨x,hx⟩ hc
    have h := (he x).mp hx
    exact (he _).mpr ⟨le_rfl, h.1.trans h.2⟩

theorem bounds_spec (hc : IsCompact (rational_matrix_polyhedron A b)) :
    match bounds A b with
    | none => rational_matrix_polyhedron A b = ∅
    | some (l,u) =>
      IsLeast ((fun x : Fin 1 → ℝ ↦ x 0) '' rational_matrix_polyhedron A b) (l : ℝ) ∧
      IsGreatest ((fun x : Fin 1 → ℝ ↦ x 0) '' rational_matrix_polyhedron A b) (u : ℝ) := by
  unfold bounds
  dsimp only
  by_cases h : ∀ i, Interval.lo A b * A i 0 ≤ b i
  · rw [if_pos h]
    have hne := (lower_test A b hc).mp h
    have he := Interval.endpoints A b hne hc
    have hl := (at_lower A b).mp h
    have hu := (he (fun _ ↦ (Interval.hi A b : ℝ))).mpr ⟨((he _).mp hl).2,le_rfl⟩
    refine ⟨⟨⟨_,hl,rfl⟩,?_⟩,⟨⟨_,hu,rfl⟩,?_⟩⟩
    · rintro _ ⟨x,hx,rfl⟩
      exact ((he x).mp hx).1
    · rintro _ ⟨x,hx,rfl⟩
      exact ((he x).mp hx).2
  · rw [if_neg h]
    exact Set.not_nonempty_iff_eq_empty.mp (fun hn ↦ h ((lower_test A b hc).mpr hn))

theorem none_iff (hc : IsCompact (rational_matrix_polyhedron A b)) :
    bounds A b = none ↔ rational_matrix_polyhedron A b = ∅ := by
  simp [bounds,lower_test A b hc, Set.not_nonempty_iff_eq_empty]

end FlatnessBits.Endpoints
