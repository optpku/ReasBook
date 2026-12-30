/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_5.ch9_sec9_5_exercise_9_10_Extrema

/-! Detect boundedness of a nonempty rational polyhedron by checking
both signs in every one-dimensional coordinate projection. -/
namespace FlatnessBits.BoundedTest
open Projection

def twoSided (s : Projection.System 1) : Bool :=
  decide ((Interval.lowers s.A s.b).Nonempty ∧ (Interval.uppers s.A s.b).Nonempty)

theorem bounds (s : Projection.System 1) (hs : twoSided s = true)
    {x : ℝ} (hx : x ∈ values s) :
    (Interval.lo s.A s.b : ℝ) ≤ x ∧ x ≤ (Interval.hi s.A s.b : ℝ) := by
  obtain ⟨hl,hu⟩ := of_decide_eq_true hs
  obtain ⟨y,hy,rfl⟩ := hx
  have h := (Interval.rows _ _ y).mp hy
  rw [Interval.lo, Interval.hi, dif_pos hl, dif_pos hu]
  constructor
  · obtain ⟨i,hi,e⟩ := Finset.mem_image.mp (Finset.max'_mem _ hl)
    rw [← e, Rat.cast_div, div_le_iff_of_neg (by exact_mod_cast (Finset.mem_filter.mp hi).2 :
      (s.A i 0 : ℝ) < 0)]
    exact h i
  · obtain ⟨i,hi,e⟩ := Finset.mem_image.mp (Finset.min'_mem _ hu)
    rw [← e, Rat.cast_div, le_div_iff₀ (by exact_mod_cast (Finset.mem_filter.mp hi).2 :
      0 < (s.A i 0 : ℝ))]
    exact h i

variable {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)

def coord (j : Fin n) := project A b (Pi.single j 1)

theorem coord_mem {x : Fin n → ℝ} (hx : x ∈ rational_matrix_polyhedron A b) (j : Fin n) :
    x j ∈ values (coord A b j) := by
  rw [coord, project_spec]
  refine ⟨x,hx,?_⟩
  simp [integral_direction_linear_form, dotProduct, Pi.single_apply]

def check : Bool := decide (∀ j, twoSided (coord A b j) = true)

theorem sound (h : check A b = true) : IsCompact (rational_matrix_polyhedron A b) := by
  rw [check, decide_eq_true_eq] at h
  let s := coord A b
  let l : Fin n → ℝ := fun j ↦ Interval.lo (s j).A (s j).b
  let u : Fin n → ℝ := fun j ↦ Interval.hi (s j).A (s j).b
  apply (isCompact_Icc (a := l) (b := u)).of_isClosed_subset
  · exact isClosed_polyhedron_le_set_local _ _
  intro x hx
  have h' := fun j ↦ bounds (s j) (h j) (coord_mem A b hx j)
  exact ⟨fun j ↦ (h' j).1, fun j ↦ (h' j).2⟩

theorem complete (hne : (rational_matrix_polyhedron A b).Nonempty)
    (hc : IsCompact (rational_matrix_polyhedron A b)) : check A b = true := by
  rw [check, decide_eq_true_eq]
  intro j
  let s := coord A b j
  obtain ⟨x,hx⟩ := hne
  obtain ⟨y,hy,_⟩ := coord_mem A b hx j
  have hi : IsCompact (values s) := by
    unfold s coord
    rw [project_spec]
    exact Graph.compact_image A b _ hc
  rw [twoSided, decide_eq_true_eq]
  exact Interval.both s.A s.b ⟨y,hy⟩ (Endpoints.compact_of_image s.set hi)

end FlatnessBits.BoundedTest
