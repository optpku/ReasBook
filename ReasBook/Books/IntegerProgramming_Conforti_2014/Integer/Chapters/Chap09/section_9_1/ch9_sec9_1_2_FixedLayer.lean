/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_5.ch9_sec9_5_exercise_9_10_Recursive

/-! Exercise 9.10. An equality admits at most one integral level. Test
integrality and the gcd condition before making the lower-dimensional
system. The point-set identity also supplies the witness reconstruction. -/
namespace FlatnessBits.FixedLayer
open BranchSearch
open scoped Matrix
variable {m n : ℕ}

def level (d : Fin (n + 1) → ℤ) (l : ℚ) : Option ℤ :=
  let j := ⌊l⌋
  if (j : ℚ) = l ∧ coefficientGcd d ∣ j then some j else none

theorem level_spec (d : Fin (n + 1) → ℤ) (l : ℚ) {j : ℤ} :
    level d l = some j ↔ j ∈ Levels.levels l l ∧ coefficientGcd d ∣ j := by
  rw [Levels.mem_levels]
  constructor
  · unfold level
    dsimp only
    split
    · intro h
      cases Option.some.inj h
      rename_i h₀
      exact ⟨⟨h₀.1.ge, h₀.1.le⟩, h₀.2⟩
    · simp
  · rintro ⟨⟨hl, hu⟩, hd⟩
    rw [le_antisymm hl hu]
    simp [level, hd]

theorem level_size {d : Fin (n + 1) → ℤ} {l : ℚ} {j : ℤ} (h : level d l = some j) :
    EncodingSize.integer j ≤ EncodingSize.rational l := by
  simpa only [max_self] using Levels.size ((level_spec d l).mp h).1

variable (A : Matrix (Fin m) (Fin (n + 1)) ℚ) (b : Fin m → ℚ)
variable {d : Fin (n + 1) → ℤ} {l : ℚ} {j : ℤ}

theorem covers (he : Levels.Encloses (rational_matrix_polyhedron A b) d l l)
    (z : Fin (n + 1) → ℤ) (hz : z ∈ points A b) : level d l = some (d ⬝ᵥ z) :=
  (level_spec d l).mpr ⟨Levels.covers he z hz,
    (intDot_exists_iff_dvd_coefficientGcd d _).mp ⟨z, rfl⟩⟩

theorem none_infeasible (he : Levels.Encloses (rational_matrix_polyhedron A b) d l l)
    (h : level d l = none) : ¬ contains_integral_point (rational_matrix_polyhedron A b) := by
  intro hx
  obtain ⟨z, hz⟩ := contains_integral_point_iff.mp hx
  have hc := covers A b he z hz
  rw [h] at hc
  contradiction

theorem child_compact (d : Fin (n + 1) → ℤ) (l : ℚ) (j : ℤ)
    (hp : IsCompact (rational_matrix_polyhedron A b)) :
    IsCompact (rational_matrix_polyhedron ((makeCut d l l).childA A)
      ((makeCut d l l).childb A b j)) :=
  reduced_compact A b (NormalForm.transform d) ((makeCut d l l).origin j)
    (NormalForm.transform_spec d).1 hp

theorem restore_mem (d : Fin (n + 1) → ℤ) (l : ℚ) (j : ℤ) (y : Fin n → ℤ)
    (hy : y ∈ points ((makeCut d l l).childA A) ((makeCut d l l).childb A b j)) :
    restore (makeCut d l l).D ((makeCut d l l).origin j) y ∈ points A b :=
  (tailColumnsPolyhedronMembership_iff A b (makeCut d l l).D
    ((makeCut d l l).origin j) y).2 hy

theorem points_eq (hd : d ≠ 0) (he : Levels.Encloses (rational_matrix_polyhedron A b) d l l)
    (h : level d l = some j) :
    points A b = restore (makeCut d l l).D ((makeCut d l l).origin j) ''
      points ((makeCut d l l).childA A) ((makeCut d l l).childb A b j) := by
  let c := makeCut d l l
  have hc : c.Valid A b :=
    ⟨hd, (NormalForm.transform_spec d).1, (NormalForm.transform_spec d).2, he⟩
  apply Set.Subset.antisymm
  · intro z hz
    have hm : z ∈ {x | c.d ⬝ᵥ x = j} := Option.some.inj ((covers A b he z hz).symm.trans h)
    rw [c.param A b hc j ((level_spec d l).mp h).2] at hm
    obtain ⟨y, hy⟩ := hm
    refine ⟨y, ?_, hy⟩
    apply (tailColumnsPolyhedronMembership_iff A b c.D (c.origin j) y).1
    change c.origin j + c.D *ᵥ y = z at hy
    rw [hy]
    exact hz
  · rintro _ ⟨y, hy, rfl⟩
    exact restore_mem A b d l j y hy

theorem feasible_iff (hd : d ≠ 0)
    (he : Levels.Encloses (rational_matrix_polyhedron A b) d l l)
    (h : level d l = some j) :
    contains_integral_point (rational_matrix_polyhedron A b) ↔
    contains_integral_point (rational_matrix_polyhedron ((makeCut d l l).childA A)
      ((makeCut d l l).childb A b j)) := by
  rw [contains_integral_point_iff, contains_integral_point_iff]
  change (points A b).Nonempty ↔
    (points ((makeCut d l l).childA A) ((makeCut d l l).childb A b j)).Nonempty
  rw [points_eq A b hd he h, Set.image_nonempty]

end FlatnessBits.FixedLayer
