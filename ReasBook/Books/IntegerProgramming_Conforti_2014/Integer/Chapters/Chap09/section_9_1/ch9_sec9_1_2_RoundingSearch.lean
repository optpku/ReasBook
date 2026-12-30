/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_RationalGrid

/-! Total witness extraction on the textbook domain. The existence proof
is erased. Each level tests an explicit finite grid, so the selected data
come from the rational computations. No polynomial bound on the search. -/
open FlatnessGeometry
namespace FlatnessBits.RoundingSearch
open RationalGrid

variable {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)

def accept (p : Data n) : Bool := ExactRounding.check A b p.1 p.2

def trial (k : ℕ) : Option (Data n) := (grid n k).find? (accept A b)

theorem trial_some_iff (k : ℕ) :
    (trial A b k).isSome = true ↔ ∃ p ∈ grid n k, accept A b p = true :=
  List.find?_isSome

theorem trial_sound {k : ℕ} {p : Data n} (h : trial A b k = some p) :
    IsUnit p.1.det ∧ E (innerMatrix p.1) p.2 ⊆ rational_matrix_polyhedron A b ∧
    rational_matrix_polyhedron A b ⊆ E p.1 p.2 :=
  (ExactRounding.check_iff A b p.1 p.2).mp (show accept A b p = true from List.find?_some (p := accept A b) h)

theorem termination : (∃ k, (trial A b k).isSome = true) ↔
    (interior (rational_matrix_polyhedron A b)).Nonempty ∧
    IsCompact (rational_matrix_polyhedron A b) := by
  rw [← ExactRounding.domain]
  constructor
  · rintro ⟨k,h⟩
    obtain ⟨p,_,hp⟩ := (trial_some_iff A b k).mp h
    exact ⟨p.1,p.2,hp⟩
  · rintro ⟨C,a,ha⟩
    obtain ⟨k,hk⟩ := (grid_mem C a).exists
    exact ⟨k,(trial_some_iff A b k).mpr ⟨(C,a),hk,ha⟩⟩

variable (hi : (interior (rational_matrix_polyhedron A b)).Nonempty)
  (hk : IsCompact (rational_matrix_polyhedron A b))

def level (hi : (interior (rational_matrix_polyhedron A b)).Nonempty)
    (hk : IsCompact (rational_matrix_polyhedron A b)) : ℕ :=
  Nat.find ((termination A b).mpr ⟨hi,hk⟩)

include hi hk in
theorem hit : (trial A b (level A b hi hk)).isSome = true :=
  Nat.find_spec ((termination A b).mpr ⟨hi,hk⟩)

def generate (hi : (interior (rational_matrix_polyhedron A b)).Nonempty)
    (hk : IsCompact (rational_matrix_polyhedron A b)) : Data n :=
  (trial A b (level A b hi hk)).get (hit A b hi hk)

theorem first : trial A b (level A b hi hk) = some (generate A b hi hk) ∧
    ∀ j < level A b hi hk, trial A b j = none := by
  refine ⟨(Option.some_get (hit A b hi hk)).symm,?_⟩
  intro j hj
  have hn := Nat.find_min ((termination A b).mpr ⟨hi,hk⟩) hj
  cases ht : trial A b j with
  | none => rfl
  | some p => exact (hn (by rw [ht]; rfl)).elim

theorem correct :
    let p := generate A b hi hk
    IsUnit p.1.det ∧ E (innerMatrix p.1) p.2 ⊆ rational_matrix_polyhedron A b ∧
    rational_matrix_polyhedron A b ⊆ E p.1 p.2 :=
  trial_sound A b (first A b hi hk).1

theorem search_prefix :
    let k := level A b hi hk
    let p := generate A b hi hk
    ∃ before after, grid n k = before ++ p :: after ∧
      (∀ q ∈ before, accept A b q = false) ∧
      before.length + 1 ≤ ((2*k+1)*k) ^ (n*n+n) ∧
      ∀ j < k, ∀ q ∈ grid n j, accept A b q = false := by
  obtain ⟨h,hl⟩ := first A b hi hk
  obtain ⟨_,xs,ys,e,hs⟩ := List.find?_eq_some_iff_append.mp h
  refine ⟨xs,ys,e,?_,?_,?_⟩
  · simpa using hs
  · rw [← grid_length, e, List.length_append, List.length_cons]
    omega
  · intro j hj q hq
    simpa using List.find?_eq_none.mp (hl j hj) q hq

end FlatnessBits.RoundingSearch
