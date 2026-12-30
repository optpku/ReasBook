/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_5.ch9_sec9_5_exercise_9_10_Cut
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_5.ch9_sec9_5_exercise_9_10_NormalForm
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_5.ch9_sec9_5_exercise_9_10_Compact

/-! Exercise 9.10. The geometric step must supply either a point, an
infeasibility verdict or an enclosing interval in a nonzero direction.
The recursion itself computes the coordinate changes, the admissible
integer layers, the reduced systems, and the recovered witness. -/

namespace FlatnessBits.BranchSearch
open scoped Matrix
variable {m n : ℕ}

inductive Decision (n : ℕ) where
  | infeasible
  | point (z : Fin (n + 1) → ℤ)
  | split (d : Fin (n + 1) → ℤ) (lo hi : ℚ)

abbrev Strategy := ∀ {m n : ℕ}, Matrix (Fin m) (Fin (n + 1)) ℚ → (Fin m → ℚ) → Decision n

def Admissible (s : Strategy) : Prop :=
  ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin (n + 1)) ℚ) (b : Fin m → ℚ),
    IsCompact (rational_matrix_polyhedron A b) →
    match s A b with
    | .infeasible => ¬ contains_integral_point (rational_matrix_polyhedron A b)
    | .point z => z ∈ points A b
    | .split d lo hi => d ≠ 0 ∧ Levels.Encloses (rational_matrix_polyhedron A b) d lo hi

def makeCut (d : Fin (n + 1) → ℤ) (lo hi : ℚ) : Cut n :=
  ⟨d, lo, hi, NormalForm.transform d⟩

abbrev Child (m n : ℕ) :=
  Matrix (Fin m) (Fin n) ℚ → (Fin m → ℚ) → Option (Fin n → ℤ)

def Cut.atLevel (c : Cut n) (A : Matrix (Fin m) (Fin (n + 1)) ℚ) (b : Fin m → ℚ)
    (child : Child m n) (j : ℤ) : Option (Fin (n + 1) → ℤ) :=
  if coefficientGcd c.d ∣ j then
    (child (c.childA A) (c.childb A b j)).map (restore c.D (c.origin j))
  else none

def recursive (s : Strategy) {m : ℕ} : {n : ℕ} → Child m n
  | 0, _, b => (leafRun b).answer
  | _ + 1, A, b =>
    match s A b with
    | .infeasible => none
    | .point z => some z
    | .split d lo hi =>
      let c := makeCut d lo hi
      c.levels.findSome? (c.atLevel A b (recursive s))

def Answers (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)
    (r : Option (Fin n → ℤ)) : Prop :=
  (∀ z, r = some z → z ∈ points A b) ∧
  (r = none → ¬ contains_integral_point (rational_matrix_polyhedron A b))

theorem Cut.find_correct (c : Cut n) (A : Matrix (Fin m) (Fin (n + 1)) ℚ)
    (b : Fin m → ℚ) (child : Child m n)
    (hp : IsCompact (rational_matrix_polyhedron A b))
    (hc : c.Valid A b)
    (ih : ∀ A b, IsCompact (rational_matrix_polyhedron A b) → Answers A b (child A b)) :
    Answers A b (c.levels.findSome? (c.atLevel A b child)) := by
  have step (j : ℤ) := ih (c.childA A) (c.childb A b j)
    (reduced_compact A b c.T (c.origin j) hc.2.1 hp)
  constructor
  · intro z hz
    obtain ⟨j, _, hj⟩ := List.exists_of_findSome?_eq_some hz
    unfold atLevel at hj
    split at hj
    · obtain ⟨y,hy,rfl⟩ := Option.map_eq_some_iff.mp hj
      exact (tailColumnsPolyhedronMembership_iff A b c.D (c.origin j) y).2
        ((step j).1 y hy)
    · contradiction
  · intro hnone hx
    obtain ⟨z,hz⟩ := contains_integral_point_iff.mp hx
    let j := c.d ⬝ᵥ z
    have hd : coefficientGcd c.d ∣ j :=
      (intDot_exists_iff_dvd_coefficientGcd c.d j).mp ⟨z,rfl⟩
    have hn := List.findSome?_eq_none_iff.mp hnone j (Levels.covers hc.2.2.2 z hz)
    rw [atLevel, if_pos hd, Option.map_eq_none_iff] at hn
    have hm : z ∈ {x | c.d ⬝ᵥ x = j} := rfl
    rw [c.param A b hc j hd] at hm
    obtain ⟨y,hy⟩ := hm
    apply (step j).2 hn
    refine contains_integral_point_iff.mpr ⟨y, ?_⟩
    apply (tailColumnsPolyhedronMembership_iff A b c.D (c.origin j) y).1
    change c.origin j + c.D *ᵥ y = z at hy
    rw [hy]
    exact hz

end FlatnessBits.BranchSearch

namespace FlatnessBits.BranchSearch
variable {m n : ℕ}
theorem recursive_answers {s : Strategy} (hs : Admissible s)
    (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)
    (hp : IsCompact (rational_matrix_polyhedron A b)) :
    Answers A b (recursive s A b) := by
  induction n generalizing b with
  | zero =>
    rw [recursive]
    exact ⟨(search_spec A b (.leaf b) (leaf_covers A b)).1,
           (search_spec A b (.leaf b) (leaf_covers A b)).2.mp⟩
  | succ n ih =>
    have h := hs A b hp
    rw [recursive]
    cases he : s A b with
    | infeasible =>
      simp only [he] at h ⊢
      exact ⟨by simp, fun _ ↦ h⟩
    | point z =>
      simp only [he] at h ⊢
      exact ⟨by intro y hy; cases hy; exact h, by simp⟩
    | split d lo hi =>
      simp only [he] at h ⊢
      have ht := NormalForm.transform_spec d
      exact (makeCut d lo hi).find_correct A b (recursive s) hp
        ⟨h.1,ht.1,ht.2,h.2⟩ ih

theorem recursive_spec {s : Strategy} (hs : Admissible s)
    (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)
    (hp : IsCompact (rational_matrix_polyhedron A b)) :
    (∀ z, recursive s A b = some z → Int.cast ∘ z ∈ rational_matrix_polyhedron A b) ∧
    (recursive s A b = none ↔ ¬ contains_integral_point (rational_matrix_polyhedron A b)) := by
  have h := recursive_answers hs A b hp
  refine ⟨h.1,h.2,?_⟩
  intro hn
  cases he : recursive s A b with
  | none => rfl
  | some z => exact (hn (contains_integral_point_iff.mpr ⟨z,h.1 _ he⟩)).elim
end FlatnessBits.BranchSearch
