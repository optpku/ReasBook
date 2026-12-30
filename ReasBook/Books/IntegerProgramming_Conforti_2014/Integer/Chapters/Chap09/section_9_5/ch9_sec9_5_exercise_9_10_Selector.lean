/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_5.ch9_sec9_5_exercise_9_10_Ranges
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_5.ch9_sec9_5_exercise_9_10_EqualityRow
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_5.ch9_sec9_5_exercise_9_10_BoxReduction

/-! Section 9.1.3. A compact nonempty polyhedron with empty interior has
a nonzero inequality row constant on the whole set. Scan the actual rows
after clearing denominators and compute the extrema to detect this case.
The full-dimensional routine is called only after this test fails. -/

namespace FlatnessBits.BranchSearch
open Projection
variable {m n : ℕ}
variable (A : Matrix (Fin m) (Fin (n + 1)) ℚ) (b : Fin m → ℚ)

def fixedRow (i : Fin m) : Bool :=
  let d := common_denominator_scaled_vector (A i)
  if d = 0 then false else
    match extrema A b d with
    | none => false
    | some (l, u) => decide (l = u)

def scan := (List.finRange m).find? (fixedRow A b)

theorem scan_spec {i : Fin m} (h : scan A b = some i) :
    common_denominator_scaled_vector (A i) ≠ 0 ∧
    ∃ l : ℚ, extrema A b (common_denominator_scaled_vector (A i)) = some (l, l) := by
  have hs := List.find?_some h
  unfold fixedRow at hs
  dsimp only at hs
  split at hs
  · contradiction
  · next hn =>
    refine ⟨hn,?_⟩
    split at hs
    · contradiction
    · next l u he =>
      have : l = u := of_decide_eq_true hs
      subst u
      exact ⟨l,he⟩

theorem scan_complete (hc : IsCompact (rational_matrix_polyhedron A b))
    (hne : (rational_matrix_polyhedron A b).Nonempty)
    (h : scan A b = none) :
    (interior (rational_matrix_polyhedron A b)).Nonempty := by
  apply (Convex.interior_nonempty_iff_affineSpan_eq_top (rationalMatrixPolyhedronConvex A b)).mpr
  by_contra ha
  obtain ⟨i,hi,heq⟩ := EqualityRow.exists_constant A b hne ha
  let d := common_denominator_scaled_vector (A i)
  obtain ⟨l,u,hr⟩ := extrema_nonempty A b d hc hne
  have hs := extrema_spec A b d hc
  rw [hr] at hs
  obtain ⟨x,hx,hxl⟩ := hs.1.1
  obtain ⟨y,hy,hyu⟩ := hs.2.1
  have eq : (l : ℝ) = (u : ℝ) := hxl.symm.trans ((heq x hx y hy).trans hyu)
  have hu : l = u := by exact_mod_cast eq
  apply List.find?_eq_none.mp h i (List.mem_finRange i)
  simp [fixedRow,hi,show extrema A b (common_denominator_scaled_vector (A i)) = _ from hr,hu]

abbrev FullStep := ∀ {m n : ℕ}, Matrix (Fin m) (Fin (n + 1)) ℚ → (Fin m → ℚ) →
  Sum (Fin (n + 1) → ℤ) (Fin (n + 1) → ℤ)

def plan (s : FullStep) : Strategy := fun A b ↦
  if (extrema A b 0).isNone then .infeasible else
  let answer := match scan A b with
    | some i => Sum.inr (common_denominator_scaled_vector (A i))
    | none => s A b
  match answer with
  | .inl z => .point z
  | .inr d =>
    match extrema A b d with
    | none => .infeasible
    | some (l, u) => .split d l u

def Narrow (A : Matrix (Fin m) (Fin (n + 1)) ℚ) (b : Fin m → ℚ) :
    Decision n → Prop
  | .infeasible => ¬contains_integral_point (rational_matrix_polyhedron A b)
  | .point z => z ∈ points A b
  | .split d l u => d ≠ 0 ∧ Levels.Encloses (rational_matrix_polyhedron A b) d l u ∧
    ((Levels.levels l u).length : ℝ) ≤ flat_direction_bound (n + 1) + 1 ∧
    ∀ k ∈ Levels.levels l u, EncodingSize.integer k ≤ Projection.bound A b d

def FullSpec (s : FullStep) : Prop :=
  ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin (n + 1)) ℚ) (b : Fin m → ℚ),
    (interior (rational_matrix_polyhedron A b)).Nonempty →
    IsCompact (rational_matrix_polyhedron A b) →
    match s A b with
    | .inl z => z ∈ points A b
    | .inr d => d ≠ 0 ∧ directional_width (rational_matrix_polyhedron A b) d ≤ flat_direction_bound (n + 1)

end FlatnessBits.BranchSearch

namespace FlatnessBits.BranchSearch
open Projection
variable {m n : ℕ}

theorem plan_narrow {s : FullStep} (hs : FullSpec s)
    (A : Matrix (Fin m) (Fin (n + 1)) ℚ) (b : Fin m → ℚ)
    (hc : IsCompact (rational_matrix_polyhedron A b)) :
    Narrow A b (plan s A b) := by
  by_cases hne : (rational_matrix_polyhedron A b).Nonempty
  · obtain ⟨l,u,he⟩ := extrema_nonempty A b 0 hc hne
    simp only [plan, he, Option.isNone_some, Bool.false_eq_true, if_false]
    cases hr : scan A b with
    | some i =>
      obtain ⟨hi,t,ht⟩ := scan_spec A b hr
      have hp : 0 ≤ flat_direction_bound (n + 1) := by
        unfold flat_direction_bound
        exact mul_nonneg (by positivity) (Real.rpow_nonneg (by norm_num) _)
      simp only [ht, Narrow]
      exact ⟨hi,encloses A b _ hc ht,Levels.count (by simpa using hp) hp,
        fun k hk ↦ (Levels.size hk).trans (extrema_size A b _ ht)⟩
    | none =>
      have hv := hs A b (scan_complete A b hc hne hr) hc
      cases ha : s A b with
      | inl z =>
        simp only [ha,Narrow] at hv ⊢
        exact hv
      | inr d =>
        simp only [ha] at hv ⊢
        obtain ⟨v,w,hw⟩ := extrema_nonempty A b d hc hne
        simp only [hw,Narrow]
        exact ⟨hv.1,encloses A b _ hc hw,branch_count A b hc ⟨d,hv⟩ hw,
          fun k hk ↦ (Levels.size hk).trans (extrema_size A b _ hw)⟩
  · have he := Set.not_nonempty_iff_eq_empty.mp hne
    have h := (extrema_none A b 0 hc).mpr he
    simp [plan,h,Narrow,he,contains_integral_point_iff]

theorem plan_admissible {s : FullStep} (hs : FullSpec s) : Admissible (plan s) := by
  intro m n A b hc
  have hn := plan_narrow hs A b hc
  cases he : plan s A b <;> simp only [he,Narrow] at hn ⊢
  · exact hn
  · exact hn
  · exact ⟨hn.1,hn.2.1⟩

/-- Functional composition of the geometric step with the complete recursion,
including bounded truncation on noncompact input. -/
theorem all_inputs {s : FullStep} (hs : FullSpec s)
    (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) :
    (∀ z, BoxReduction.solve A b (plan s) = some z →
      Int.cast ∘ z ∈ rational_matrix_polyhedron A b) ∧
    (BoxReduction.solve A b (plan s) = none ↔
      ¬ contains_integral_point (rational_matrix_polyhedron A b)) :=
  BoxReduction.solve_spec A b (plan_admissible hs)

end FlatnessBits.BranchSearch
