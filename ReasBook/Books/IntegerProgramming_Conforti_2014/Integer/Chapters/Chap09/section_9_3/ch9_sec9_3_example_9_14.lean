/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import Mathlib
import Mathlib.GroupTheory.GroupAction.Defs
import Mathlib.Algebra.Group.Action.End
import Mathlib.Logic.Equiv.Basic

-- Declarations for this item will be appended below by the statement pipeline.

-- Domain-style sampling for this file:
-- * primary domain: permutation-group orbits for orbital fixing in a symmetric binary MILP
-- * sampled owner abstractions:
--   - mathlib's canonical orbit owner `MulAction.orbit`
--   - mathlib's canonical transitivity consequence `MulAction.orbit_eq_univ`
--   - mathlib's characterization theorem `MulAction.isPretransitive_iff_orbit_eq_univ`
--   - Chapter 9.5 Exercise 9.21's recall-only pattern for permutation-action facts already owned
--     upstream
-- * source/core/bridge triage:
--   - Example 9.14 is a `bridge/view` use of the canonical permutation-action owner
--   - `MulAction.orbit` is the `core/canonical` owner
--   - the source-facing membership consequence is used by orbital fixing
-- * primitive data: the index type `Fin n`, a chosen variable index `i`, and the full symmetric
--   group action
-- * derived API: the full-orbit fact `orbit_eq_univ` and its point-membership consequence

open MulAction

section Example_9_14

variable {n : ℕ}

/-- Example 9.14. Any two variable indices lie in the same permutation orbit under the full
symmetric-group action. -/
theorem example_9_14_mem_orbit (i j : Fin n) :
    j ∈ orbit (Equiv.Perm (Fin n)) i := by
  -- The transposition swapping `i` and `j` sends `i` to `j`.
  exact MulAction.mem_orbit_iff.mpr ⟨Equiv.swap i j, Equiv.swap_apply_left i j⟩

/-- Example 9.14. Under the full symmetric-group action, the orbit of any variable index is all
of `Fin n`. -/
theorem example_9_14_orbit_eq_univ (i : Fin n) :
    orbit (Equiv.Perm (Fin n)) i = Set.univ := by
  -- Every index lies in the orbit via the transposition witness above.
  apply Set.eq_univ_of_forall
  intro j
  exact example_9_14_mem_orbit i j

end Example_9_14

namespace Example914
variable {n : ℕ}

def LP (x : Fin n → ℝ) : Prop :=
  (∀ i, 0 ≤ x i ∧ x i ≤ 1) ∧ ∀ i j, i ≠ j → x i + x j ≤ 1

theorem root_bound (hn : 3 ≤ n) {x : Fin n → ℝ} (hx : LP x) :
    ∑ i, x i ≤ (n : ℝ)/2 := by
  have h (i : Fin n) : ∑ j, (x i + x j) ≤
      ∑ j, (1 + if i = j then 2*x i - 1 else 0) := by
    apply Finset.sum_le_sum
    intro j _
    by_cases hij : i = j
    · subst j; simp; linarith
    · simpa [hij] using hx.2 i j hij
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)
  simp [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum] at hs
  have hp : 0 < (n:ℝ) - 1 := by
    have : (3:ℝ) ≤ n := by exact_mod_cast hn
    linarith
  apply le_of_mul_le_mul_left _ hp
  nlinarith

theorem root_optimum (hn : 3 ≤ n) :
    IsGreatest ((fun x : Fin n → ℝ => ∑ i, x i) '' {x | LP x}) ((n:ℝ)/2) := by
  refine ⟨⟨fun _ => 1/2,?_,?_⟩,?_⟩
  · norm_num [LP]
  · simp; ring
  · rintro _ ⟨x,hx,rfl⟩
    exact root_bound hn hx

theorem one_branch (i : Fin n) :
    {x | LP x ∧ x i = 1} = {fun j => if j = i then (1:ℝ) else 0} := by
  ext x
  constructor
  · rintro ⟨hx,hi⟩
    apply Set.mem_singleton_iff.mpr
    funext j
    by_cases h : j = i
    · simp [h,hi]
    · rw [if_neg h]
      linarith [(hx.1 j).1,hx.2 j i h]
  · rintro rfl
    refine ⟨⟨fun j => by dsimp; split <;> norm_num,?_⟩,by simp⟩
    intro j k h
    dsimp
    split_ifs <;> norm_num <;> grind

theorem integer_bound {x : Fin n → ℝ} (hx : LP x) (hb : ∀ i, x i = 0 ∨ x i = 1) :
    ∑ j, x j ≤ 1 := by
  by_cases h : ∃ i, x i = 1
  · obtain ⟨i,hi⟩ := h
    have he : x ∈ {z | LP z ∧ z i = 1} := ⟨hx,hi⟩
    rw [one_branch,Set.mem_singleton_iff] at he
    simp [he]
  · push Not at h
    simp [show ∀ i, x i = 0 from fun i => (hb i).resolve_right (h i)]

theorem zero_branch (i : Fin n) :
    {x : Fin n → ℝ | LP x ∧ ∀ j ∈ orbit (Equiv.Perm (Fin n)) i, x j = 0} = {0} := by
  ext x
  constructor
  · rintro ⟨_,hz⟩
    exact Set.mem_singleton_iff.mpr (funext fun j => hz j (example_9_14_mem_orbit i j))
  · rintro rfl
    simp [LP]

theorem branch_values (i : Fin n) :
    (∑ j, (if j = i then (1:ℝ) else 0)) = 1 ∧ (∑ _ : Fin n, (0:ℝ)) = 0 := by simp

theorem prune_by_symmetry (i : Fin n) (x : Fin n → ℝ) (hx : LP x)
    (hb : ∀ j, x j = 0 ∨ x j = 1) (hi : x i = 0) :
    x = 0 ∨ ∃ σ : Equiv.Perm (Fin n), σ i ≠ i ∧ LP (x ∘ σ) ∧
      (x ∘ σ) i = 1 ∧ ∑ j, (x ∘ σ) j = ∑ j, x j := by
  by_cases h : ∃ j, x j = 1
  · obtain ⟨j,hj⟩ := h
    let σ := Equiv.swap i j
    have hσ : (x ∘ σ) i = 1 := by simp [σ,hj]
    refine Or.inr ⟨σ,?_,⟨fun k => hx.1 _,fun k l hkl => hx.2 _ _ (σ.injective.ne hkl)⟩,
      hσ,Equiv.sum_comp σ x⟩
    intro he
    simp [he,hi] at hσ
  · push Not at h
    exact Or.inl (funext fun j => (hb j).resolve_right (h j))

end Example914
