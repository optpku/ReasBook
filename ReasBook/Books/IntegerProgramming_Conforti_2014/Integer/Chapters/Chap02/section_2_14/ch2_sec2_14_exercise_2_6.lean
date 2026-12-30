/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import Mathlib

namespace PigeonholeIP

def relaxation (n : ℕ) (x : Fin (n+1) → Fin n → ℝ) : Prop :=
  (∀ i j, x i j ∈ Set.Icc (0 : ℝ) 1) ∧
  (∀ i, ∑ j, x i j = 1) ∧
  (∀ i k, i ≠ k → ∀ j, x i j + x k j ≤ 1)

theorem exercise_2_6_integer (n : ℕ) :
    ¬ ∃ x, relaxation n x ∧ ∀ i j, x i j = 0 ∨ x i j = 1 := by
  rintro ⟨x,⟨_,hs,hpair⟩,hb⟩
  have one (i) : ∃ j, x i j = 1 := by
    obtain ⟨j,_,hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero (show ∑ j, x i j ≠ 0 by rw [hs]; norm_num)
    exact ⟨j,(hb i j).resolve_left hj⟩
  choose f hf using one
  have inj : Function.Injective f := by
    intro i k h
    by_contra hne
    have h' := hpair i k hne (f i)
    rw [hf,h,hf] at h'
    norm_num at h'
  simpa using Fintype.card_le_of_injective f inj

theorem exercise_2_6_lp (n : ℕ) : (∃ x, relaxation n x) ↔ 2 ≤ n := by
  constructor
  · rintro ⟨x,_,hs,hp⟩
    by_contra h
    interval_cases n
    · simpa using hs 0
    · have h0 := hs 0
      have h1 := hs 1
      simp at h0 h1
      linarith [hp 0 1 (by decide) 0]
  · intro hn
    have h : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have pos : (0 : ℝ) < n := by linarith
    refine ⟨fun _ _ => 1 / n,fun _ _ => ⟨by positivity, (div_le_iff₀ pos).mpr (by linarith)⟩,?_,?_⟩
    · intro i
      simp [ne_of_gt pos]
    · intro i k _ j
      rw [← add_div, div_le_iff₀ pos]
      linarith

end PigeonholeIP
