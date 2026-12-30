/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap02.section_2_14.ch2_sec2_14_exercise_2_7

theorem exercise_2_9 {m n : Type} [Fintype n] (A : Matrix m n ℤ)
    (h : IsZeroOneMatrix A) (two : ∀ i, (rowSupport A i).card = 2) :
    (packingSet A).ncard = (coveringSet A).ncard := by
  let f : (n → ℤ) → n → ℤ := fun x j => 1 - x j
  have inv : Function.Involutive f := fun x => by funext j; simp [f]
  have bit : ∀ x, IsZeroOneVector x → IsZeroOneVector (f x) := by
    intro x hx j
    rcases hx j with e|e <;> simp [f,e]
  have row (x : n → ℤ) (i : m) : integerRowSum A i (f x) = 2 - integerRowSum A i x := by
    rw [integerRowSum_eq_sum_rowSupport A h,integerRowSum_eq_sum_rowSupport A h]
    simp [f,Finset.sum_sub_distrib,two]
  have bij : Set.BijOn f (packingSet A) (coveringSet A) := by
    refine ⟨?_,inv.injective.injOn,?_⟩
    · intro x hx
      exact ⟨bit x hx.1,fun i => by rw [row]; linarith [hx.2 i]⟩
    · intro y hy
      exact ⟨f y,⟨bit y hy.1,fun i => by rw [row]; linarith [hy.2 i]⟩,inv y⟩
  exact bij.ncard_eq
