/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import Mathlib

namespace PolytopeDifference

open scoped Matrix

/-- Choice of constants before optimizing. The left and right sets
record all attainable objective values, including for an empty P or
an empty index set of strict inequalities. -/
theorem exercise_2_31 {m n k : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (D : Matrix (Fin k) (Fin n) ℝ) (d : Fin k → ℝ)
    (hp : IsCompact {x | A *ᵥ x ≤ b}) :
    ∃ M : Fin k → ℝ, ∀ c : Fin n → ℝ,
      {r | ∃ x, x ∈ {x | A *ᵥ x ≤ b} \ {x | ∀ i, (D *ᵥ x) i < d i} ∧ c ⬝ᵥ x = r} =
      {r | ∃ x, ∃ z : Fin k → ℝ, A *ᵥ x ≤ b ∧ (∀ i, z i = 0 ∨ z i = 1) ∧
        ∑ i, z i = 1 ∧ (∀ i, d i - M i * (1 - z i) ≤ (D *ᵥ x) i) ∧ c ⬝ᵥ x = r} := by
  have bound (i : Fin k) : ∃ t, ∀ x, A *ᵥ x ≤ b → d i - (D *ᵥ x) i ≤ t := by
    have h : Continuous (fun x => d i - (D *ᵥ x) i) := by
      simp only [Matrix.mulVec, dotProduct]
      fun_prop
    obtain ⟨t,ht⟩ := (hp.image h).bddAbove
    exact ⟨t,fun x hx => ht ⟨x,hx,rfl⟩⟩
  choose M hM using bound
  refine ⟨M,fun c => ?_⟩
  ext r
  constructor
  · rintro ⟨x,⟨hx,h⟩,e⟩
    change ¬ ∀ i, (D *ᵥ x) i < d i at h
    push Not at h
    obtain ⟨i,hi⟩ := h
    refine ⟨x,fun j => if i = j then 1 else 0,hx,fun j => by dsimp; split <;> simp,by simp,?_,e⟩
    intro j
    by_cases he : i = j
    · subst j; simpa using hi
    · simp only [if_neg he,sub_zero,mul_one]
      linarith [hM j x hx]
  · rintro ⟨x,z,hx,hz,hs,hr,e⟩
    obtain ⟨i,_,hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (show ∑ j, z j ≠ 0 by rw [hs]; norm_num)
    specialize hr i
    rw [(hz i).resolve_left hi] at hr
    simp at hr
    exact ⟨x,⟨hx,fun h => (not_lt.mpr hr) (h i)⟩,e⟩

end PolytopeDifference
