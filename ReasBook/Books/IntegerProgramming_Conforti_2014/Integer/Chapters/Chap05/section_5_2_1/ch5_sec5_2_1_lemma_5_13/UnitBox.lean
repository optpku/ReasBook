/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap05.section_5_2_1.ch5_sec5_2_1_theorem_5_14

open scoped Matrix

namespace Lemma513

variable {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ) (x : Fin n → ℝ)

/-- The observation immediately preceding Lemma 5.13. Removing the integer
part of each multiplier leaves a cut with all multipliers strictly below one. -/
theorem half_open :
    x ∈ chvatalClosure (A.map (Int.castRingHom ℝ)) (fun i ↦ (b i : ℝ)) Finset.univ ↔
      x ∈ polyhedron_le_set (A.map (Int.castRingHom ℝ)) (fun i ↦ (b i : ℝ)) ∧
        ∀ u : Fin m → ℝ,
          (∀ i, 0 ≤ u i) → (∀ i, u i < 1) →
          (∀ j, ∃ z : ℤ, (u ᵥ* (A.map (Int.castRingHom ℝ))) j = (z : ℝ)) →
          (u ᵥ* (A.map (Int.castRingHom ℝ))) ⬝ᵥ x ≤
            ((⌊u ⬝ᵥ fun i ↦ (b i : ℝ)⌋ : ℤ) : ℝ) := by
  rw [mem_pure_integer_chvatalClosure_iff A b x]
  constructor
  · rintro ⟨hx, h⟩
    exact ⟨hx, fun u hu _ hi => h u hu hi⟩
  · rintro ⟨hx, h⟩
    refine ⟨hx, ?_⟩
    intro u hu hi
    apply fractionalPartCut_implies_multiplierCut A b hx hu
    exact h (fun i => Int.fract (u i)) (fun i => Int.fract_nonneg _)
      (fun i => Int.fract_lt_one _) (fractionalPartRowIntegral A hi)

/-- Lemma 5.13, including the endpoint 1 in the printed multiplier box. -/
theorem lemma_5_13 :
    x ∈ chvatalClosure (A.map (Int.castRingHom ℝ)) (fun i ↦ (b i : ℝ)) Finset.univ ↔
      x ∈ polyhedron_le_set (A.map (Int.castRingHom ℝ)) (fun i ↦ (b i : ℝ)) ∧
        ∀ u : Fin m → ℝ,
          (∀ i, 0 ≤ u i) → (∀ i, u i ≤ 1) →
          (∀ j, ∃ z : ℤ, (u ᵥ* (A.map (Int.castRingHom ℝ))) j = (z : ℝ)) →
          (u ᵥ* (A.map (Int.castRingHom ℝ))) ⬝ᵥ x ≤
            ((⌊u ⬝ᵥ fun i ↦ (b i : ℝ)⌋ : ℤ) : ℝ) := by
  constructor
  · intro h
    obtain ⟨hx, hall⟩ := (mem_pure_integer_chvatalClosure_iff A b x).mp h
    exact ⟨hx, fun u hu _ hi => hall u hu hi⟩
  · rintro ⟨hx, h⟩
    exact (half_open A b x).mpr ⟨hx, fun u hu hlt => h u hu (fun i => (hlt i).le)⟩

end Lemma513
