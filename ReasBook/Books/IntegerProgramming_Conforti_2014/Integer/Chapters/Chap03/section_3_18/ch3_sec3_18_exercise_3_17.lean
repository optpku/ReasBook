/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap03.section_3_8.ch3_sec3_8_corollary_3_23

open scoped Matrix

namespace Exercise317

variable {m p n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (d : Fin p → ℝ) (c : Fin n → ℝ) (δ : ℝ)

/-- Evaluation of a mixed row certificate needs no global feasibility assumption.
The sign of the equality multiplier v is unrestricted. -/
theorem evaluate (u : Fin m → ℝ) (v : Fin p → ℝ)
    (hrow : u ᵥ* A + v ᵥ* C = c) (hrhs : u ⬝ᵥ b + v ⬝ᵥ d ≤ δ) (hu : 0 ≤ u)
    (x : Fin n → ℝ) (hx : A *ᵥ x ≤ b) (he : C *ᵥ x = d) : c ⬝ᵥ x ≤ δ := by
  rw [← hrow,add_dotProduct,← Matrix.dotProduct_mulVec,← Matrix.dotProduct_mulVec,he]
  exact (add_le_add_left (dotProduct_le_dotProduct_of_nonneg_left hx hu) _).trans hrhs

/-- Exercise 3.17 / Corollary 3.23, directly in the variables of the system. -/
theorem valid_iff (hP : ∃ x, A *ᵥ x ≤ b ∧ C *ᵥ x = d) :
    (∀ x, A *ᵥ x ≤ b → C *ᵥ x = d → c ⬝ᵥ x ≤ δ) ↔
    ∃ u : Fin m → ℝ, ∃ v : Fin p → ℝ,
      u ᵥ* A + v ᵥ* C = c ∧ u ⬝ᵥ b + v ⬝ᵥ d ≤ δ ∧ 0 ≤ u := by
  constructor
  · intro h
    obtain ⟨u,v,hu,hrow,hrhs⟩ :=
      (valid_inequality_iff_exists_mixed_row_multiplier A b C d c δ hP).mp
        (fun x hx => h x hx.1 hx.2)
    exact ⟨u,v,hrow,hrhs,hu⟩
  · rintro ⟨u,v,hrow,hrhs,hu⟩
    exact evaluate A b C d c δ u v hrow hrhs hu

end Exercise317
