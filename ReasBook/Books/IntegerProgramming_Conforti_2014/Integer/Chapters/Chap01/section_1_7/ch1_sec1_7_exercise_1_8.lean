/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import Mathlib
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap01.section_1_2.ch1_sec1_2_2_definition_1_9

open scoped Matrix

/-- Exercise 1.8. No linear inequality valid on S cuts off a midpoint of
two members, even without assuming optimality or nonmembership. -/
theorem exercise_1_8 {n p : ℕ} {S : Set (MixedRealPoint n p)}
    {a b : MixedRealPoint n p} (ha : a ∈ S) (hb : b ∈ S)
    (α : Fin n → ℝ) (γ : Fin p → ℝ) (β : ℝ) :
    ¬ isCuttingPlaneAt S ((1/2:ℝ) • a + (1/2:ℝ) • b) α γ β := by
  intro h
  have valid (z : MixedRealPoint n p) (hz : z ∈ S) : α ⬝ᵥ z.1 + γ ⬝ᵥ z.2 ≤ β := by
    have hh : (Fin.append α γ) ⬝ᵥ (Fin.appendEquiv n p z) ≤ β :=
      h.valid (Set.mem_image_of_mem _ hz)
    simpa [Fin.appendEquiv, dotProduct, Fin.sum_univ_add] using hh
  have hv := h.cutsOff
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    dotProduct_add, dotProduct_smul, smul_eq_mul] at hv
  linarith [valid a ha, valid b hb]
