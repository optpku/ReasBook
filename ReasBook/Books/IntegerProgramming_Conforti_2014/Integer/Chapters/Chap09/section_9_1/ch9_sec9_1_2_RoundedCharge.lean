/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_RoundedMachine

namespace FlatnessBits.Rounded
open Binary AxisCost Polynomial
attribute [local irreducible] machine

theorem tape_length (p : ℕ) (q : ℚ) :
    (tape p q).length ≤ 4 * (p + EncodingSize.rational q) + 3 := by
  rw [tape,List.length_append,SystemFrames.frame_length,List.length_replicate,rational_length]
  omega

theorem measured : ∃ f : Polynomial ℕ, ∀ (p : ℕ) (q : ℚ),
    ∃ t, Trace machine (tape p q) (rational (down p q)) t ∧
      (tape p q).length + t ≤ f.eval (p + EncodingSize.rational q) := by
  obtain ⟨a,ha⟩ := machine.polynomial
  refine ⟨(X + a).comp (4 * X + 3),?_⟩
  intro p q
  obtain ⟨t,ht,hb⟩ := exact_steps (machine_ok p q)
  refine ⟨t,ht,?_⟩
  rw [eval_comp]
  have he (l : ℕ) : (4 * X + 3 : Polynomial ℕ).eval l = 4 * l + 3 := by simp
  rw [he]
  apply le_trans _ (evalMono (X + a) (tape_length p q))
  rw [eval_add,eval_X,ha]
  exact Nat.add_le_add le_rfl hb

end FlatnessBits.Rounded
