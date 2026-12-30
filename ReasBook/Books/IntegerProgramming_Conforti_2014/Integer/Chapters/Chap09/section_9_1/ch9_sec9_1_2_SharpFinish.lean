/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_SharpState

namespace FlatnessBits.SharpFinish
open Binary BitRoutine Columns SharpState FromReduction FlatnessGeometry
attribute [local irreducible] SharpAnswer.routine SharpInverse.inverse
variable {n : ℕ} (C : Shape n) (a : Fin n → ℚ) (V : ZMatrix n)

def routine (n : ℕ) := SharpAnswer.routine (shape n) (SharpInverse.inverse (load n)) (load n) center

theorem computed (hv : IsUnit V.det) :
    (routine n).Emits (state V C a) (encodeAnswer (solve C a (Checked.integerInverse V) V)) :=
  SharpAnswer.output _ _ _ _ C _ V a (read V C a)
    (SharpInverse.computed (loaded V C a) hv) (loaded V C a) (centered V C a)

theorem produced (h : Checked.admissible C V = true) :
    ∃ c : Cert (E C a), (routine n).Emits (state V C a) (encodeSharp c) := by
  have he : Checked.run C a V = some (encodeAnswer (solve C a (Checked.integerInverse V) V)) := by
    rw [Checked.run, if_pos h]
  obtain ⟨c,hc⟩ := (Checked.run_spec C a V he).1
  refine ⟨c,?_⟩
  rw [← hc]
  exact computed C a V ((Checked.admissible_iff C V).mp h).2.1

end FlatnessBits.SharpFinish
