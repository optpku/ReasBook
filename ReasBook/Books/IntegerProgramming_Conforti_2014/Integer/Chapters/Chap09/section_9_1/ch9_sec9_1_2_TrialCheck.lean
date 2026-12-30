/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_TrialInner
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_TrialOuter

namespace FlatnessBits.TrialCheck
open Binary BitRoutine FlatnessGeometry
open RowBounded (both and_bits)
attribute [local irreducible] TrialInner.routine TrialOuter.routine RowBounded.routine
variable {m n : ℕ} (C : Matrix (Fin n) (Fin n) ℚ) (a : Fin n → ℚ)

def test := both (both (both (TrialBits.bit (decide (C.det ≠ 0)))
  (TrialInner.routine (innerMatrix C) a)) (RowBounded.routine n)) (TrialOuter.routine C a)

theorem checked (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) :
    (test C a).Emits (system A b) [ExactRounding.check A b C a] :=
  and_bits (and_bits (and_bits (TrialBits.value _ _) (TrialInner.emitted (innerMatrix C) a A b))
    (RowBounded.tested A b)) (TrialOuter.emitted C a A b)

end FlatnessBits.TrialCheck
