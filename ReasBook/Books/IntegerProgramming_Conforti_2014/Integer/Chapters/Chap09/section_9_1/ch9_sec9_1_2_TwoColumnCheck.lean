/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_BasisConditions

namespace FlatnessBits.TwoColumnCheck
open Conforti96 RationalOrthogonal RationalAdjacent RationalSweep BasisConditions
open scoped Matrix
variable (B : RationalBasis 2) (U : Change 2)

theorem first : orth B U 0 = columns B U 0 := by
  simp [orth, table, RationalOrthogonal.residual, show Finset.Iio (0 : Fin 2) = ∅ by decide]

theorem second : orth B U 1 =
    columns B U 1 - coeff B U 1 0 • orth B U 0 := by
  have e : Finset.Iio (1 : Fin 2) = {0} := by decide
  have g : table (columns B U) 1 0 = orth B U 0 := by
    rw [first]
    simp [table, RationalOrthogonal.residual, show Finset.Iio (0 : Fin 2) = ∅ by decide]
  change table (columns B U) (1 + 1) 1 = _
  rw [table]
  simp only [show 1 < 2 by decide, ↓reduceDIte, show (⟨1, by decide⟩ : Fin 2) = 1 from rfl,
    Function.update_self, RationalOrthogonal.residual, e, Finset.sum_singleton, g, coeff]

theorem norms :
    before B U 0 = columns B U 0 ⬝ᵥ columns B U 0 ∧
    after B U 0 = columns B U 1 ⬝ᵥ columns B U 1 := by
  change orth B U 0 ⬝ᵥ orth B U 0 = _ ∧ probe B U 1 0 ⬝ᵥ probe B U 1 0 = _
  rw [probe, second, sub_add_cancel, first]
  exact ⟨rfl,rfl⟩

theorem unchanged (h : round (coeff B 1 1 0) = 0) : sweep B 1 2 = 1 := by
  change shear B 1 1 0 = 1
  rw [shear, h]
  simp [Matrix.transvection]

theorem pass (h : round (coeff B 1 1 0) = 0)
    (ht : 3 * before B 1 0 ≤ 4 * after B 1 0) :
    PrintedRun.run B = some (1, 0) := by
  have hp : pick B 1 = none := by
    rw [pick, scan_none]
    intro i _
    have h0 : i = 0 := by omega
    subst i
    exact decide_eq_false (not_lt.mpr ht)
  have hl : 0 < PrintedRun.limit B := by unfold PrintedRun.limit; omega
  obtain ⟨l,he⟩ := Nat.exists_eq_succ_of_ne_zero hl.ne'
  rw [PrintedRun.run, he, PrintedRun.loop]
  simp only [unchanged B h, hp]

end FlatnessBits.TwoColumnCheck
