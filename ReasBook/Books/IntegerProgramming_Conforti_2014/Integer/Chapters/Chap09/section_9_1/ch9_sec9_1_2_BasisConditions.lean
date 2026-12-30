/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_ChapterNineCost

namespace FlatnessBits.BasisConditions
open Conforti96 RationalOrthogonal RationalAdjacent InnerProductSpace
open scoped Matrix
variable {n : ℕ} (B : RationalBasis n) (U : Change n)

def before (i : Fin (n - 1)) : ℚ :=
  let v := orth B U (left n i)
  v ⬝ᵥ v

def after (i : Fin (n - 1)) : ℚ :=
  let v := probe B U (right n i) (left n i)
  v ⬝ᵥ v

def sizeOK : Bool :=
  (List.finRange n).all fun j => (List.finRange n).all fun k =>
    if k < j then decide (-(1/2 : ℚ) ≤ coeff B U j k) && decide (coeff B U j k ≤ 1/2)
    else true

def adjacentOK : Bool :=
  (List.finRange (n - 1)).all fun i => decide (before B U i ≤ after B U i)

def accepted : Bool := sizeOK B U && adjacentOK B U

variable (hu : IsUnit U.det)
include hu

theorem size_iff :
    sizeOK B U = true ↔ basis_reduction_condition_i (B.basisAfterUnimodular U hu) := by
  simp only [sizeOK, List.all_eq_true, List.mem_finRange, forall_const,
    Bool.and_eq_true, ite_eq_right_iff, decide_eq_true_eq]
  have c : (1 : ℝ) / 2 = ((1 / 2 : ℚ) : ℝ) := by norm_num
  constructor
  · intro h j k hkj
    rw [← coeff_real B U hu, abs_le, c, ← Rat.cast_neg, Rat.cast_le, Rat.cast_le]
    exact h j k hkj
  · intro h j k hkj
    have hh := h hkj
    rw [← coeff_real B U hu, abs_le, c, ← Rat.cast_neg, Rat.cast_le, Rat.cast_le] at hh
    exact hh

theorem adjacent_iff :
    adjacentOK B U = true ↔ LegacyReduction.conditionII (B.basisAfterUnimodular U hu) := by
  simp only [adjacentOK, List.all_eq_true, List.mem_finRange, forall_const,
    decide_eq_true_eq, LegacyReduction.conditionII]
  apply forall_congr'
  intro i
  have hc : before B U i ≤ after B U i ↔
      (before B U i : ℝ) ≤ (after B U i : ℝ) := by norm_cast
  rw [hc]
  simp only [before, after, squared, probe, map_add, scaled, orth_real B U hu,
    coeff_real B U hu, sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
  rfl

theorem accepted_iff :
    accepted B U = true ↔ LegacyReduction.Reduced (B.basisAfterUnimodular U hu) := by
  rw [accepted, Bool.and_eq_true, size_iff B U hu, adjacent_iff B U hu]
  rfl

theorem discrepancy :
    Stable (B.basisAfterUnimodular U hu) ∧
      ¬ LegacyReduction.conditionII (B.basisAfterUnimodular U hu) ↔
    (∀ i, 3 * before B U i ≤ 4 * after B U i) ∧
      ∃ i, after B U i < before B U i := by
  rw [← RationalAdjacent.stable B U hu, ← adjacent_iff B U hu, pick, scan_none]
  simp [bad, before, after, adjacentOK]

end FlatnessBits.BasisConditions
