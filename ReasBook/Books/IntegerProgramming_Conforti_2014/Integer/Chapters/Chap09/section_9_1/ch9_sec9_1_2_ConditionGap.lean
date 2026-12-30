/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_TwoColumnCheck

namespace FlatnessBits.ConditionGap
open Conforti96 RationalOrthogonal RationalAdjacent BasisConditions TwoColumnCheck
open scoped Matrix

theorem unit_change {n : ℕ} (B : RationalBasis n) (h : IsUnit (1 : Change n).det) :
    B.basisAfterUnimodular 1 h = B.basis := by
  ext j : 1
  rw [RationalBasis.basisAfterUnimodular_apply, RationalBasis.basis,
    EuclideanBasisOfMatrix.apply_eq_col, Matrix.map_one _ (by simp) (by simp), mul_one]

theorem stopped (B : RationalBasis 2) (h : round (coeff B 1 1 0) = 0)
    (ht : 3 * before B 1 0 ≤ 4 * after B 1 0)
    (hg : after B 1 0 < before B 1 0) :
    PrintedRun.run B = some (1, 0) ∧ FlatnessTransference.PrintedReduced B.basis ∧
      ¬ LegacyReduction.Reduced B.basis ∧ accepted B 1 = false := by
  have he := pass B h ht
  obtain ⟨V,s,hv,hr,_,hs,hf,_⟩ := PrintedRun.finished B
  rw [he] at hr
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj hr.symm)
  have hn : ¬ LegacyReduction.Reduced (B.basisAfterUnimodular 1 hv) := by
    intro ha
    have hm := (adjacent_iff B 1 hv).mpr ha.2
    simp only [adjacentOK, List.all_eq_true, decide_eq_true_eq] at hm
    exact (not_le.mpr hg) (hm 0 (by simp))
  have hc := Bool.eq_false_iff.mpr (fun hz => hn ((accepted_iff B 1 hv).mp hz))
  rw [unit_change B hv] at hn hs hf
  exact ⟨he,⟨hs,hf⟩,hn,hc⟩

def diagonal (x y : ℚ) (hx : x ≠ 0) (hy : y ≠ 0) : RationalBasis 2 :=
  ⟨!![x,0;0,y],by rw [isUnit_iff_ne_zero, Matrix.det_fin_two]; simp [hx, hy]⟩

theorem values (x y : ℚ) (hx : x ≠ 0) (hy : y ≠ 0) :
    let B := diagonal x y hx hy
    before B 1 0 = x ^ 2 ∧ after B 1 0 = y ^ 2 ∧ coeff B 1 1 0 = 0 := by
  let B := diagonal x y hx hy
  change before B 1 0 = x ^ 2 ∧ after B 1 0 = y ^ 2 ∧ coeff B 1 1 0 = 0
  rw [(norms B 1).1, (norms B 1).2, coeff, first]
  simp [columns, B, diagonal, ratio, Matrix.map_one, dotProduct, Fin.sum_univ_two, pow_two]

theorem family (x y : ℚ) (hx : x ≠ 0) (hy : y ≠ 0)
    (ht : 3 * x ^ 2 ≤ 4 * y ^ 2) (hg : y ^ 2 < x ^ 2) :
    let B := diagonal x y hx hy
    PrintedRun.run B = some (1, 0) ∧ FlatnessTransference.PrintedReduced B.basis ∧
      ¬ LegacyReduction.Reduced B.basis ∧ accepted B 1 = false := by
  obtain ⟨ha,hb,hc⟩ := values x y hx hy
  apply stopped
  · rw [hc, round_zero]
  · rwa [ha,hb]
  · rwa [ha,hb]

theorem concrete :
    let B := diagonal 10 9 (by norm_num) (by norm_num)
    PrintedRun.run B = some (1, 0) ∧ FlatnessTransference.PrintedReduced B.basis ∧
      ¬ LegacyReduction.Reduced B.basis ∧ accepted B 1 = false :=
  family 10 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

end FlatnessBits.ConditionGap
