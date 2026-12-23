/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Appendix.LogBox
import Mathlib.Analysis.MeanInequalities

/-!
# Problem 2.14 (Hock–Schittkowski 110)

The square of the full product is inside the summation on p. 645. This
objective is minimized at the upper corner of the box. A separate model
subtracts the geometric mean of the squared coordinates once. It matches
the reported starting value and has a global value close to the reported
minimum.
-/

noncomputable section

namespace SunYuan.TestFunctions

open Real

namespace LogBox

def printed (x : X 10) := ∑ i, (barrier (x i) - (∏ j, x j)^2)
def revised (x : X 10) := (∑ i, barrier (x i)) - (∏ j, x j)^(0.2 : ℝ)

theorem log_lower {x : ℝ} (hx : 0.001 ≤ x) : -1000 ≤ log x := by
  have hp : 0 < x := by linarith
  have h : x⁻¹ ≤ 1000 := by rw [inv_le_iff_one_le_mul₀ hp]; linarith
  linarith only [h,one_sub_inv_le_log_of_pos hp]

theorem log_diff {x y : ℝ} (hx : 0.001 ≤ x) (hxy : x ≤ y) :
    log y-log x ≤ 1000*(y-x) := by
  have hp : 0 < x := by linarith
  have he := log_le_log hp hxy
  linarith only [upper_log hp (hp.trans_le hxy),
    mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr he)]

theorem barrier_diff {x : ℝ} (hl : 2.001 ≤ x) (hu : x ≤ 9.999) :
    barrier 9.999 - barrier x ≤ 4000000*(9.999-x) := by
  have h₁ : 0.001 ≤ x-2 := by linarith
  have h₂ : x-2 ≤ 9.999-2 := by linarith
  have h₃ : (0.001:ℝ) ≤ 10-9.999 := by norm_num
  have h₄ : 10-9.999 ≤ 10-x := by linarith
  have ha : log (9.999-2)+log (x-2) ≤ 2000 := by
    linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 9.999-2),
      log_le_sub_one_of_pos (show 0 < x-2 by linarith),hu]
  have hb : -(log (10-x)+log (10-9.999)) ≤ 2000 := by
    linarith only [log_lower h₃, log_lower (h₃.trans h₄)]
  unfold barrier
  linarith only [log_diff h₁ h₂, log_diff h₃ h₄,
    mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr (log_le_log (by linarith) h₂)),
    mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr (log_le_log (by linarith) h₄))]

theorem prod_term {x : X 10} (hx : x ∈ box 10 2.001 9.999) (i : Fin 10) :
    4000000*(9.999-x i) ≤ ((9.999 : ℝ)^10)^2 - (∏ j, x j)^2 := by
  have hp (j) : 0 ≤ x j := le_trans (by norm_num) (hx j).1
  have hh : ∏ j, x j ≤ 9.999^9 * x i := by
    rw [← Finset.prod_erase_mul Finset.univ (fun j => x j) (Finset.mem_univ i)]
    apply mul_le_mul_of_nonneg_right _ (hp i)
    have hg := Finset.prod_le_prod (s := Finset.univ.erase i)
      (fun j _ => hp j) (fun j _ => (hx j).2)
    simpa [Finset.card_erase_of_mem] using hg
  have hg := pow_le_pow_left₀ (Finset.prod_nonneg (s := Finset.univ) (fun j _ => hp j)) hh 2
  linarith only [hg,(hx i).2,mul_nonneg (sub_nonneg.mpr (hx i).2) (hp i)]

theorem printed_global {x : X 10} (hx : x ∈ box 10 2.001 9.999) :
    printed (fill 10 9.999) ≤ printed x := by
  unfold printed
  refine Finset.sum_le_sum fun i _ => ?_
  simp only [fill_apply,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  linarith only [barrier_diff (hx i).1 (hx i).2,prod_term hx i]

theorem uniform (x : ℝ) : printed (fill 10 x) = 10 * (barrier x - (x^10)^2) := by
  simp [printed,mul_sub]

theorem revised_uniform {x : ℝ} (hp : 0 ≤ x) :
    revised (fill 10 x) = 10 * barrier x - x^2 := by
  have he : (x^10)^(0.2:ℝ) = x^2 := by
    rw [← rpow_natCast_mul hp]
    norm_num
  simp [revised,he]

theorem revised_lower {x : X 10} (hx : x ∈ box 10 2.001 9.999) :
    -45.77846970747 ≤ revised x := by
  have h (i) : -4.577846970747 ≤ barrier (x i) - 0.1*(x i)^2 := by
    rcases le_total (x i) 9 with h|h
    · linarith only [far (le_trans (by norm_num) (hx i).1) h]
    · linarith only [near h (hx i).2]
  have hg := geom_mean_le_arith_mean_weighted Finset.univ (fun _ : Fin 10 => 0.1)
    (fun i => x i^2) (by norm_num) (by norm_num) (fun i _ => sq_nonneg _)
  have hp : (∏ i, x i)^(0.2:ℝ) ≤ ∑ i, 0.1*x i^2 := by
    refine le_trans (le_of_eq ?_) hg
    rw [← finsetProd_rpow Finset.univ (fun i => x i) (fun i _ => le_trans (by norm_num) (hx i).1)]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← rpow_natCast_mul (le_trans (by norm_num) (hx i).1)]
    norm_num
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)
  rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hs
  unfold revised
  linarith only [hs,hp]

end LogBox

open LogBox

def p214 : Problem 10 :=
  ⟨printed, box 10 2.001 9.999, fill 10 9, fill 10 9.35025655⟩

def p214Revision : Problem 10 := { p214 with f := revised }

theorem p214_exact : fill 10 9.999 ∈ p214.feasible ∧
    IsMinOn p214.f p214.feasible (fill 10 9.999) :=
  ⟨fill_mem_box (by norm_num) le_rfl,fun _ h => printed_global h⟩

theorem p214_start : p214.f p214.start < -100000000000000000000 := by
  change printed (fill 10 9) < _
  rw [LogBox.uniform]
  norm_num [barrier]
  linarith only [pow_le_pow_left₀ (log_nonneg (by norm_num)) log7.2 2]

theorem p214_reported : p214.f (fill 10 9.999) < p214.f p214.reported := by
  change printed (fill 10 9.999) < printed (fill 10 9.35025655)
  rw [LogBox.uniform,LogBox.uniform]
  have hh := barrier_diff (x := 9.35025655) (by norm_num) (by norm_num)
  linarith only [hh]

theorem p214_start_revision :
    p214Revision.f p214.start ∈ Set.Icc (-43.13433691805) (-43.13433691802) := by
  change revised (fill 10 9) ∈ _
  rw [revised_uniform (by norm_num)]
  norm_num [barrier]
  constructor <;> linarith only [pow_le_pow_left₀ (log_nonneg (by norm_num)) log7.2 2,
    pow_le_pow_left₀ (by norm_num) log7.1 2]

theorem p214_reported_revision : -45.778469705 ≤ p214Revision.f p214.reported := by
  change _ ≤ revised (fill 10 9.35025655)
  rw [revised_uniform (by norm_num)]
  have h₁ := pow_le_pow_left₀ (by norm_num) logA₀.1 2
  have h₂ : 0.4311776863115 ^ 2 ≤ log 0.64974345 ^ 2 := by
    rw [← neg_sq (log _)]
    exact pow_le_pow_left₀ (by norm_num) (by linarith only [logB₀.2]) _
  unfold barrier
  norm_num at h₁ h₂ ⊢
  linarith only [h₁,h₂]

theorem p214_bracket : p214Revision.Bracket (-45.77846970747) (-45.77846970742) := by
  refine ⟨fun _ hx => revised_lower hx,fill 10 9.35026583307,
    fill_mem_box (by norm_num) (by norm_num),?_⟩
  change revised (fill 10 9.35026583307) ≤ _
  rw [revised_uniform (by norm_num)]
  have h₁ := pow_le_pow_left₀ (log_nonneg (by norm_num)) logA.2 2
  have h₂ : log 0.64973416693 ^ 2 ≤ 0.4311919736991 ^ 2 := by
    rw [← neg_sq]
    exact pow_le_pow_left₀ (by linarith only [logB.2]) (by linarith only [logB.1]) _
  unfold barrier
  norm_num at h₁ h₂ ⊢
  linarith only [h₁,h₂]

end SunYuan.TestFunctions
