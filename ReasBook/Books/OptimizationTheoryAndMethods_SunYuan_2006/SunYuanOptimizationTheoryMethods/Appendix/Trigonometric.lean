/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Appendix.Data
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Trigonometric test and helical valley, Problems 1.6–1.7

At (1,0,0) the positive branch as printed has a zero denominator.
We keep the literal domain separate and also give the two-branch
version with the same ratio on both sides of the vertical axis.
-/

noncomputable section

namespace SunYuan.TestFunctions

open Real

def p16 (n : ℕ) : Problem n :=
  unconstrained (fun x => ∑ i : Fin n,
    ((n : ℝ) + (i.val+1:ℝ) * (1 - cos (x i)) - sin (x i) -
      ∑ j : Fin n, cos (x j))^2) (fill n (1/(5*(n:ℝ)))) 0

theorem p16_start (n : ℕ) : (p16 n).f (p16 n).start =
    ∑ i : Fin n, (((n:ℝ) + (i.val+1:ℝ)) * (1-cos (1/(5*(n:ℝ)))) - sin (1/(5*(n:ℝ))))^2 := by
  simp only [p16,unconstrained,fill_apply,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul]
  refine Finset.sum_congr rfl fun _ _ => ?_
  ring

theorem p16_optimal (n : ℕ) : (p16 n).Optimal 0 := by
  refine Problem.optimal_of_lower _ (Set.mem_univ _) ?_ ?_
  · simp [p16, unconstrained]
  intro x _
  simp only [p16, unconstrained]
  exact Finset.sum_nonneg fun i _ => sq_nonneg _

def phasePrinted (x : X 3) : ℝ :=
  if 0 < x 0 then arctan (x 0 / x 1) else π + arctan (x 1 / x 0)

def phase (x : X 3) : ℝ :=
  if 0 < x 0 then arctan (x 1 / x 0) else π + arctan (x 1 / x 0)

def helix (angle : X 3 → ℝ) (x : X 3) : ℝ :=
  100 * ((x 2 - 10 * (angle x / (2*π)))^2 + (√(x 0^2 + x 1^2) - 1)^2) + x 2^2

def p17printed : Problem 3 :=
  ⟨helix phasePrinted, {x | (0 < x 0 ∧ x 1 ≠ 0) ∨ x 0 < 0}, !₂[-1,0,0], !₂[1,0,0]⟩

def p17 : Problem 3 :=
  ⟨helix phase, {x | x 0 ≠ 0}, p17printed.start, p17printed.reported⟩

theorem p17_printed_outside : p17printed.reported ∉ p17printed.feasible := by
  simp [p17printed]

theorem p17_printed_positive (x : X 3) (hx : x ∈ p17printed.feasible) :
    0 < p17printed.f x := by
  have hp : phasePrinted x ≠ 0 := by
    rw [phasePrinted]
    rcases hx with ⟨h,h'⟩|h
    · rw [if_pos h, Ne, arctan_eq_zero_iff]
      exact div_ne_zero h.ne' h'
    rw [if_neg h.not_gt]
    linarith [neg_pi_div_two_lt_arctan (x 1/x 0), pi_pos]
  change 0 < helix phasePrinted x
  unfold helix
  have hθ := div_ne_zero hp (show 2*π ≠ 0 by positivity)
  by_cases h : x 2 = 0
  · rw [h, zero_sub, neg_sq]
    have := sq_pos_of_ne_zero (mul_ne_zero (by norm_num : (10:ℝ) ≠ 0) hθ)
    positivity
  exact add_pos_of_nonneg_of_pos (by positivity) (sq_pos_of_ne_zero h)

theorem p17_optimal : p17.Optimal 0 := by
  refine p17.optimal_of_lower ?_ ?_ ?_
  · simp [p17,p17printed]
  · norm_num [p17,p17printed,helix,phase,Matrix.cons_val_two]
  intro x _
  change 0 ≤ helix phase x
  unfold helix
  positivity

theorem p17_start : p17.f p17.start = 2500 := by
  have h : π/(2*π) = 1/2 := by field_simp
  norm_num [p17,p17printed,helix,phase,Matrix.cons_val_two,h]

open Filter Topology

theorem p17_printed_inf : IsGLB (p17printed.f '' p17printed.feasible) 0 := by
  refine ⟨?_,?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    exact (p17_printed_positive x hx).le
  intro b hb
  let f : ℝ → ℝ := fun t =>
    100 * ((0 - 10 * (arctan t / (2*π)))^2 + (√(t^2+1) - 1)^2)
  have hc : Continuous f := by
    unfold f
    fun_prop
  have he : f 0 = 0 := by norm_num [f]
  have ht : Tendsto f (𝓝[>] 0) (𝓝 0) := by
    simpa only [he] using (hc.tendsto 0).mono_left
      (show 𝓝[>] (0:ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
  refine ge_of_tendsto ht ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hp : 0 < t := ht
  have hm : !₂[t,1,0] ∈ p17printed.feasible := Or.inl ⟨hp,one_ne_zero⟩
  have hh := hb (Set.mem_image_of_mem p17printed.f hm)
  simpa [p17printed,helix,phasePrinted,hp,Matrix.cons_val_two,f] using hh

theorem p17_printed_no_minimum {x : X 3} (hx : x ∈ p17printed.feasible) :
    ¬ IsMinOn p17printed.f p17printed.feasible x := by
  intro h
  apply (p17_printed_positive x hx).not_ge
  apply p17_printed_inf.2
  rintro _ ⟨y,hy,rfl⟩
  exact h hy

end SunYuan.TestFunctions
