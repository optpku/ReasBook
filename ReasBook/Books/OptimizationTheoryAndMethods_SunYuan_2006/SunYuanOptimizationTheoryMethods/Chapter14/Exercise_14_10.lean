/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter14.Exercise_14_10.Prefix
import ReasLib.Analysis.Convergence.TwoSidedGeometric

/-!
# Sun and Yuan, Exercise 14.10

The book leaves the initial multiplier free. We give explicit initial
multipliers and solve every trust-region subproblem, with zero stopping
tolerance. The run has infinitely many accepted steps. Its R-rate lies
in `[1/2, 1-ε/64]`. Rejected trials are included in the rate.
-/

noncomputable section

namespace SunYuan1410

def orbit (b h : ℝ) : ℕ → Phase
  | 0 => initialPhase h ((2*h)^2+h)
  | i+1 => (orbit b h i).next b

def records (b h : ℝ) : ℕ → Stage
  | 0 => start h ((2*h)^2)
  | 1 => edge b h ((2*h)^2+h)
  | i+2 => (orbit b h i).stage b

theorem run_linear {b h : ℝ} (hb : 0 < b) (hs : b ≤ 1/64)
    (hh : 0 < h) (ht : h ≤ 1/512) :
    ∃ run : Exercise1410Run (2*b) (2*h),
      run.toMethod.epsilon = 0 ∧
      run.toMethod.initialMultiplier = pt (1/h) 0 ∧
      (∀ k, 1 ≤ k → run.toMethod.continuesAt k) ∧
      rLinearConvergenceTo (fun k => run.toMethod (k+1)) (0 : V) ∧
      ¬ rSuperlinearConvergenceTo (fun k => run.toMethod (k+1)) (0 : V) ∧
      1/2 ≤ rRate 1 (fun k => run.toMethod (k+1)) (0 : V) ∧
      rRate 1 (fun k => run.toMethod (k+1)) (0 : V) ≤ 1-b/32 := by
  have hδ : (2*h)^2 ≤ h/4 := by nlinarith [mul_le_mul_of_nonneg_left ht hh.le]
  have hlo : h ≤ (2*h)^2+h := le_add_of_nonneg_left (sq_nonneg _)
  have hu : (2*h)^2+h ≤ 5*h/4 := by linarith
  have hv (i : ℕ) : (orbit b h i).Valid b := by
    induction i with
    | zero => exact initial_valid hb hs hh ht hlo hu
    | succ i ih => exact ih.next_valid hb hs
  have hc (i : ℕ) : Step b (records b h i) (records b h (i+1)) := by
    match i with
    | 0 => exact start_step hb hs hh ht (sq_nonneg _) hδ
    | 1 => exact edge_step hb hs hh ht hlo hu
    | i+2 => exact (hv i).step hb hs
  have hr : (records b h 0).r = exercise1410InitialRadius (2*h) := by
    change h = 1/2*(2*h)
    ring
  obtain ⟨run, he, hw, hx, -, hn⟩ := run_of_steps _ hc rfl hr
  refine ⟨run, he, hw, hn, ?_⟩
  let a (i : ℕ) := (orbit b h i).y
  have ha : 0 < a 0 := (hv 0).pos.trans_le (hv 0).radius
  have hx' (i : ℕ) : a i ≤ ‖run.toMethod (2+i+1) - (0 : V)‖ ∧
      ‖run.toMethod (2+i+1) - (0 : V)‖ ≤ 2 * a i := by
    rw [hx, sub_zero, Nat.add_comm 2 i]
    exact (hv i).point_norm hb hs
  have hl (i : ℕ) : 1/2*a i ≤ a (i+1) := by
    rw [one_div, inv_mul_eq_div]
    exact ((hv i).next_bounds hb hs).1
  have hq (i : ℕ) : a (i+2) ≤ (1-b/16)*a i := (hv i).every_two hb hs
  have H := RRate.linear_of_two_step (x := fun k => run.toMethod (k+1)) (p := (0 : V))
    (N := 2) (a := a) (K := 2) (r := 1/2) (q := 1-b/16) ha
    (by norm_num) (by norm_num) (by linarith) (by linarith) hx' hl hq
  rwa [show (1+(1-b/16))/2 = 1-b/32 by ring] at H

end SunYuan1410

open SunYuan1410

/-- The linear run for all small positive parameters. Both the actual initial
multiplier and the continuation condition are part of the conclusion. -/
theorem exercise1410_liveRun {ε δ : ℝ}
    (hε : 0 < ε) (hδ : 0 < δ) (he : ε ≤ 1/32) (hd : δ ≤ 1/256) :
    ∃ run : Exercise1410Run ε δ,
      run.toMethod.epsilon = 0 ∧
      run.toMethod.initialMultiplier = !₂[2/δ, 0] ∧
      (∀ k, 1 ≤ k → run.toMethod.continuesAt k) ∧
      rLinearConvergenceTo (fun k => run.toMethod (k+1)) (0 : V) ∧
      ¬ rSuperlinearConvergenceTo (fun k => run.toMethod (k+1)) (0 : V) ∧
      1/2 ≤ rRate 1 (fun k => run.toMethod (k+1)) (0 : V) ∧
      rRate 1 (fun k => run.toMethod (k+1)) (0 : V) ≤ 1-ε/64 := by
  have H := run_linear (b := ε/2) (h := δ/2)
    (by linarith) (by linarith) (by linarith) (by linarith)
  rw [show 2*(ε/2) = ε by ring, show 2*(δ/2) = δ by ring,
    show 1/(δ/2) = 2/δ by field_simp, show 1-ε/2/32 = 1-ε/64 by ring] at H
  exact H

/-- The small-parameter existence statement follows from the infinite run. -/
theorem exercise1410_exists_smallParameterRun :
    ∃ eps0 delta0 : ℝ, 0 < min eps0 delta0 ∧
      ∀ {eps delta : ℝ}, 0 < eps → 0 < delta → eps < eps0 → delta < delta0 →
        ∃ run : Exercise1410Run eps delta,
          rLinearConvergenceTo (fun k : ℕ ↦ run.toMethod (k + 1)) (0 : V) ∧
            ¬ rSuperlinearConvergenceTo (fun k : ℕ ↦ run.toMethod (k + 1)) (0 : V) := by
  refine ⟨1/32, 1/256, by norm_num, ?_⟩
  intro eps delta hε hδ he hd
  obtain ⟨run, -, -, -, hl, hn, -⟩ := exercise1410_liveRun hε hδ he.le hd.le
  exact ⟨run, hl, hn⟩

#print axioms exercise1410_liveRun
#print axioms exercise1410_exists_smallParameterRun
