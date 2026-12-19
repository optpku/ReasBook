/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap04.Theorem_4_2_3.ProfileLanding
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Convergence of every fixed number of steps after landing
-/

noncomputable section

namespace AcceleratedCubic.Excursion

set_option exponentiation.threshold 16000

namespace Profile

open scoped Gradient RealInnerProductSpace Topology
open CubicComparison Filter

theorem grad_continuous : Continuous grad :=
  continuous_iff_continuousAt.mpr fun p => (grad_rate p).continuousAt

theorem cont_force (u : Plane) : Continuous (fun p => force (hessian object p) 1 u) := by
  have hh : Continuous (hessian object) := by
    rw [hessian_eq]
    have hc₁ : Continuous (fun p => row (jet p).xx (jet p).xy) :=
      (cont_xx.smul continuous_const).add (cont_xy.smul continuous_const)
    have hc₂ : Continuous (fun p => row (jet p).xy (jet p).yy) :=
      (cont_xy.smul continuous_const).add (cont_yy.smul continuous_const)
    exact ((ContinuousLinearMap.smulRightL ℝ Plane Plane).continuous.comp hc₁ |>.clm_apply
      continuous_const).add (((ContinuousLinearMap.smulRightL ℝ Plane Plane).continuous.comp
        hc₂).clm_apply continuous_const)
  exact (hh.clm_apply continuous_const).add continuous_const

theorem positive (p u : Plane) : 0 ≤ ⟪hessian object p u,u⟫ :=
  (convexOn_iff_hessian_quadratic_form_nonneg isOpen_univ convex_univ
    regular.contDiffOn).mp convex _ (Set.mem_univ _) _

namespace Landing

variable {l : ℕ → Landing}

structure Approximates (l : ℕ → Landing) : Prop where
  time : Tendsto (fun n => (l n).J⁻¹) atTop (𝓝 0)
  origin : Tendsto (fun n => (l n).c) atTop (𝓝 1)
  slope : Tendsto (fun n => (l n).η) atTop (𝓝 0)
  initial : Tendsto (fun n => (l n).U 0) atTop (𝓝 0)

theorem Approximates.scale (a : Approximates l) (i : ℕ) :
    Tendsto (fun n => ratio (l n).J⁻¹ i) atTop (𝓝 3) := by
  simpa [ratio] using (a.time.const_mul (i:ℝ)).const_add 3

theorem Approximates.alpha_one (a : Approximates l) (i : ℕ) :
    Tendsto (fun n => alpha (l n).J⁻¹ i) atTop (𝓝 1) := by
  simpa [alpha,Pi.div_def] using (tendsto_const_nhds (x:=(3:ℝ))).div (a.scale (i+3)) (by norm_num)

theorem Approximates.beta_limit (a : Approximates l) (i : ℕ) :
    Tendsto (fun n => beta (l n).J⁻¹ i) atTop (𝓝 1.5) := by
  have he := ((a.scale (i+1)).mul (a.scale (i+2))).div_const 6
  rw [show (3:ℝ)*3/6=1.5 by norm_num] at he
  exact he

theorem Approximates.volume_limit (a : Approximates l) (i : ℕ) :
    Tendsto (fun n => volume (l n).J⁻¹ i) atTop (𝓝 27) := by
  have he := ((a.scale i).mul (a.scale (i+1))).mul (a.scale (i+2))
  rw [show (3:ℝ)*3*3=27 by norm_num] at he
  exact he

theorem Approximates.tilted (a : Approximates l) {p : ℕ → Plane} {z : Plane}
    (hp : Tendsto p atTop (𝓝 z)) :
    Tendsto (fun n => grad (p n) + (l n).η • axial) atTop (𝓝 (grad z)) := by
  simpa only [zero_smul,add_zero,Function.comp_def] using
    (grad_continuous.continuousAt.tendsto.comp hp).add (a.slope.smul_const axial)

theorem Approximates.trajectory (a : Approximates l) (i : ℕ) :
    Tendsto (fun n => (l n).P i) atTop (𝓝 (point (run i))) ∧
    Tendsto (fun n => (l n).U i) atTop (𝓝 (momentum (run i))) := by
  induction i with
  | zero =>
    refine ⟨tendsto_nhds_of_eventually_eq (Eventually.of_forall fun n => (l n).landed),?_⟩
    rw [show momentum (run 0) = 0 from two rfl rfl]
    exact a.initial
  | succ i ih =>
    obtain ⟨hp,hu⟩ := ih
    have hy : Tendsto (fun n => (l n).Y i) atTop (𝓝 (sample (run i))) := by
      have hv := continuous_inverseRadial.continuousAt.tendsto.comp hu
      have he := hp.add ((a.alpha_one i).smul
        ((hv.sub (a.origin.smul_const axial)).sub (a.time.smul hp)))
      simp only [one_smul,zero_smul,sub_zero,Function.comp_def,← add_sub_assoc] at he
      simpa only [sample_eq,← add_sub_assoc,sample] using he
    let u := sample (run i) - point (successor (run i))
    have hu' : force (hessian object (sample (run i))) 1 u = grad (sample (run i)) := by
      unfold u
      rw [point_next]
      exact choose_force _
    have hs : Tendsto (fun n => (l n).Y i-(l n).P (i+1)) atTop (𝓝 u) := by
      refine tendsto_of_residual (A:=fun n => hessian object ((l n).Y i))
        (Eventually.of_forall fun n => positive _) (ρ:=1) zero_lt_one ?_
      have hf := (cont_force u).continuousAt.tendsto.comp hy
      have he := (a.tilted hy).sub hf
      simp only [Function.comp_def,hu',sub_self] at he
      simpa only [newton] using he
    have hp' : Tendsto (fun n => (l n).P (i+1)) atTop (𝓝 (point (successor (run i)))) := by
      simpa only [u,sub_sub_cancel] using hy.sub hs
    refine ⟨hp',?_⟩
    rw [run,momentum_next]
    simpa only [dual_eq] using hu.sub ((a.beta_limit i).smul (a.tilted hp'))

end Landing

end Profile

end AcceleratedCubic.Excursion
