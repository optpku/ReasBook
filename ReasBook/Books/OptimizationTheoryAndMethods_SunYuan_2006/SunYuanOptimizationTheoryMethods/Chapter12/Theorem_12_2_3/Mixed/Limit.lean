/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter12.Theorem_12_2_3.Limit
import SunYuanOptimizationTheoryMethods.Chapter12.Theorem_12_2_3.Mixed.Stage
import ReasLib.Analysis.Calculus.Gradient.ContDiff
import ReasLib.Optimization.LineSearch.VanishingDirections

/-! # Passing mixed linearized constraints and penalty estimates to limits -/

open Filter Matrix
open scoped Topology RealInnerProductSpace

noncomputable section

namespace MixedWilsonHanPowell

variable {n m : ℕ}

local notation "X" => EuclideanSpace ℝ (Fin n)
local notation "Y" => EuclideanSpace ℝ (Fin m)
local notation "H" => Matrix (Fin n) (Fin n) ℝ

variable {p : StandardPenaltyProblem n m}

def cost (p : StandardPenaltyProblem n m) (σ : ℝ) (x : X) : ℝ := σ * (c⁽-⁾[p] x).l1Norm

theorem cost_continuous (hc : ∀ i, ContDiff ℝ 1 (p.constraint i)) (σ : ℝ) :
    Continuous (cost p σ) := by
  unfold cost
  simp_rw [EuclideanSpace.l1Norm_eq_sum_abs]
  apply continuous_const.mul
  refine continuous_finsetSum _ fun i _ => ?_
  by_cases hi : i.val < p.eqCount
  · simpa [StandardPenaltyProblem.constraintViolation, hi] using (hc i).continuous.abs
  · simpa [StandardPenaltyProblem.constraintViolation, hi] using
      ((hc i).continuous.min (continuous_const (y := (0:ℝ)))).abs

theorem merit_continuous (hf : ContDiff ℝ 1 p.objective)
    (hc : ∀ i, ContDiff ℝ 1 (p.constraint i)) (σ : ℝ) :
    Continuous (p.l1ExactPenalty σ) := by
  rw [funext (p.l1ExactPenalty_apply σ)]
  simp_rw [← EuclideanSpace.l1Norm_eq]
  exact hf.continuous.add (cost_continuous hc σ)

theorem A_continuous (hc : ∀ i, ContDiff ℝ 1 (p.constraint i)) :
    Continuous (A p) := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  have h : Continuous (gradient (p.constraint j)) :=
    continuous_iff_continuousAt.mpr fun x => (hc j).contDiffAt.continuousAt_gradient one_ne_zero
  exact (PiLp.continuous_apply 2 (fun _ : Fin n => ℝ) i).comp h

theorem model_tendsto (hc : ∀ i, ContDiff ℝ 1 (p.constraint i))
    {x d : ℕ → X} {a v : X} (hx : Tendsto x atTop (𝓝 a)) (hd : Tendsto d atTop (𝓝 v)) :
    Tendsto (fun j => model p (x j) (d j)) atTop (𝓝 (model p a v)) := by
  have hmap : Continuous p.constraintMap :=
    (PiLp.continuous_toLp 2 (fun _ : Fin m => ℝ)).comp (continuous_pi fun i => (hc i).continuous)
  exact (hmap.continuousAt.tendsto.comp hx).add
    (WilsonHanPowellMethod.tendstoAction
      ((A_continuous hc).matrix_transpose.continuousAt.tendsto.comp hx) hd)

theorem coord_limit {u : ℕ → Y} {b : Y} (hu : Tendsto u atTop (𝓝 b)) (i : Fin m) :
    Tendsto (fun k => u k i) atTop (𝓝 (b i)) :=
  (PiLp.continuous_apply 2 (fun _ : Fin m => ℝ) i).continuousAt.tendsto.comp hu

theorem feasible_limit {u : ℕ → Y} {b : Y} (hu : Tendsto u atTop (𝓝 b))
    (h : ∀ k, u k ∈ p.feasibleConstraintSet) : b ∈ p.feasibleConstraintSet := by
  rw [p.mem_feasibleConstraintSet_iff]
  constructor
  · intro i hi
    exact tendsto_nhds_unique (coord_limit hu i) (tendsto_const_nhds.congr'
      (Eventually.of_forall fun k => ((p.mem_feasibleConstraintSet_iff _).mp (h k) |>.1 i hi).symm))
  · intro i hi
    exact ge_of_tendsto' (coord_limit hu i)
      (fun k => (p.mem_feasibleConstraintSet_iff _).mp (h k) |>.2 i hi)

theorem slope_bound (hf : ContDiff ℝ 1 p.objective)
    (hc : ∀ i, ContDiff ℝ 1 (p.constraint i)) {σ : ℝ} (hσ : 0 ≤ σ)
    (x d : X) (hd : model p x d ∈ p.feasibleConstraintSet) :
    ∃ s, HasDerivWithinAt (fun t : ℝ => p.l1ExactPenalty σ (x+t • d)) s (Set.Ici 0) 0 ∧
      s ≤ ⟪gradient p.objective x,d⟫ - cost p σ x := by
  have hline (i : Fin m) : HasLineDerivAt ℝ (p.constraint i)
      ((A p x).transpose.toEuclideanLin d i) x d := by
    have he : (A p x).transpose.toEuclideanLin d i = ⟪gradient (p.constraint i) x,d⟫ := by
      rw [real_inner_comm, EuclideanSpace.inner_eq_star_dotProduct]
      simp [toEuclideanLin, toLpLin_apply, A, constraintGradientMatrix, mulVec, dotProduct]
    rw [he]
    exact ((hc i).differentiable one_ne_zero x).hasGradientAt.hasLineDerivAt d
  obtain ⟨hu,hl⟩ := constraintViolationL1_hasOneSidedDerivAt_and_le_of_linearizedFeasible
    p x d (A p x) hline hd
  have hgrad := (hf.differentiable one_ne_zero x).hasDerivAt_line_inner_gradient p.objective x d
  unfold HasOneSidedDirectionalDerivAt at hu
  refine ⟨_, hgrad.hasDerivWithinAt.fun_add (hu.const_mul σ), ?_⟩
  unfold cost
  linarith only [mul_le_mul_of_nonneg_left hl hσ]

end MixedWilsonHanPowell
