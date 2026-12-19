/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter12.Theorem_12_2_3.Estimate
import ReasLib.Optimization.LineSearch.ApproximateMinimum
import ReasLib.Analysis.InnerProductSpace.QuadraticActionBounds

open Filter Matrix
open scoped Topology RealInnerProductSpace

noncomputable section

namespace WilsonHanPowellMethod

variable {n m : ℕ} {p : EqualityConstrainedProblem n m} {A : WilsonHanPowellMethod n m}

local notation "X" => EuclideanSpace ℝ (Fin n)
local notation "Y" => EuclideanSpace ℝ (Fin m)

lemma zero_of_cluster (h : A.IsFor p) (hf : ContDiff ℝ 1 p.objective)
    (hc : ∀ i : Fin m, ContDiff ℝ 1 (p.constraint i))
    (hlive : ∀ j : ℕ, 1 ≤ j → ¬ A.terminatedAt j)
    {φ : ℕ → ℕ} {a v : X} {μ : ℝ} (hm : 0 < μ)
    (hφ : StrictMono φ)
    (hx : Tendsto (fun k => A.iterate (φ k + 1)) atTop (𝓝 a))
    (hd : Tendsto (fun k => A.direction (φ k + 1)) atTop (𝓝 v))
    (hstage : ∀ k : ℕ, 1 ≤ k →
      let x := A.iterate k
      let d := A.direction k
      p.constraintVector x + (p.constraintGradientMatrix x).transpose.toEuclideanLin d = 0 ∧
      ⟪gradient p.objective x, d⟫ - A.sigma * ∑ i, |p.constraint i x| ≤ -(μ * ‖d‖^2)) :
    v = 0 := by
  have hmin := ApproximateLineSearch.isMinOn_of_cluster
    (x := fun i => A.iterate (i+1)) (d := fun i => A.direction (i+1))
    (lineMerit_continuous hf hc A.sigma) A.lineSearchError_summable A.delta_pos.le
    (lineMerit_step h hlive) hφ.tendsto_atTop hx hd
  have htr : Continuous (fun y => (p.constraintGradientMatrix y).transpose) :=
    (whp_constraintGradientMatrix_continuous p hc).matrix_transpose
  have hcv : Continuous p.constraintVector :=
    (PiLp.continuous_toLp 2 (fun _ : Fin m => ℝ)).comp (continuous_pi fun i => (hc i).continuous)
  have hfeas : p.constraintVector a + (p.constraintGradientMatrix a).transpose.toEuclideanLin v = 0 := by
    have hlim := (hcv.continuousAt.tendsto.comp hx).add
      (tendstoAction (htr.continuousAt.tendsto.comp hx) hd)
    apply tendsto_nhds_unique hlim
    exact tendsto_const_nhds.congr' (Eventually.of_forall fun i =>
      (hstage (φ i+1) (by omega)).1.symm)
  have hnon := ApproximateLineSearch.nonneg_right_deriv A.delta_pos hmin
    (lineMerit_right_deriv hf hc A.sigma a v hfeas)
  have hpen : Continuous (fun x => A.sigma * ∑ i, |p.constraint i x|) :=
    continuous_const.mul (continuous_finsetSum _ (fun i _ => (hc i).continuous.abs))
  have hleft := (((objectiveGradient_continuous p hf).continuousAt.tendsto.comp hx).inner
    (𝕜 := ℝ) hd).sub (hpen.continuousAt.tendsto.comp hx)
  have hright := ((hd.norm.pow 2).const_mul μ).neg
  have hlim := le_of_tendsto_of_tendsto' hleft hright
    (fun i => (hstage (φ i+1) (by omega)).2)
  by_contra hv
  have hpos : 0 < μ * ‖v‖^2 := mul_pos hm (pow_pos (norm_pos_iff.mpr hv) _)
  exact (not_lt_of_ge (hnon.trans hlim)) (neg_neg_of_pos hpos)

set_option maxHeartbeats 480000 in
lemma kkt_of_joint_cluster (h : A.IsFor p) (hf : ContDiff ℝ 1 p.objective)
    (hc : ∀ i : Fin m, ContDiff ℝ 1 (p.constraint i))
    (hB : A.HasUniformHessianBounds)
    (lam : ℕ → Y) (hlam : A.IsBoundedSearchMultiplierSequence lam)
    (hlive : ∀ j : ℕ, 1 ≤ j → ¬ A.terminatedAt j)
    {φ : ℕ → ℕ} {a : X} {b : Y} (hφ : StrictMono φ)
    (hx : Tendsto (fun k => A.iterate (φ k + 1)) atTop (𝓝 a))
    (hb : Tendsto (fun k => lam (φ k + 1)) atTop (𝓝 b)) :
    p.IsKKTPoint a b := by
  obtain ⟨μ,M,hm,_,hstage⟩ := descent_and_bounds h hB lam hlam hlive
  let v (k : ℕ) := A.direction (φ k + 1)
  let r (k : ℕ) := stationarityDefect p (A.iterate (φ k + 1)) (lam (φ k + 1))
  let R := stationarityDefect p a b
  have hr : Tendsto r atTop (𝓝 R) := by
    have hmul := tendstoAction ((whp_constraintGradientMatrix_continuous p hc).continuousAt.tendsto.comp hx) hb
    exact hmul.sub ((objectiveGradient_continuous p hf).continuousAt.tendsto.comp hx)
  have hcompact : ∃ᶠ k in atTop, v k ∈ Metric.closedBall (0 : X) ((‖R‖ + 1) / μ) := by
    apply Eventually.frequently
    filter_upwards [hr.norm.eventually (gt_mem_nhds (lt_add_one ‖R‖))] with k hk
    rw [Metric.mem_closedBall, dist_zero_right, le_div_iff₀ hm, mul_comm]
    exact (hstage _ (Nat.succ_pos (φ k))).2.1.trans (le_of_lt hk)
  obtain ⟨w, _, ψ, hψ, hw⟩ := tendsto_subseq_of_frequently_bounded
    (Metric.isBounded_closedBall) hcompact
  have hv : w = 0 :=
    zero_of_cluster h hf hc hlive hm (hφ.comp hψ) (hx.comp hψ.tendsto_atTop) hw
      (fun k hk => ⟨(hstage k hk).1, (hstage k hk).2.2.2⟩)
  subst w
  have hz : p.constraintVector a = 0 :=
    constraintVector_eq_zero_of_selectedTail p A h hc lam hlam hlive
      (ψ := φ ∘ ψ) (hx.comp hψ.tendsto_atTop) hw
  have hnorm : ‖R‖ ≤ M * ‖(0 : X)‖ :=
    le_of_tendsto_of_tendsto' (hr.norm.comp hψ.tendsto_atTop)
      (hw.norm.const_mul M) (fun j => (hstage _ (Nat.succ_pos (φ (ψ j)))).2.2.1)
  have heq : (p.constraintGradientMatrix a).toEuclideanLin b - gradient p.objective a = 0 :=
    norm_le_zero_iff.mp (by simpa only [norm_zero, mul_zero] using! hnorm)
  exact isKKTPointOfConstraintVectorEqZeroAndStationarityResidual
    p a b hf.contDiffAt (fun i => (hc i).contDiffAt) hz
    (sub_eq_zero.mpr (sub_eq_zero.mp heq).symm)

end WilsonHanPowellMethod
