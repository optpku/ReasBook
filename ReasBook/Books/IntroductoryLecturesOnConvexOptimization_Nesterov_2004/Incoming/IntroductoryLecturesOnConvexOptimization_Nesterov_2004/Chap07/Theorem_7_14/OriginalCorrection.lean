/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap07.Theorem_7_14.Interval

/-! # A jump in the penalty invalidates the original small-ratio bound -/

noncomputable section
open Set InnerProductSpace
namespace IntervalTilt.Correction

private def penalty (k : ℕ) : {b : ℝ // 0 < b} :=
  if k < 2 then ⟨3/4, by norm_num⟩ else ⟨128, by norm_num⟩

private def run : DualBarrierSubgradientMethod P id where
  F := F
  uStar := pick
  uStar_argmax := active
  uStar_unique := unique
  concaveOn_objective := concaveOn_id (convex_Ioo _ _)
  subgradient _ := 1
  subgradient_spec := by
    intro x
    apply (mem_subdifferential_coe_real_iff (f := fun y : ℝ => -id y)).mpr
    intro y
    simp
  beta := penalty
  stepSize _ := ⟨1, by norm_num⟩

local instance cert : IsSelfConcordantBarrierOnWith P 1 run.F := barrier
local instance posRun : HasPositiveDefiniteHessianOn P run.F := pd

private theorem det (k : ℕ) : (hessian run.F (run k : ℝ)).det ≠ 0 :=
  HasPositiveDefiniteHessianOn.hessian_det_ne_zero_of_mem (run k).2

private theorem x₀ : (run 0 : ℝ) = 0 := by
  change solve _ ((0 : StrongDual ℝ ℝ) 1) = _
  simp [solve]

private theorem dg (x : P) : run.dualSubgradient x = toDual ℝ ℝ 1 := rfl

private theorem x₁ : (run 1 : ℝ) = 1/2 := by
  have he : run.dualIterate 1 = toDual ℝ ℝ 1 := by
    rw [DualBarrierSubgradientMethod.dualIterate_succ, dualBarrierSubgradientUpdate,
      DualBarrierSubgradientMethod.dualIterate_zero, dg]
    change 0 + (1:ℝ) • _ = _
    rw [one_smul, zero_add]
  change solve (3/4) (run.dualIterate 1 1) = _
  rw [he, toDual_apply_apply, Real.inner_apply]
  unfold solve
  rw [show (3/4:ℝ)^2 + (1*1)^2 = (5/4)^2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num

private def δ := HessianDualLocalNorm.ofDetNeZero run.F (run 0 : ℝ)
  (run.iterate_hessian_isPositive 0) (det 0) (run.dualSubgradient (run 0))

private theorem δ_bounds : 0 ≤ δ ∧ δ ≤ 1 := by
  unfold δ
  rw [HessianDualLocalNorm.ofDetNeZero_def, dg, LinearIsometryEquiv.symm_apply_apply,
    toDual_apply_apply, Real.inner_apply]
  change 0 ≤ Real.sqrt (1 * ((hessian F (run 0 : ℝ)).inverse 1)) ∧
    Real.sqrt (1 * ((hessian F (run 0 : ℝ)).inverse 1)) ≤ 1
  rw [inverse (run 0).2, x₀]
  exact ⟨Real.sqrt_nonneg _, Real.sqrt_le_iff.mpr (by norm_num [H])⟩

private theorem iterate_centerMass_mem_domain {P : Set ℝ} {f : ℝ → ℝ}
    {method : DualBarrierSubgradientMethod P f} (k : ℕ) :
    (Finset.range (k+1)).centerMass (fun i => (method.stepSize i : ℝ))
      (fun i => (method i : ℝ)) ∈ P := by
  apply method.concaveOn_objective.1.centerMass_mem
  · exact fun i _ => (method.stepSize i).2.le
  · exact Finset.sum_pos (fun i _ => (method.stepSize i).2) (Finset.nonempty_range_iff.mpr (by omega))
  · exact fun i _ => (method i).2

/-- The iterates at 0 and 1 are fixed before the increase of β₂. The
left side equals 1/2, while ρ ≤ 1/64 makes the right side smaller. -/
theorem not_smallRho_initialCorrectionSquareControl_viaFrozenRayPartition :
    ¬ ∀ {P : Set ℝ} {f : ℝ → ℝ} (method : DualBarrierSubgradientMethod P f)
    (ν : NNReal) [IsSelfConcordantBarrierOnWith P ν method.F]
    (hH : ∀ i : ℕ, (hessian method.F (method i : ℝ)).det ≠ 0)
    (_hν_one : 1 ≤ (ν : ℝ)) (k : ℕ),
    let β : ℝ := method.beta (k + 1)
    let S := barrierSubgradientWeightSum (fun i ↦ (method.stepSize i : ℝ)) k
    let δ0 :=
      HessianDualLocalNorm.ofDetNeZero method.F (method 0 : ℝ)
        (method.iterate_hessian_isPositive 0) (hH 0)
        (method.dualSubgradient (method 0))
    let xBar : P := ⟨
      (Finset.range (k + 1)).centerMass
        (fun i ↦ (method.stepSize i : ℝ))
        (fun i ↦ (method i : ℝ)),
      iterate_centerMass_mem_domain (method := method) k⟩
    let ρ : ℝ := (S / β) * δ0
    ρ < 1 / 3 →
      S * method.dualSubgradient (method 0) ((xBar : ℝ) - (method 0 : ℝ)) ≤
        β * (ν : ℝ) * (3 * ρ) ^ (2 : ℕ) := by
  intro h
  have hs : barrierSubgradientWeightSum (fun i ↦ (run.stepSize i : ℝ)) 1 = 2 := by
    norm_num [barrierSubgradientWeightSum, Finset.sum_range_succ, run]
  have hb : (run.beta (1+1) : ℝ) = 128 := rfl
  have hc := h run 1 det (by simp) 1
  dsimp only at hc
  rw [hs, hb] at hc
  have hbar : (Finset.range (1+1)).centerMass (fun i => (run.stepSize i : ℝ))
      (fun i => (run i : ℝ)) = 1/4 := by
    have hstep (i : ℕ) : (run.stepSize i : ℝ) = 1 := rfl
    norm_num [Finset.centerMass, Finset.sum_range_succ, hstep, x₀, x₁]
  specialize hc (show (2:ℝ)/128 * δ < 1/3 from by linarith [δ_bounds.2])
  rw [hbar, dg, toDual_apply_apply, Real.inner_apply, NNReal.coe_one] at hc
  rw (occs := .pos [1]) [x₀] at hc
  change (2:ℝ) * (1 * (1/4-0)) ≤ 128 * 1 * (3 * (2/128 * δ))^2 at hc
  nlinarith only [hc, δ_bounds.1, δ_bounds.2, mul_nonneg δ_bounds.1 (sub_nonneg.mpr δ_bounds.2)]

end IntervalTilt.Correction
