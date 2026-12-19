/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

/-
Released under Apache 2.0 license as described in the file LICENSE.
Mathematical reference: Y. Nesterov, Lectures on Convex Optimization, pp. 360–362.
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Theorem_5_2_3.Surface

open InnerProductSpace
open scoped Gradient NewtonDecrement HessianLocalNorm DikinEllipsoidNotation

noncomputable section

namespace SelfConcordantPathFollowingSegment

open SelfConcordantPathFollowingProcess

universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {dom : Set E} {f : E → ℝ} {Mf : NNRealˣ} [hs : IsSelfConcordantOnWith dom (Mf : NNReal) f]
  [HasPositiveDefiniteHessianOn dom f] [Fact (ClosedConvexFunction (fenchelPrimalExtension dom f))]
  {τ : ℝ} {y0 : dom} {N : ℕ} (p : SelfConcordantPathFollowingSegment f Mf y0 τ N)

def damping (k : ℕ) : ℝ := 1 / (1 + (p.scaled k) ^ 2 / (1 + p.scaled k))

def correction (k : ℕ) : E := (hessian f (p.y k)).inverse (p.residual k)

theorem displacement (k : ℕ) (hk : k < N) :
    p.y (k+1) - p.y k = -(p.damping k • p.correction k) := by
  have ht := (selfConcordant_contDiffAt_two (dom := dom) (M := (Mf : NNReal)) (f := f)).out
    _ (p.mem_domain k)
  have h := (congrArg Prod.snd (p.step_eq k hk)).trans
    (pathFollowingUpdate_snd _ _ _ _ _ _ _ _)
  have he := congrArg Prod.fst (p.step_eq k hk)
  dsimp only [Prod.fst] at he
  rw [← he, selfConcordantNewtonNextPoint_def] at h
  dsimp only [Prod.snd, NewtonDecrement.ofDetNeZero] at h
  rw [HessianDualLocalNorm.ofDetNeZero_def, LinearIsometryEquiv.symm_apply_apply,
      InnerProductSpace.toDual_apply_apply,
      auxiliaryCentralPathObjective_gradient_eq _ _ _ _ (ht.differentiableAt (by norm_num)),
      auxiliaryCentralPathObjective_hessian_eq _ _ _ _ ht] at h
  rw [h, sub_right_comm, sub_self, zero_sub]
  unfold damping scaled correction residual
  rw [HessianDualLocalNorm.ofPosDefMem_def, LinearIsometryEquiv.symm_apply_apply,
    InnerProductSpace.toDual_apply_apply, mul_pow]
  rfl

/-- Cauchy–Schwarz for the inverse Hessian gives the needed pairing directly,
without introducing an auxiliary cumulative gap. -/
theorem pairing (h : 0 ≤ τ) (hu : τ ≤ 0.23) (k : ℕ) (hk : k < N) :
    let a := (Mf : ℝ) * λ[f; p.y k | p.mem_domain k]
    a * (τ - 2 * pathFollowingCenteringBeta τ) ≤
      (Mf : ℝ) ^ 2 * inner ℝ (∇ f (p.y k)) (p.correction k) := by
  let y := p.y k
  let g := ∇ f y
  let v := ∇ f (y0 : E)
  let H := hessian f y
  let t' := (p.t (k+1) : ℝ)
  let a := λ[f; p.y k | p.mem_domain k]
  have hd : H.det ≠ 0 := HasPositiveDefiniteHessianOn.hessian_det_ne_zero_of_mem (p.mem_domain k)
  have hgg : inner ℝ g (H.inverse g) = a ^ 2 :=
    (endpoint_inverse_residual_witness_localNorm_eq_dual_and_pairing_ofDetNeZero
      (Mf := Mf) (f := f) (p.mem_domain k) hd g).2
  have hv : ‖H.inverse v‖[f; y] = p.scale k :=
    (endpoint_inverse_residual_witness_localNorm_eq_dual_and_pairing_ofDetNeZero
      (Mf := Mf) (f := f) (p.mem_domain k) hd v).1
  have hgv : inner ℝ g (H.inverse v) ≤ a * p.scale k := by
    rw [← hv]
    exact (le_abs_self _).trans (abs_toDual_apply_le_dualLocalNorm_mul_hessianLocalNorm
      (Mf := Mf) (f := f) (p.mem_domain k) hd)
  have heq : inner ℝ g (p.correction k) = a ^ 2 - t' * inner ℝ g (H.inverse v) := by
    change inner ℝ g (H.inverse (g - t' • v)) = _
    rw [map_sub, map_smul, inner_sub_right, real_inner_smul_right, hgg]
  have ha : 0 ≤ a := by unfold a; rw [NewtonDecrement.ofPosDefMem_def]; positivity
  have ht : 0 ≤ t' := (p.t (k+1)).2.1
  have hg : (Mf : ℝ) * t' * p.scale k ≤ (Mf : ℝ) * a -
      (τ - 2 * pathFollowingCenteringBeta τ) := by
    unfold t'
    rw [p.time_scale k hk, pathFollowingGammaRadius]
    have hw : p.weight k ≤ (Mf : ℝ) * a + pathFollowingCenteringBeta τ :=
      (p.weight_bounds h hu k hk.le).1
    linarith
  change (Mf : ℝ) * a * _ ≤ (Mf : ℝ) ^ 2 * inner ℝ g (p.correction k)
  rw [heq]
  linarith only [mul_le_mul_of_nonneg_left hg (show 0 ≤ (Mf : ℝ) * a by positivity),
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hgv ht) (sq_nonneg (Mf : ℝ))]

/-- Scaled local step length and Taylor estimate before bounding the pairing. -/
theorem step_estimate (h : 0 ≤ τ) (hu : τ ≤ 0.23) (k : ℕ) (hk : k < N) :
    (Mf : ℝ) * ‖p.y (k+1) - p.y k‖[f; p.y k] = p.damping k * p.scaled k ∧
    (Mf : ℝ) * ‖p.y (k+1) - p.y k‖[f; p.y k] ≤ τ ∧
    p.damping k * ((Mf : ℝ)^2 * inner ℝ (∇ f (p.y k)) (p.correction k)) -
      (-(p.damping k * p.scaled k) - Real.log (1 - p.damping k * p.scaled k)) ≤
        (Mf : ℝ)^2 * (f (p.y k) - f (p.y (k+1))) := by
  have hM : 0 < (Mf : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (Units.ne_zero Mf))
  have hd : (hessian f (p.y k)).det ≠ 0 :=
    HasPositiveDefiniteHessianOn.hessian_det_ne_zero_of_mem (p.mem_domain k)
  obtain ⟨hs₀, hs₁⟩ := p.scaled_bounds h hu k hk
  have hα : 9 / 10 ≤ p.damping k ∧ p.damping k ≤ 1 := step_bounds hs₀ (hs₁.trans hu)
  have ha₀ : 0 ≤ p.damping k := by linarith [hα.1]
  let r := ‖p.y (k+1) - p.y k‖[f; p.y k]
  have hr : 0 ≤ r := hessianLocalNorm_nonneg _ _ _
  have he : (Mf : ℝ) * r = p.damping k * p.scaled k := by
    have hv : ‖p.correction k‖[f; p.y k] =
        HessianDualLocalNorm.ofPosDefMem f (p.mem_domain k) (toDual ℝ E (p.residual k)) :=
      (endpoint_inverse_residual_witness_localNorm_eq_dual_and_pairing_ofDetNeZero
        (Mf := Mf) (f := f) (p.mem_domain k) hd (p.residual k)).1
    unfold r
    rw [p.displacement k hk, hessianLocalNorm_neg,
      hessianLocalNorm_smul_of_nonneg (hs.hessian_isPositive (p.mem_domain k)) ha₀, hv,
      scaled, mul_left_comm]
  have hur : (Mf : ℝ) * r ≤ τ := by
    rw [he]
    exact (mul_le_of_le_one_left hs₀ hα.2).trans hs₁
  have hm : p.y (k+1) ∈ W⁰[f; p.y k](1 / (Mf : ℝ)) := by
    rw [mem_openDikinEllipsoid_iff, lt_div_iff₀ hM, mul_comm]
    exact lt_of_le_of_lt hur (by linarith)
  have hf : f (p.y (k+1)) ≤ f (p.y k) + inner ℝ (∇ f (p.y k)) (p.y (k+1) - p.y k) +
      (1 / (Mf : ℝ) ^ 2) * (-((Mf : ℝ) * r) - Real.log (1 - (Mf : ℝ) * r)) :=
    hs.localNorm_taylor_upper_bound_with_selfConcordantOmegaStar (p.mem_domain k) hm
  rw [p.displacement k hk, inner_neg_right, real_inner_smul_right] at hf
  have ht := mul_le_mul_of_nonneg_left hf (sq_nonneg (Mf : ℝ))
  rw [mul_add, ← mul_assoc _ (1 / _), mul_one_div_cancel (by positivity), one_mul] at ht
  refine ⟨he, hur, ?_⟩
  rw [he] at ht
  linarith only [ht]

/-- One-step estimate on the original objective throughout the first stage. -/
theorem objective_drop (h : 0 ≤ τ) (hu : τ ≤ 0.23) (k : ℕ) (hk : k < N)
    (ha : 1 / (2 * (Mf : ℝ)) ≤ λ[f; p.y k | p.mem_domain k]) :
    pathFollowingKappa τ * p.weight k ≤ (Mf : ℝ) ^ 2 * (f (p.y k) - f (p.y (k+1))) := by
  obtain ⟨hs₀, hs₁⟩ := p.scaled_bounds h hu k hk
  have hα : 9 / 10 ≤ p.damping k ∧ p.damping k ≤ 1 := step_bounds hs₀ (hs₁.trans hu)
  have ha₀ : 0 ≤ p.damping k := by linarith [hα.1]
  obtain ⟨_, _, hf⟩ := p.step_estimate h hu k hk
  have hb := omega_bound (mul_nonneg ha₀ hs₀)
    ((mul_le_of_le_one_left hs₀ hα.2).trans hs₁) hu
  have hd₁ := drop_bound h hu
    (show 1 / 2 ≤ (Mf : ℝ) * λ[f; p.y k | p.mem_domain k] by
      linarith [(div_le_iff₀ (mul_pos (by norm_num) (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (Units.ne_zero Mf))) : 0 < 2 * (Mf : ℝ))).mp ha])
    (p.weight_bounds h hu k hk.le).1 hα.1
  have hd₂ := mul_le_mul_of_nonneg_left (p.pairing h hu k hk) ha₀
  linarith only [hf, hd₁, hd₂, hb]

end SelfConcordantPathFollowingSegment

end
