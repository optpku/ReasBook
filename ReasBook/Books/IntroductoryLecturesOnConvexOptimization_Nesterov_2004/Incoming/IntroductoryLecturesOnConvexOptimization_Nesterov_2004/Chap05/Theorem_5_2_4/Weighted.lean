/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

/-
Released under Apache 2.0 license as described in the file LICENSE.
Mathematical reference: Y. Nesterov, Lectures on Convex Optimization, pp. 362–363.
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Theorem_5_2_3

open SelfConcordantPathFollowingProcess

/-! A finite prefix ending outside the quadratic convergence region has
a positive lower bound on every weight. There is no need to assume that
the path-following update preserves the convergence region of a different method. -/

namespace SelfConcordantPathFollowingSegment

theorem small_remainder {τ d α : ℝ}
    (hd : 0 ≤ d) (hdt : d ≤ τ) (hu : τ ≤ 0.23)
    (ha : 0 ≤ α) (ha' : α ≤ 1) :
    -(α * d) - Real.log (1 - α * d) ≤ α * (d ^ 2 + 0.07 * τ) / 2 := by
  have h := hd.trans hdt
  have hx : α * d ≤ τ := (mul_le_of_le_one_left hd ha').trans hdt
  have hden : 0 < 1 - τ := by linarith
  have h1 : d ^ 2 ≤ 0.07 * (1 - τ) := by nlinarith
  calc
    _ ≤ (α*d)^2 / (2 * (1 - α*d)) :=
      omegaStarUpperBoundRaw (by positivity) (by linarith)
    _ ≤ (α*d)^2 / (2 * (1 - τ)) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
    _ ≤ _ := by
      rw [div_le_iff₀ (by positivity)]
      have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg ha h)
      have h3 := mul_le_mul_of_nonneg_left ha' (mul_nonneg ha (sq_nonneg d))
      linarith only [h2, h3]

theorem weighted_pairing_bound {τ a b α : ℝ}
    (ht : 0 ≤ τ) (hu : τ ≤ 0.23) (hb : 0.42 ≤ b)
    (hw : b ≤ a + pathFollowingCenteringBeta τ)
    (ha : 9 / 10 ≤ α) :
    pathFollowingKappa τ * b ≤
      α * ((a ^ 2 - (b - pathFollowingGammaRadius τ) ^ 2) / 2 - 0.035 * τ) := by
  obtain ⟨h₀,h₁,hk,hk'⟩ := parameter_bounds ht hu
  let β := pathFollowingCenteringBeta τ
  have hβ : 0 ≤ β := h₀
  have hβ' : 3 * β ≤ τ := h₁
  have hba : b - β ≤ a := sub_le_iff_le_add.mpr hw
  have hb₀ : 0 ≤ b := by linarith
  have hsq : (b - β)^2 ≤ a^2 := by
    exact pow_le_pow_left₀ (by linarith) hba _
  have hd : 0 ≤ 0.4 * τ - 0.3 * β := by linarith
  have he : pathFollowingKappa τ * b ≤
      9 / 10 * ((a ^ 2 - (b - pathFollowingGammaRadius τ) ^ 2) / 2 - 0.035 * τ) := by
    refine (mul_le_mul_of_nonneg_right hk' hb₀).trans ?_
    change (τ - 3 * β) / 2 * b ≤
      9 / 10 * ((a ^ 2 - (b - (τ - β)) ^ 2) / 2 - 0.035 * τ)
    have hsmall := mul_le_mul_of_nonneg_right hu (show 0 ≤ τ - 2 * β by linarith)
    linarith only [hsq, mul_le_mul_of_nonneg_right hb hd, hsmall, ht, hβ]
  apply he.trans
  exact mul_le_mul_of_nonneg_right ha (nonneg_of_mul_nonneg_right
    ((mul_nonneg hk hb₀).trans he) (by norm_num))

end SelfConcordantPathFollowingSegment

open InnerProductSpace
open scoped Gradient NewtonDecrement HessianLocalNorm DikinEllipsoidNotation

noncomputable section

namespace SelfConcordantPathFollowingSegment

universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {dom : Set E} {f : E → ℝ} {Mf : NNRealˣ} [hs : IsSelfConcordantOnWith dom (Mf : NNReal) f]
  [HasPositiveDefiniteHessianOn dom f] [Fact (ClosedConvexFunction (fenchelPrimalExtension dom f))]
  {τ : ℝ} {y0 : dom} {N : ℕ} (p : SelfConcordantPathFollowingSegment f Mf y0 τ N)

/-- Polarization in the inverse Hessian metric. -/
theorem twice_pairing (k : ℕ) (hk : k < N) :
    let a := (Mf : ℝ) * λ[f; p.y k | p.mem_domain k]
    2 * ((Mf : ℝ)^2 * inner ℝ (∇ f (p.y k)) (p.correction k)) =
      a ^ 2 + p.scaled k ^ 2 - (p.weight k - pathFollowingGammaRadius τ) ^ 2 := by
  let H := hessian f (p.y k)
  let g := ∇ f (p.y k)
  let r := p.residual k
  let v := ∇ f (y0 : E)
  let t := (p.t (k+1) : ℝ)
  let D := fun z => HessianDualLocalNorm.ofPosDefMem f (p.mem_domain k) (toDual ℝ E z)
  have hd : H.det ≠ 0 := HasPositiveDefiniteHessianOn.hessian_det_ne_zero_of_mem (p.mem_domain k)
  have hinv : H.IsInvertible := hessian_isInvertible_of_det_ne_zero hd
  have hsqr : ∀ z, inner ℝ z (H.inverse z) = D z ^ 2 := fun z =>
    (endpoint_inverse_residual_witness_localNorm_eq_dual_and_pairing_ofDetNeZero
      (Mf := Mf) (f := f) (p.mem_domain k) hd z).2
  have hsym : inner ℝ r (H.inverse g) = inner ℝ g (H.inverse r) := by
    have h := (hs.hessian_isPositive (p.mem_domain k)).isSymmetric (H.inverse r) (H.inverse g)
    change inner ℝ (H (H.inverse r)) (H.inverse g) =
      inner ℝ (H.inverse r) (H (H.inverse g)) at h
    rw [hinv.self_apply_inverse, hinv.self_apply_inverse, real_inner_comm g] at h
    exact h
  have hdiff : (D (g - r)) ^ 2 = (D g)^2 + (D r)^2 - 2 * inner ℝ g (H.inverse r) := by
    rw [← hsqr, map_sub, inner_sub_left, inner_sub_right, inner_sub_right, hsym, hsqr, hsqr]
    ring
  have he : g - r = t • v := sub_sub_cancel _ _
  rw [he] at hdiff
  have he' : D (t • v) = t * p.scale k := by
    unfold D
    rw [hessianDualLocalNorm_ofPosDefMem_smul, abs_of_nonneg (p.t (k+1)).2.1]
  rw [he'] at hdiff
  rw [← p.time_scale k hk]
  change 2 * ((Mf : ℝ)^2 * inner ℝ g (H.inverse r)) =
    ((Mf : ℝ) * D g)^2 + ((Mf : ℝ) * D r)^2 - ((Mf : ℝ) * t * p.scale k)^2
  linarith only [congrArg (fun z => (Mf : ℝ)^2 * z) hdiff]

theorem weighted_drop (h : 0 ≤ τ) (hu : τ ≤ 0.23) (k : ℕ) (hk : k < N)
    (hb : 0.42 ≤ p.weight k) :
    pathFollowingKappa τ * p.weight k ≤ (Mf : ℝ)^2 * (f (p.y k) - f (p.y (k+1))) := by
  obtain ⟨hs₀, hs₁⟩ := p.scaled_bounds h hu k hk
  have hα : 9 / 10 ≤ p.damping k ∧ p.damping k ≤ 1 := step_bounds hs₀ (hs₁.trans hu)
  have hω := small_remainder hs₀ hs₁ hu (by linarith [hα.1]) hα.2
  have hp := weighted_pairing_bound h hu hb (p.weight_bounds h hu k hk.le).1 hα.1
  have he := congrArg (fun z => p.damping k * z) (p.twice_pairing k hk)
  have hf := (p.step_estimate h hu k hk).2.2
  linarith only [hp, he, hf, hω]

/-- If the terminal decrement is at least 1/2 in normalized units, then
the weight cannot have crossed below 0.42 anywhere on the prefix. -/
theorem weight_lower (h : 0 ≤ τ) (hu : τ ≤ 0.23)
    (hl : 1 / (2 * (Mf : ℝ)) ≤ λ[f; p.y N | p.mem_domain N]) :
    ∀ i ≤ N, 0.42 ≤ p.weight i := by
  obtain ⟨_, hb, _, _⟩ := parameter_bounds h hu
  have hM : 0 < (Mf : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (Units.ne_zero Mf))
  intro i hi
  induction hi using Nat.decreasingInduction with
  | self =>
    have hw := (p.weight_bounds h hu N le_rfl).2
    linarith [(div_le_iff₀ (by positivity : 0 < 2 * (Mf : ℝ))).mp hl]
  | of_succ i hi ih =>
    let r := (Mf : ℝ) * ‖p.y (i+1) - p.y i‖[f; p.y i]
    have hr : r ≤ τ := (p.step_estimate h hu i hi).2.1
    have hpos : 0 < 1 - r := by linarith
    have he : p.y (i+1) ∈ W⁰[f; p.y i](1 / (Mf : ℝ)) := by
      rw [mem_openDikinEllipsoid_iff, lt_div_iff₀ hM, mul_comm]
      exact lt_of_le_of_lt hr (by linarith)
    have hd (j : ℕ) : (hessian f (p.y j)).det ≠ 0 :=
      HasPositiveDefiniteHessianOn.hessian_det_ne_zero_of_mem (p.mem_domain j)
    have htr : p.scale (i+1) ≤ 1 / (1 - r) * p.scale i :=
      dualLocalNorm_transport_to_endpoint (Mf := Mf) (f := f) (v := ∇ f (y0 : E))
        (p.mem_domain i) (hd i) he (hd (i+1))
    rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hpos] at htr
    have hwt : p.weight (i+1) * (1 - r) ≤ p.weight i - pathFollowingGammaRadius τ := by
      rw [← p.time_scale i hi, weight, mul_assoc]
      exact mul_le_mul_of_nonneg_left htr (mul_nonneg hM.le (p.t (i+1)).2.1)
    unfold pathFollowingGammaRadius at hwt
    linarith [mul_le_mul_of_nonneg_right ih hpos.le]

end SelfConcordantPathFollowingSegment

end
