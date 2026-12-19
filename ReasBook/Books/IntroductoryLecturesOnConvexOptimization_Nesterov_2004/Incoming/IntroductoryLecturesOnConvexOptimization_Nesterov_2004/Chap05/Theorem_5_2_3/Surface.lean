/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

/-
Released under Apache 2.0 license as described in the file LICENSE.
Mathematical reference: Y. Nesterov, Lectures on Convex Optimization, pp. 360–362.
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Theorem_5_2_3.Scalar
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Theorem_5_1_9

open InnerProductSpace
open scoped Gradient NewtonDecrement HessianLocalNorm DikinEllipsoidNotation

noncomputable section

namespace SelfConcordantPathFollowingSegment

open SelfConcordantPathFollowingProcess

universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {dom : Set E} {f : E → ℝ} {Mf : NNRealˣ} [hs : IsSelfConcordantOnWith dom (Mf : NNReal) f]
  [HasPositiveDefiniteHessianOn dom f]
  {τ : ℝ} {y0 : dom} {N : ℕ} (p : SelfConcordantPathFollowingSegment f Mf y0 τ N)

/-- The dual local norm of the gradient at the starting point, evaluated at stage k. -/
abbrev scale (k : ℕ) : ℝ := pathFollowingObjectiveNorm f y0 _ (p.mem_domain k)

/-- Dimensionless path parameter. -/
def weight (k : ℕ) : ℝ := (Mf : ℝ) * (p.t k : ℝ) * p.scale k

theorem time_step (k : ℕ) (hk : k < N) :
    (p.t (k+1) : ℝ) = (p.t k : ℝ) - pathFollowingGammaRadius τ / ((Mf : ℝ) * p.scale k) :=
  (congrArg Prod.fst (p.step_eq k hk)).trans
    (pathFollowingUpdate_fst _ _ _ _ _ _ _ _)

theorem time_scale (k : ℕ) (hk : k < N) :
    (Mf : ℝ) * (p.t (k+1) : ℝ) * p.scale k = p.weight k - pathFollowingGammaRadius τ := by
  have hM : 0 < (Mf : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (Units.ne_zero Mf))
  have hg : 0 < p.scale k := p.objectiveNorm_pos k
  rw [p.time_step k hk, weight]
  field_simp

variable [Fact (ClosedConvexFunction (fenchelPrimalExtension dom f))]

private theorem centered_norm (h : 0 ≤ τ) (hu : τ ≤ 0.23) (k : ℕ) (hk : k ≤ N) :
    let r := ∇ f (p.y k) - (p.t k : ℝ) • ∇ f (y0 : E)
    HessianDualLocalNorm.ofPosDefMem f (p.mem_domain k) (toDual ℝ E r) ≤
      pathFollowingCenteringBeta τ / (Mf : ℝ) := by
  have ht := (selfConcordant_contDiffAt_two (M := (Mf : NNReal)) (f := f) (dom := dom)).out
    _ (p.mem_domain k)
  have hc := pathFollowingSegment_centering h hu y0 p k hk
  unfold satisfies_approximate_centering_condition at hc
  dsimp only at hc ⊢
  rw [auxiliaryCentralPathObjective_gradient_eq _ _ _ _ (ht.differentiableAt (by norm_num)),
    auxiliaryCentralPathObjective_hessian_eq _ _ _ _ ht] at hc
  rw [HessianDualLocalNorm.ofPosDefMem_def, LinearIsometryEquiv.symm_apply_apply,
      InnerProductSpace.toDual_apply_apply]
  exact hc

theorem weight_bounds (h : 0 ≤ τ) (hu : τ ≤ 0.23) (k : ℕ) (hk : k ≤ N) :
    let a := (Mf : ℝ) * λ[f; p.y k | p.mem_domain k]
    p.weight k ≤ a + pathFollowingCenteringBeta τ ∧ a ≤ p.weight k + pathFollowingCenteringBeta τ := by
  let r := ∇ f (p.y k) - (p.t k : ℝ) • ∇ f (y0 : E)
  let w := (p.t k : ℝ) • ∇ f (y0 : E)
  let g := ∇ f (p.y k)
  let D := fun v : E => HessianDualLocalNorm.ofPosDefMem f (p.mem_domain k) (toDual ℝ E v)
  have hM : 0 < (Mf : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (Units.ne_zero Mf))
  have hr : D r * (Mf : ℝ) ≤ pathFollowingCenteringBeta τ :=
    (le_div_iff₀ hM).mp (p.centered_norm h hu k hk)
  have hw : D w = (p.t k : ℝ) * p.scale k := by
    unfold D w
    rw [hessianDualLocalNorm_ofPosDefMem_smul, abs_of_nonneg (p.t k).2.1]
  have h₁ : D w ≤ D g + D r := by
    have he : w = g + -r := by unfold w g r; abel
    rw [he]
    unfold D
    rw [map_add, map_neg]
    exact (hessianDualLocalNorm_ofPosDefMem_add_le (p.mem_domain k) _ _).trans_eq
      (congrArg (_ + ·) (hessianDualLocalNorm_ofPosDefMem_neg _ _))
  have h₂ : D g ≤ D w + D r := by
    have he : g = w + r := by unfold w g r; abel
    rw [he]
    unfold D
    rw [map_add]
    apply hessianDualLocalNorm_ofPosDefMem_add_le
  rw [hw] at h₁ h₂
  change (Mf : ℝ) * (p.t k : ℝ) * p.scale k ≤ (Mf : ℝ) * D g + _ ∧
    (Mf : ℝ) * D g ≤ (Mf : ℝ) * (p.t k : ℝ) * p.scale k + _
  constructor
  · linarith only [hr, mul_le_mul_of_nonneg_left h₁ hM.le]
  · linarith only [hr, mul_le_mul_of_nonneg_left h₂ hM.le]

def residual (k : ℕ) : E := ∇ f (p.y k) - (p.t (k+1) : ℝ) • ∇ f (y0 : E)

def scaled (k : ℕ) : ℝ := (Mf : ℝ) *
  HessianDualLocalNorm.ofPosDefMem f (p.mem_domain k) (toDual ℝ E (p.residual k))

theorem scaled_bounds (h : 0 ≤ τ) (hu : τ ≤ 0.23) (k : ℕ) (hk : k < N) :
    0 ≤ p.scaled k ∧ p.scaled k ≤ τ := by
  letI := selfConcordant_contDiffAt_two (dom := dom) (f := f) (M := (Mf : NNReal))
  have hM : 0 < (Mf : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (Units.ne_zero Mf))
  have hg : 0 < p.scale k := p.objectiveNorm_pos k
  have hc := (satisfies_approximate_centering_condition_iff ..).mp
    (pathFollowingSegment_centering h hu y0 p k hk.le)
  have he := auxiliaryCentralPathObjective_decrement_le_add_objectiveNorm_mul_abs_sub
    (f := f) y0 (p.mem_domain k) (p.t k) (p.t (k+1))
  have hγ : 0 ≤ pathFollowingGammaRadius τ := by
    obtain ⟨_, hb, _, _⟩ := parameter_bounds h hu
    unfold pathFollowingGammaRadius
    linarith
  have hΔ : |(p.t (k+1) : ℝ) - p.t k| * p.scale k = pathFollowingGammaRadius τ / (Mf : ℝ) := by
    rw [p.time_step k hk, sub_right_comm, sub_self, zero_sub, abs_neg,
      abs_of_nonneg (by positivity)]
    field_simp
  have ht := (Fact.out (p := ∀ x ∈ dom, ContDiffAt ℝ 2 f x)) _ (p.mem_domain k)
  have heq : p.scaled k = (Mf : ℝ) *
      λ[auxiliaryCentralPathObjective f y0 (p.t (k+1)); p.y k | p.mem_domain k] := by
    unfold scaled residual
    rw [NewtonDecrement.ofPosDefMem_def,
      auxiliaryCentralPathObjective_gradient_eq _ _ _ _ (ht.differentiableAt (by norm_num)),
      auxiliaryCentralPathObjective_hessian_eq _ _ _ _ ht, HessianDualLocalNorm.ofPosDefMem_def,
      LinearIsometryEquiv.symm_apply_apply, InnerProductSpace.toDual_apply_apply]
  rw [heq]
  constructor
  · rw [NewtonDecrement.ofPosDefMem_def]; positivity
  · rw [mul_comm, ← le_div_iff₀ hM]
    apply he.trans
    change _ + |(p.t (k+1) : ℝ) - p.t k| * p.scale k ≤ _
    rw [hΔ]
    apply (add_le_add_left hc _).trans
    rw [← add_div, pathFollowingGammaRadius, add_sub_cancel]

end SelfConcordantPathFollowingSegment

end
