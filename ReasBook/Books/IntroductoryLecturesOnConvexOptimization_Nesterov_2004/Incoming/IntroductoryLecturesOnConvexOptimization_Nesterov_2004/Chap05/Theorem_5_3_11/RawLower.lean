/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Theorem_5_3_11
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Theorem_5_3_10
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Theorem_5_1_8
/-!
# A necessary condition on the original zero-parameter initialization

At the initial point the Newton decrement of the unshifted barrier must
be less than one. The self-concordant lower model then bounds the barrier
below on its entire domain.
-/

noncomputable section
open Set InnerProductSpace
open scoped Gradient HessianLocalNorm SelfConcordantAuxiliaryFunction

namespace BarrierPathFollowingScheme

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

theorem bddBelow_unshifted {D : Set E} {c : E} {F : E → ℝ} {ν : NNReal}
    [hb : IsSelfConcordantBarrierOnWith D ν F] {x0 : D} {β γ ε : ℝ}
    (s : BarrierPathFollowingScheme c F ν x0 β γ ε) : BddBelow (F '' D) := by
  let x := s.x 0
  have hx : x ∈ D := s.mem_domain 0
  have hd : (hessian F x).det ≠ 0 := s.hessian_nondegenerate 0
  have h₀ : hessianDualNormVector F x hd (∇ F x) ≤ β := s.initial_centering
  have hβ := s.beta_lt_one
  rw [norm_eq_dual (ν := ν) hx hd] at h₀
  refine ⟨F x + Real.log (1-β) + β, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  let r := ‖y - x‖[F; x]
  have hr : 0 ≤ r := hessianLocalNorm_nonneg F x (y - x)
  have hg : |inner ℝ (∇ F x) (y-x)| ≤ β * r :=
    (abs_inner_le_hessianDualLocalNorm_mul_hessianLocalNorm_of_detNeZero
      (IsSelfConcordantOnWith.hessian_isPositive_of_mem 1 hx) hd).trans
        (mul_le_mul_of_nonneg_right h₀ hr)
  have ht := (hb.toIsStandardSelfConcordantOn.gradient_and_taylor_lower_bounds_of_mem
    one_ne_zero hx hy).2
  simp only [dif_neg one_ne_zero, NNReal.coe_one, one_pow, div_one, one_mul,
    selfConcordantOmega, selfConcordantOmegaArg] at ht
  have hp := sub_pos.mpr hβ
  have hq : 0 < 1 + r := by linarith
  have hl := Real.log_le_sub_one_of_pos (mul_pos hp hq)
  rw [Real.log_mul hp.ne' hq.ne'] at hl
  linarith only [ht, hl, (abs_le.mp hg).1]

end BarrierPathFollowingScheme
