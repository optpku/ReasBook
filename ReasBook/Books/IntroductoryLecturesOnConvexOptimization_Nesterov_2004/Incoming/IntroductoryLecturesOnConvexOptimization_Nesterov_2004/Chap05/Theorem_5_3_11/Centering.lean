/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

/-
Released under Apache 2.0 license as described in the file LICENSE.
Mathematical reference: Y. Nesterov, Lectures on Convex Optimization, pp. 381–382.
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Theorem_5_3_11.Penalty
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Theorem_5_3_11.Orbit

open scoped Gradient NewtonDecrement HessianLocalNorm
open InnerProductSpace

noncomputable section

universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

open BarrierPathFollowingScheme

namespace BarrierPathFollowingOrbit

variable {D : Set E} {ν : NNReal} {F : E → ℝ}
  [hs : IsSelfConcordantBarrierOnWith D ν F]
  {c : E} {x₀ : D} {β γ : ℝ} (p : BarrierPathFollowingOrbit c F ν x₀ β γ)

/-- The parameter update increases the old residual by at most the prescribed radius. -/
theorem shifted_residual (hc : c ≠ 0) (hγ : 0 < γ) (k : ℕ)
    (hb : barrierPathFollowingResidualNorm F c (p.t k) (p.x k) (p.hessian_nondegenerate k) ≤ β) :
    barrierPathFollowingResidualNorm F c (p.t (k+1)) (p.x k)
      (p.hessian_nondegenerate k) ≤ β + γ := by
  let x := p.x k
  have hx := p.mem_domain k
  have hd := p.hessian_nondegenerate k
  let a := hessianDualNormVector F x hd c
  have ha : 0 < a := norm_pos (ν := ν) hx hd hc
  have hPos := IsSelfConcordantOnWith.hessian_isPositive_of_mem (f := F) 1 hx
  have hsplit : p.t (k+1) • c + ∇ F x =
      (p.t k • c + ∇ F x) + (γ / a) • c := by
    rw [p.t_step, add_smul]
    change p.t k • c + (γ / a) • c + ∇ F x = _
    abel
  unfold barrierPathFollowingResidualNorm at hb ⊢
  rw [hsplit, norm_eq_dual (ν := ν) hx hd, map_add, map_smul]
  refine (hessianDualLocalNorm_ofDetNeZero_add_le hPos hd _ _).trans (add_le_add ?_ ?_)
  · rw [← norm_eq_dual (ν := ν) hx hd]
    exact hb
  · rw [hessianDualLocalNorm_ofDetNeZero_smul, abs_of_pos (div_pos hγ ha),
      ← norm_eq_dual (ν := ν) hx hd]
    exact (div_mul_cancel₀ _ ha.ne').le

/-- Scalar calibration in Lemma 5.2.2, applied to a single intermediate step. -/
private theorem intermediate_bound {G : E → ℝ} [IsSelfConcordantOnWith D 1 G]
    [HasPositiveDefiniteHessianOn D G]
    [Fact (ClosedConvexFunction (fenchelPrimalExtension D G))]
    {x y : E} (hx : x ∈ D) (hy : y ∈ D) (hd : (hessian G x).det ≠ 0)
    (hstep : y = selfConcordantNewtonNextPoint G 1 .intermediate x hx hd)
    {τ : ℝ} (hu : τ ≤ 1 / 2) (hδ : λ[G; x | hx] ≤ τ) :
    λ[G; y | hy] ≤ pathFollowingCenteringBeta τ := by
  subst y
  have hn : 0 ≤ λ[G; x | hx] := by
    rw [NewtonDecrement.ofPosDefMem_def]
    exact Real.sqrt_nonneg _
  have hl : ((1 : NNRealˣ) : ℝ) * λ[G; x | hx] ≤ τ := by simpa using hδ
  have hsmall := pathFollowingIntermediateSmallness_of_scaled_le_half hn hl hu
  obtain ⟨_,h,_⟩ :=
    selfConcordantNewton_mem_and_decrement_bounds_intermediate (Mf := 1) (f := G) hx hsmall
  have hr := h.trans (pathFollowingExplicitIntermediateBound_le_centeringBeta_div hn hl hu)
  rw [show ((1 : NNRealˣ) : ℝ) = 1 by norm_num,div_one] at hr
  exact hr

variable [hp : HasPositiveDefiniteHessianOn D F]
  [hcl : Fact (ClosedConvexFunction (fenchelPrimalExtension D F))]

theorem parameter_nonneg (k : ℕ) (hγ : 0 < γ) : 0 ≤ p.t k := by
  induction k with
  | zero => rw [p.t_zero]
  | succ k ih =>
    rw [p.t_step]
    exact add_nonneg ih (div_nonneg hγ.le (Real.sqrt_nonneg _))

include hp hcl

/-- The original path-following update preserves the neighborhood at every iteration. -/
theorem centered (hc : c ≠ 0) (hs' : IsShortStepBarrierPathFollowingParameters β γ) (k : ℕ) :
    barrierPathFollowingResidualNorm F c (p.t k) (p.x k) (p.hessian_nondegenerate k) ≤ β := by
  induction k with
  | zero =>
    rw [p.t_zero,barrierPathFollowingResidualNorm,zero_smul,zero_add]
    exact p.initial_centering
  | succ k ih =>
    obtain ⟨τ,_,hu,hβ,hγ⟩ := hs'.calibration
    let t : Set.Ici (0 : ℝ) := ⟨p.t (k+1),p.parameter_nonneg _ hs'.gamma_pos⟩
    let G := centralPathPenaltyObjective c F t
    letI : IsSelfConcordantOnWith D 1 G :=
      centralPathPenaltyObjective_isStandardSelfConcordantOn (ν := ν) (F := F) c t
    letI : HasPositiveDefiniteHessianOn D G := penalty_posdef (ν := ν) c t
    letI : Fact (ClosedConvexFunction (fenchelPrimalExtension D G)) := penalty_closed c t
    have hd := HasPositiveDefiniteHessianOn.hessian_det_ne_zero_of_mem (f := G) (p.mem_domain k)
    have he (j : ℕ) : λ[G; p.x j | p.mem_domain j] =
        barrierPathFollowingResidualNorm F c (p.t (k+1)) (p.x j) (p.hessian_nondegenerate j) :=
      penalty_decrement (ν := ν) c t (p.mem_domain j) _
    have hδ : λ[G; p.x k | p.mem_domain k] ≤ τ := by
      rw [he]
      refine (p.shifted_residual hc hs'.gamma_pos k ih).trans ?_
      rw [hβ,pathFollowingCenteringBeta_def,hγ,pathFollowingGammaRadius_def]
      linarith
    have hstep : p.x (k+1) =
        selfConcordantNewtonNextPoint G 1 .intermediate (p.x k) (p.mem_domain k) hd := by
      rw [p.x_step, selfConcordantNewtonNextPoint_def]
      have heq : NewtonDecrement.ofDetNeZero 1 G (p.mem_domain k) hd =
          barrierPathFollowingResidualNorm F c (p.t (k+1)) (p.x k)
            (p.hessian_nondegenerate k) := he k
      rw [heq]
      unfold G
      rw [penalty_gradient (ν := ν) c t (p.mem_domain k),
        penalty_hessian (ν := ν) c t (p.mem_domain k)]
    rw [← he]
    exact (intermediate_bound (p.mem_domain k) (p.mem_domain (k+1)) hd hstep hu hδ).trans hβ.ge

end BarrierPathFollowingOrbit
