/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

/-
Released under Apache 2.0 license as described in the file LICENSE.
Mathematical reference: Y. Nesterov, Lectures on Convex Optimization, pp. 362–363.
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Theorem_5_2_4.Diameter
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Theorem_5_2_4.Weighted
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Theorem_5_2_4.Scalar

open InnerProductSpace
open scoped Gradient NewtonDecrement HessianLocalNorm DikinEllipsoidNotation

noncomputable section

namespace SelfConcordantPathFollowingSegment

universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {dom : Set E} {f : E → ℝ} {Mf : NNRealˣ} [hs : IsSelfConcordantOnWith dom (Mf : NNReal) f]
  [HasPositiveDefiniteHessianOn dom f] [Fact (ClosedConvexFunction (fenchelPrimalExtension dom f))]
  {τ : ℝ} {y0 : dom} {N : ℕ} (p : SelfConcordantPathFollowingSegment f Mf y0 τ N)

/-- Compare the tilted objective with the original minimizer. The initial
sublevel bounds the linear term, and the centering residual bounds the rest. -/
theorem terminal_gap (h : 0 < τ) (hu : τ ≤ 0.23)
    (xStar : dom) (hmin : IsMinOn f dom (xStar : E)) (hlev : f (p.y N) ≤ f y0) :
    let β := pathFollowingCenteringBeta τ
    let gap := (Mf : ℝ)^2 * (f y0 - f xStar)
    (Mf : ℝ)^2 * (f (p.y N) - f xStar) ≤ -β - Real.log (1 - β) +
      (p.t N : ℝ) * ((Mf : ℝ) * pathFollowingLevelSetDiameter f y0 *
        (selfConcordantOmegaInverse gap : ℝ)) := by
  let β := pathFollowingCenteringBeta τ
  let t := (p.t N : ℝ)
  let M := (Mf : ℝ)
  let gap := M^2 * (f y0 - f xStar)
  let ψ := auxiliaryCentralPathObjective f y0 t
  letI := selfConcordant_contDiffAt_two (dom := dom) (f := f) (M := (Mf : NNReal))
  letI : IsSelfConcordantOnWith dom (Mf : NNReal) ψ :=
    auxiliaryCentralPathObjective_isSelfConcordantOnWith f (Mf : NNReal) y0 t
  have hc : λ[ψ; p.y N | p.mem_domain N] ≤ β / M :=
    (satisfies_approximate_centering_condition_iff ..).mp
      (pathFollowingSegment_centering h.le hu y0 p N le_rfl)
  have hb : β < 1 := lt_of_le_of_lt (entry_parameters h hu).2.1 (by norm_num)
  have hψ := selfConcordant_gap_le_omegaStar_of_decrement_le
    (f := ψ) (M := Mf) (p.mem_domain N) xStar.2 hb hc
  have ht : 0 ≤ t := (p.t N).2.1
  have hM : 0 ≤ M := NNReal.coe_nonneg _
  have h₀ : M * λ[f; (y0 : E) | y0.2] ≤ (selfConcordantOmegaInverse gap : ℝ) :=
    le_selfConcordantOmegaInverse (mul_nonneg hM (NewtonDecrement.ofPosDefMem_nonneg _ _ _))
      (selfConcordant_omega_decrement_le_scaled_gap (M := Mf) y0.2 xStar hmin)
  let v := p.y N - (xStar : E)
  have h₁ : ‖v‖[f; (y0 : E)] ≤ pathFollowingLevelSetDiameter f y0 :=
    pathFollowingLevelSetDiameter_ge (Mf := Mf) y0 xStar hmin (p.mem_domain N)
      xStar.2 hlev (hmin y0.2)
  have h₂ : inner ℝ (∇ f (y0 : E)) v ≤
      λ[f; (y0 : E) | y0.2] * ‖v‖[f; (y0 : E)] :=
    (le_abs_self _).trans (abs_toDual_apply_le_dualLocalNorm_mul_hessianLocalNorm
      (Mf := Mf) (f := f) y0.2 (HasPositiveDefiniteHessianOn.hessian_det_ne_zero_of_mem y0.2))
  have h₃ : M^2 * t * inner ℝ (∇ f (y0 : E)) v ≤
      t * (M * pathFollowingLevelSetDiameter f y0 * (selfConcordantOmegaInverse gap : ℝ)) := by
    calc
      _ ≤ M^2 * t * (λ[f; (y0 : E) | y0.2] * ‖v‖[f; (y0 : E)]) :=
        mul_le_mul_of_nonneg_left h₂ (by positivity)
      _ = t * M * (M * λ[f; (y0 : E) | y0.2] * ‖v‖[f; (y0 : E)]) := by ring
      _ ≤ t * M * ((selfConcordantOmegaInverse gap : ℝ) * pathFollowingLevelSetDiameter f y0) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul h₀ h₁ (hessianLocalNorm_nonneg _ _ _) (selfConcordantOmegaInverse_nonneg gap))
          (by positivity)
      _ = _ := by ring
  unfold v at h₃
  rw [inner_sub_right] at h₃
  unfold ψ at hψ
  rw [auxiliaryCentralPathObjective_apply, auxiliaryCentralPathObjective_apply] at hψ
  change M^2 * (f (p.y N) - f xStar) ≤ -β - Real.log (1 - β) +
    t * (M * pathFollowingLevelSetDiameter f y0 * (selfConcordantOmegaInverse gap : ℝ))
  unfold M at *
  linarith only [hψ, h₃]

end SelfConcordantPathFollowingSegment

end
