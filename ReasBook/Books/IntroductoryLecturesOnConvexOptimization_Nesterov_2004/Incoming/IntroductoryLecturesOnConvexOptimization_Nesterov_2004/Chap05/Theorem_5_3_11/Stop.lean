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

open scoped Gradient NewtonDecrement HessianLocalNorm
open InnerProductSpace

noncomputable section

universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

namespace BarrierPathFollowingScheme

variable {D : Set E} {ν : NNReal} {F : E → ℝ}
  [hs : IsSelfConcordantBarrierOnWith D ν F]
  {c : E} {x₀ : D} {β γ ε : ℝ} (p : BarrierPathFollowingScheme c F ν x₀ β γ ε)

variable [hp : HasPositiveDefiniteHessianOn D F]
  [hcl : Fact (ClosedConvexFunction (fenchelPrimalExtension D F))]

include hs hp

/-- In the nonzero objective branch the barrier parameter is positive. If it
vanished, the gradient would vanish throughout the open domain. -/
theorem parameter_pos_of_ne_zero {x : E} (hx : x ∈ D) (hc : c ≠ 0) : 0 < (ν : ℝ) := by
  by_contra! hn
  have hn0 := le_antisymm hn ν.2
  have h : ∇ F =ᶠ[nhds x] fun _ => 0 := by
    filter_upwards [hs.toIsStandardSelfConcordantOn.isOpen_domain.mem_nhds hx] with y hy
    by_contra hne
    have hd := HasPositiveDefiniteHessianOn.hessian_det_ne_zero_of_mem (f := F) hy
    have hp' := norm_pos (ν := ν) (F := F) hy hd hne
    rw [norm_eq_dual (ν := ν) hy] at hp'
    have hle := barrier_gradient_hessianDualLocalNorm_ofDetNeZero_le_sqrt
      (F := F) (ν := ν) (x := ⟨y,hy⟩) hd
    rw [hn0,Real.sqrt_zero] at hle
    exact hp'.not_ge hle
  have hz : hessian F x = 0 := h.fderiv_eq.trans (fderiv_const_apply (𝕜 := ℝ) (c := (0 : E)))
  have hpos := hp.posdef hx hc
  simp [hz] at hpos

theorem stop_positive {x : E} (hx : x ∈ D) (hc : c ≠ 0)
    (he : 0 < ε) (hb : 0 ≤ β) (hb' : β < 1 / 2) {t : ℝ}
    (ht : barrierPathFollowingStoppingThreshold ν β ε ≤ t) : 0 < t := by
  have hn := parameter_pos_of_ne_zero (ν := ν) (F := F) hx hc
  have h1 : 0 < 1 - β := by linarith
  apply lt_of_lt_of_le _ ht
  rw [barrierPathFollowingStoppingThreshold_def]
  positivity

include hcl

/-- At any positive parameter satisfying the residual criterion the tilted central
path objective attains its minimum. -/
theorem minimizer_of_residual {t : Set.Ici (0 : ℝ)} {x : E} (hx : x ∈ D)
    (hd : (hessian F x).det ≠ 0)
    (ha : barrierPathFollowingResidualNorm F c t x hd ≤ β) (hb : β < 1 / 2) :
    ∃ z : D, IsMinOn (centralPathPenaltyObjective c F t) D (z : E) := by
  let G := centralPathPenaltyObjective c F t
  letI : IsSelfConcordantOnWith D 1 G :=
    centralPathPenaltyObjective_isStandardSelfConcordantOn (ν := ν) (F := F) c t
  letI : HasPositiveDefiniteHessianOn D G := penalty_posdef (ν := ν) c t
  letI : Fact (ClosedConvexFunction (fenchelPrimalExtension D G)) := penalty_closed c t
  have hδ : λ[G; x | hx] ≤ β := (penalty_decrement (ν := ν) c t hx hd).le.trans ha
  exact exists_isMinOn_of_newtonDecrement_lt_inv (Mf := 1) (f := G) hx
    (hδ.trans_lt (by norm_num; linarith))

end BarrierPathFollowingScheme
