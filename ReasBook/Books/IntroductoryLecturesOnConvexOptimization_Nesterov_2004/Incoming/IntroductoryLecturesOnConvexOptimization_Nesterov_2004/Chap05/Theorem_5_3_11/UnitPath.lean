/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Theorem_5_3_11
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Theorem_5_1_16

/-!
# Short steps from a unit penalty center

The ellipsoid epigraphs are unbounded in the positive slack direction and
the barrier itself need not have a minimum. Start instead at the minimum
of the unit penalty objective. The Newton corrections after this preprocessing
step are those of (5.3.25), now starting at t = 1.
-/

open scoped Gradient NewtonDecrement HessianLocalNorm
open InnerProductSpace BarrierPathFollowingScheme

noncomputable section

namespace UnitPenaltyPath

universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {D : Set E} {ν : NNReal} {F : E → ℝ} {c : E}
  [hs : IsSelfConcordantBarrierOnWith D ν F]
  [hp : HasPositiveDefiniteHessianOn D F]
  [hcl : Fact (ClosedConvexFunction (fenchelPrimalExtension D F))]


def beta := pathFollowingCenteringBeta (29 / 100)
def gamma := pathFollowingGammaRadius (29 / 100)

theorem short : IsShortStepBarrierPathFollowingParameters beta gamma := by
  constructor
  · exact ⟨29 / 100, by norm_num, by norm_num, rfl, rfl⟩
  all_goals norm_num [gamma, beta, pathFollowingGammaRadius, pathFollowingCenteringBeta]

/-- A centered iterate, including the invariants needed to perform the next step. -/
structure State (c : E) (F : E → ℝ) (D : Set E) where
  x : D
  t : ℝ
  nonneg : 0 ≤ t
  hd : (hessian F x).det ≠ 0
  centered : barrierPathFollowingResidualNorm F c t x hd ≤ beta

def Next (p q : State c F D) : Prop :=
  q.t = p.t + gamma / barrierPathFollowingObjectiveNorm F c p.x p.hd ∧
  (q.x : E) = (p.x : E) -
    (1 / (1 + selfConcordantNewtonShift .intermediate 1
      (barrierPathFollowingResidualNorm F c q.t p.x p.hd))) •
        (hessian F (p.x : E)).inverse (q.t • c + ∇ F (p.x : E))

/-- The initial point is the exact center of the unit-penalty problem. -/
structure Path (c : E) (F : E → ℝ) (D : Set E) where
  state : ℕ → State c F D
  start : (state 0).t = 1
  minimum : IsMinOn (centralPathPenaltyObjective c F 1) D ((state 0).x : E)
  step : ∀ i, Next (state i) (state (i+1))

include hs in
omit hp hcl in
private theorem shifted (p : State c F D) (hc : c ≠ 0)
    {t : ℝ} (ht : t = p.t + gamma / barrierPathFollowingObjectiveNorm F c p.x p.hd) :
    barrierPathFollowingResidualNorm F c t p.x p.hd ≤ 29 / 100 := by
  let a := hessianDualNormVector F p.x p.hd c
  have ha : 0 < a := norm_pos (ν := ν) p.x.2 p.hd hc
  have hPos := IsSelfConcordantOnWith.hessian_isPositive_of_mem (f := F) 1 p.x.2
  have hsplit : t • c + ∇ F (p.x : E) =
      (p.t • c + ∇ F (p.x : E)) + (gamma / a) • c := by
    rw [ht, add_smul]
    change p.t • c + (gamma / a) • c + ∇ F (p.x : E) = _
    abel
  have hb := p.centered
  unfold barrierPathFollowingResidualNorm at hb ⊢
  rw [hsplit, norm_eq_dual (ν := ν) p.x.2 p.hd, map_add, map_smul]
  refine (hessianDualLocalNorm_ofDetNeZero_add_le hPos p.hd _ _).trans ?_
  have he : beta + gamma = 29 / 100 := by
    unfold beta gamma pathFollowingGammaRadius
    ring
  refine le_trans (add_le_add ?_ ?_) he.le
  · rw [← norm_eq_dual (ν := ν) p.x.2 p.hd]
    exact hb
  · rw [hessianDualLocalNorm_ofDetNeZero_smul, abs_of_pos (div_pos short.gamma_pos ha),
      ← norm_eq_dual (ν := ν) p.x.2 p.hd]
    exact (div_mul_cancel₀ _ ha.ne').le

include hs hp hcl

theorem exists_next (p : State c F D) (hc : c ≠ 0) : ∃ q : State c F D, Next p q := by
  let t := p.t + gamma / barrierPathFollowingObjectiveNorm F c p.x p.hd
  have ht : 0 < t := add_pos_of_nonneg_of_pos p.nonneg
    (div_pos short.gamma_pos (norm_pos (ν := ν) p.x.2 p.hd hc))
  let G := centralPathPenaltyObjective c F t
  letI : IsSelfConcordantOnWith D 1 G :=
    centralPathPenaltyObjective_isStandardSelfConcordantOn (ν := ν) (F := F) c ⟨t,ht.le⟩
  letI : HasPositiveDefiniteHessianOn D G := penalty_posdef (ν := ν) c t
  letI : Fact (ClosedConvexFunction (fenchelPrimalExtension D G)) := penalty_closed c t
  have hd := HasPositiveDefiniteHessianOn.hessian_det_ne_zero_of_mem (f := G) p.x.2
  have hδ : λ[G; (p.x : E) | p.x.2] ≤ 29 / 100 :=
    (penalty_decrement (ν := ν) c t p.x.2 p.hd).le.trans (shifted (ν := ν) p hc rfl)
  have hn : 0 ≤ λ[G; (p.x : E) | p.x.2] := by
    rw [NewtonDecrement.ofPosDefMem_def]
    exact Real.sqrt_nonneg _
  have hl : ((1 : NNRealˣ) : ℝ) * λ[G; (p.x : E) | p.x.2] ≤ 29 / 100 := by simpa using hδ
  have hu : (29 : ℝ) / 100 ≤ 1 / 2 := by norm_num
  obtain ⟨hy, h, _⟩ :=
    selfConcordantNewton_mem_and_decrement_bounds_intermediate (Mf := 1) (f := G)
      p.x.2 (pathFollowingIntermediateSmallness_of_scaled_le_half hn hl hu)
  have hr := h.trans (pathFollowingExplicitIntermediateBound_le_centeringBeta_div hn hl hu)
  rw [show ((1 : NNRealˣ) : ℝ) = 1 by norm_num, div_one] at hr
  have hd' := HasPositiveDefiniteHessianOn.hessian_det_ne_zero_of_mem (f := F) hy
  refine ⟨⟨⟨_, hy⟩, t, ht.le, hd', (penalty_decrement (ν := ν) c t hy hd').ge.trans hr⟩, rfl, ?_⟩
  change selfConcordantNewtonNextPoint G 1 .intermediate (p.x : E) p.x.2 hd =
    (p.x : E) - (1 / (1 + selfConcordantNewtonShift .intermediate 1
      (barrierPathFollowingResidualNorm F c t p.x p.hd))) •
        (hessian F (p.x : E)).inverse (t • c + ∇ F (p.x : E))
  rw [selfConcordantNewtonNextPoint_def]
  have heq : NewtonDecrement.ofDetNeZero 1 G p.x.2 hd =
      barrierPathFollowingResidualNorm F c t p.x p.hd := penalty_decrement (ν := ν) c t p.x.2 p.hd
  rw [heq]
  unfold G
  rw [penalty_gradient (ν := ν) c t p.x.2, penalty_hessian (ν := ν) c t p.x.2]

/-- Existence of a complete path, using the unit-penalty minimization only
once. There is no input orbit or assumed stopping index. -/
theorem exists_path (hc : c ≠ 0) (hD : D.Nonempty)
    (hb : BddBelow (centralPathPenaltyObjective c F 1 '' D)) :
    Nonempty (Path c F D) := by
  let G := centralPathPenaltyObjective c F 1
  letI hG : IsSelfConcordantOnWith D 1 G :=
    centralPathPenaltyObjective_isStandardSelfConcordantOn (ν := ν) (F := F) c ⟨1, by norm_num⟩
  letI : HasPositiveDefiniteHessianOn D G := penalty_posdef (ν := ν) c 1
  letI : Fact (ClosedConvexFunction (fenchelPrimalExtension D G)) := penalty_closed c 1
  obtain ⟨x, hx⟩ := (IsSelfConcordantOnWith.existsUnique_isMinOn_domain_of_bddBelow
    hG hD hb).exists
  have hd := HasPositiveDefiniteHessianOn.hessian_det_ne_zero_of_mem (f := F) x.2
  have hzero : (1 : ℝ) • c + ∇ F (x : E) = 0 :=
    centralPathPenaltyObjective_gradient_eq_zero_at_minimizer
      (ν := ν) (F := F) c ⟨1, by norm_num⟩ (xPath := x) hx
  have hcen : barrierPathFollowingResidualNorm F c 1 x hd ≤ beta := by
    rw [barrierPathFollowingResidualNorm, hzero, hessianDualNormVector_def,
      inner_zero_left, Real.sqrt_zero]
    exact short.beta_nonneg
  let start : State c F D := ⟨x, 1, zero_le_one, hd, hcen⟩
  choose improve hstep using (fun p : State c F D => exists_next (ν := ν) p hc)
  refine ⟨⟨fun i => improve^[i] start, rfl, hx, ?_⟩⟩
  intro i
  rw [Function.iterate_succ_apply']
  exact hstep _

omit hp hcl in
theorem Path.positive (p : Path c F D) (hc : c ≠ 0) (k : ℕ) :
    0 < (p.state k).t := by
  cases k with
  | zero => rw [p.start]; norm_num
  | succ k =>
    rw [(p.step k).1]
    exact add_pos_of_nonneg_of_pos (p.state k).nonneg
      (div_pos short.gamma_pos (norm_pos (ν := ν) (p.state k).x.2 (p.state k).hd hc))

end UnitPenaltyPath

end
