/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Theorem_5_3_11.Index
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Theorem_5_3_11.Gap
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Theorem_5_3_11.Growth

open scoped Gradient NewtonDecrement

noncomputable section

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Lower-level certificate-to-outcome bridge for Theorem 5.3.11: a packaged stopping
certificate for one Chapter 5 path-following scheme implies the explicit stopping-index and
objective-gap conclusion used in the proof layer. -/
private theorem pathFollowing_terminationOutcome_of_stopSpec
    {dom : Set E} {ν : NNReal} {F : E → ℝ}
    [IsSelfConcordantBarrierOnWith dom ν F]
    (c : E)
    (cStar : ℝ)
    (hcStar : IsBarrierPathFollowingOptimalValue c dom cStar)
    (xStar : dom)
    (hxStarH : (fderiv ℝ (∇ F) (xStar : E)).det ≠ 0)
    {x0 : dom} {β γ ε : ℝ}
    (scheme : BarrierPathFollowingScheme c F ν x0 β γ ε)
    (hspec : BarrierPathFollowingStopSpec c F ν xStar hxStarH β γ ε scheme) :
    pathFollowingTerminationOutcome
      c cStar ν β γ ε
      (barrierPathFollowingObjectiveNorm F c (xStar : E) hxStarH)
      scheme scheme.stopIndex :=
  by
  constructor
  · rw [barrierPathFollowingObjectiveNorm,
      BarrierPathFollowingScheme.norm_eq_dual (ν := ν) xStar.2]
    exact
      pathFollowing_stopIndex_le_natCeil_terminationBound
        c xStar hxStarH scheme.t scheme.stopIndex
        scheme.epsilon_pos hspec.beta_nonneg hspec.beta_lt_half hspec.gamma_pos
        hspec.referenceObjectiveNorm_pos
        scheme.continue_condition scheme.stop_condition hspec.hgrowth
  · -- Route correction: consume the GLB-based terminal-gap theorem rather than rebuilding the
    -- closure comparison inside this certificate wrapper.
    exact
      pathFollowing_objectiveGap_le_epsilon
        c cStar hcStar
        scheme.t scheme scheme.mem_domain scheme.hessian_nondegenerate scheme.stopIndex
        scheme.epsilon_pos hspec.beta_nonneg hspec.beta_lt_half
        hspec.tStop hspec.htStop hspec.htStop_pos hspec.xPath hspec.hpath
        scheme.stop_condition hspec.happrox_stop

/-- Theorem 5.3.11: for every positive target accuracy `ε`, the Chapter 5 short-step
path-following method `(5.3.29)` for a `ν`-self-concordant barrier terminates at its stopping
index with the explicit logarithmic ceiling bound recorded in
`pathFollowingTerminationOutcome`; moreover, the stopping iterate `x_N` already satisfies
`⟪c, x_N⟫ - c* ≤ ε`. The theorem is stated for a genuine Chapter 5 short-step orbit with the
calibrated parameter witness `IsShortStepBarrierPathFollowingParameters β γ`, and the reference
objective norm in the logarithmic bound is taken at the prescribed analytic center of the barrier
domain. -/
theorem pathFollowing_terminationOutcome
    {dom : Set E} {ν : NNReal} {F : E → ℝ}
    [IsSelfConcordantBarrierOnWith dom ν F]
    [HasPositiveDefiniteHessianOn dom F]
    [Fact (ClosedConvexFunction (fenchelPrimalExtension dom F))]
    (c : E)
    (cStar : ℝ)
    (hcStar : IsBarrierPathFollowingOptimalValue c dom cStar)
    (xStar : dom)
    (hcenter : IsMinOn F dom (xStar : E))
    (hxStarH : (fderiv ℝ (∇ F) (xStar : E)).det ≠ 0)
    {x0 : dom} {β γ ε : ℝ}
    (hshort : IsShortStepBarrierPathFollowingParameters β γ)
    (scheme : BarrierPathFollowingScheme c F ν x0 β γ ε) :
    pathFollowingTerminationOutcome
      c cStar ν β γ ε
      (barrierPathFollowingObjectiveNorm F c (xStar : E) hxStarH)
      scheme scheme.stopIndex :=
  by
  by_cases hc : c = 0
  · apply pathFollowing_terminationOutcome_of_zeroReferenceObjectiveNorm
      c cStar hcStar xStar hxStarH hshort scheme
    simp [hc,barrierPathFollowingObjectiveNorm,hessianDualNormVector]
  have happ := scheme.toOrbit.centered hc hshort scheme.stopIndex
  have ht := BarrierPathFollowingScheme.stop_positive (ν := ν) (F := F) xStar.2 hc
    scheme.epsilon_pos hshort.beta_nonneg hshort.beta_lt_half scheme.stop_condition
  let t : Set.Ici (0 : ℝ) := ⟨scheme.t scheme.stopIndex,ht.le⟩
  obtain ⟨z,hm⟩ := BarrierPathFollowingScheme.minimizer_of_residual
    (ν := ν) (F := F) (t := t) (c := c)
    (scheme.mem_domain _) (scheme.hessian_nondegenerate scheme.stopIndex) happ hshort.beta_lt_half
  obtain ⟨τ,hτ,hu,hβ,hγ⟩ := hshort.calibration
  have he := BarrierPathFollowingScheme.norm_eq_dual (ν := ν)
    (F := F) (v := c) xStar.2 hxStarH
  have hpos := BarrierPathFollowingScheme.norm_pos (ν := ν) (F := F) xStar.2 hxStarH hc
  have hgrowth := scheme.toOrbit.geometric_lower xStar hcenter hxStarH hc hshort
  rw [he] at hpos hgrowth
  change barrierPathFollowingResidualNorm F c (scheme.t scheme.stopIndex)
    (scheme.x scheme.stopIndex) (scheme.hessian_nondegenerate scheme.stopIndex) ≤ β at happ
  unfold barrierPathFollowingResidualNorm at happ
  rw [BarrierPathFollowingScheme.norm_eq_dual (ν := ν) (scheme.mem_domain _)] at happ
  exact pathFollowing_terminationOutcome_of_stopSpec c cStar hcStar xStar hxStarH scheme
    ⟨hshort.beta_nonneg,hshort.beta_lt_half,hshort.gamma_pos,τ,hτ,hu,hβ,hγ,
      hpos,hgrowth,t,rfl,ht,z,hm,happ⟩

/-- Proof-oriented raw-form companion for the Chapter 5 path-following stopping theorem: under the
explicit method recursion, geometric-growth, and terminal approximate-centering estimates used in
the textbook proof, an analytic-center reference point and any prescribed optimizer in
`closure dom` yield the combined stopping-index and objective-gap estimate for the given Chapter 5
method orbit. -/
theorem pathFollowing_stopIndex_le_natCeil_terminationBound_and_objectiveGap_le_epsilon
    {dom : Set E} {ν : NNReal} {F : E → ℝ}
    [IsSelfConcordantBarrierOnWith dom ν F]
    [HasPositiveDefiniteHessianOn dom F]
    [Fact (ClosedConvexFunction (fenchelPrimalExtension dom F))]
    (c : E)
    (xStar : dom)
    (hcenter : IsMinOn F dom (xStar : E))
    (hxStarH : (fderiv ℝ (∇ F) (xStar : E)).det ≠ 0)
    (xOpt : closure dom)
    (hopt : ∀ y : closure dom, inner ℝ c (xOpt : E) ≤ inner ℝ c (y : E))
    {β γ ε : ℝ}
    (t : ℕ → ℝ)
    (x : ℕ → E)
    (mem_domain : ∀ k : ℕ, x k ∈ dom)
    (hessian_nondegenerate : ∀ k : ℕ, (fderiv ℝ (∇ F) (x k)).det ≠ 0)
    (stopIndex : ℕ)
    (epsilon_pos : 0 < ε)
    (beta_nonneg : 0 ≤ β)
    (beta_lt_half : β < 1 / 2)
    (hγ_pos : 0 < γ)
    (ht_zero : t 0 = 0)
    (ht_step :
      ∀ k : ℕ,
        t (k + 1) =
          t k + γ / barrierPathFollowingObjectiveNorm F c (x k) (hessian_nondegenerate k))
    (hcontinue :
      ∀ ⦃k : ℕ⦄, k < stopIndex → t k < barrierPathFollowingStoppingThreshold ν β ε)
    (hstop : barrierPathFollowingStoppingThreshold ν β ε ≤ t stopIndex)
    (hgrowth :
      ∀ k : ℕ, 1 ≤ k →
        (γ * (1 - 2 * β)) /
            ((1 - β) *
                HessianDualLocalNorm.ofDetNeZero F (xStar : E)
                  (IsSelfConcordantOnWith.hessian_isPositive_of_mem 1 xStar.2)
                hxStarH
                ((InnerProductSpace.toDual ℝ E) c)) *
            (1 + γ / (β + Real.sqrt (ν : ℝ))) ^ (k - 1) ≤
          t k)
    (happrox_stop :
      HessianDualLocalNorm.ofDetNeZero F (x stopIndex)
          (IsSelfConcordantOnWith.hessian_isPositive_of_mem 1
            (mem_domain stopIndex))
          (hessian_nondegenerate stopIndex)
          ((InnerProductSpace.toDual ℝ E)
            (t stopIndex • c + ∇ F (x stopIndex))) ≤
        β) :
    stopIndex ≤
      ⌈barrierPathFollowingTerminationBound ν β γ ε
        (HessianDualLocalNorm.ofDetNeZero F (xStar : E)
          (IsSelfConcordantOnWith.hessian_isPositive_of_mem 1 xStar.2) hxStarH
          ((InnerProductSpace.toDual ℝ E) c))⌉₊ ∧
      inner ℝ c (x stopIndex) - inner ℝ c (xOpt : E) ≤ ε :=
  by
  by_cases hc : c = 0
  · subst c
    have hzero (k : ℕ) : t k = 0 := by
      induction k with
      | zero => exact ht_zero
      | succ k ih =>
        rw [ht_step,ih]
        simp [barrierPathFollowingObjectiveNorm,hessianDualNormVector]
    have hN : stopIndex = 0 := by
      by_contra! hne
      have h := hcontinue (Nat.pos_of_ne_zero hne)
      rw [hzero] at h hstop
      exact h.not_ge hstop
    constructor
    · rw [hN]
      exact Nat.zero_le _
    · simpa using epsilon_pos.le
  have hpos := BarrierPathFollowingScheme.norm_pos (ν := ν) (F := F) xStar.2 hxStarH hc
  rw [BarrierPathFollowingScheme.norm_eq_dual (ν := ν) xStar.2] at hpos
  refine ⟨pathFollowing_stopIndex_le_natCeil_terminationBound c xStar hxStarH t stopIndex
    epsilon_pos beta_nonneg beta_lt_half hγ_pos hpos hcontinue hstop hgrowth,?_⟩
  have ht := BarrierPathFollowingScheme.stop_positive (ν := ν) (F := F) xStar.2 hc
    epsilon_pos beta_nonneg beta_lt_half hstop
  let u : Set.Ici (0 : ℝ) := ⟨t stopIndex,ht.le⟩
  have hu : barrierPathFollowingResidualNorm F c u (x stopIndex)
      (hessian_nondegenerate stopIndex) ≤ β := by
    rw [barrierPathFollowingResidualNorm,
      BarrierPathFollowingScheme.norm_eq_dual (ν := ν) (mem_domain stopIndex)]
    exact happrox_stop
  obtain ⟨z,hm⟩ := BarrierPathFollowingScheme.minimizer_of_residual
    (ν := ν) (F := F) (t := u) (c := c) (mem_domain stopIndex)
    (hessian_nondegenerate stopIndex) hu beta_lt_half
  exact pathFollowing_objectiveGap_le_epsilon_of_optimalPoint c xOpt hopt t x mem_domain
    hessian_nondegenerate stopIndex epsilon_pos beta_nonneg beta_lt_half
    u rfl ht z hm hstop happrox_stop

/-- For the actual update equations, a nonzero objective guarantees existence of a
first crossing. The stopping index is an output. A zero objective is already optimal
before any update, so the division by its norm is unnecessary in that case. -/
theorem BarrierPathFollowingOrbit.exists_first_crossing
    {D : Set E} {ν : NNReal} {F : E → ℝ}
    [IsSelfConcordantBarrierOnWith D ν F] [HasPositiveDefiniteHessianOn D F]
    [Fact (ClosedConvexFunction (fenchelPrimalExtension D F))]
    {c : E} (hc : c ≠ 0) {cStar : ℝ} (hcStar : IsBarrierPathFollowingOptimalValue c D cStar)
    (xStar : D) (hm : IsMinOn F D (xStar : E))
    (hd : (hessian F (xStar : E)).det ≠ 0) {x₀ : D} {β γ ε : ℝ}
    (hs : IsShortStepBarrierPathFollowingParameters β γ) (he : 0 < ε)
    (p : BarrierPathFollowingOrbit c F ν x₀ β γ) :
    ∃ N : ℕ, pathFollowingThresholdCrossing ν β ε p.t N ∧
      pathFollowingTerminationOutcome c cStar ν β γ ε
        (barrierPathFollowingObjectiveNorm F c xStar hd) p.x N := by
  classical
  let H := barrierPathFollowingStoppingThreshold ν β ε
  let b := hessianDualNormVector F (xStar : E) hd c
  let a := γ * (1 - 2 * β) / ((1 - β) * b)
  let q := 1 + γ / (β + Real.sqrt (ν : ℝ))
  have hb : 0 < b := BarrierPathFollowingScheme.norm_pos (ν := ν) xStar.2 hd hc
  have hu := hs.beta_lt_half
  have hβ := hs.beta_nonneg
  have hg := hs.gamma_pos
  have hν := BarrierPathFollowingScheme.parameter_pos_of_ne_zero (ν := ν) (F := F) xStar.2 hc
  have h1 : 0 < 1 - β := by linarith
  have h2 : 0 < 1 - 2 * β := by linarith
  have ha : 0 < a := by unfold a; positivity
  have hq : 1 < q := lt_add_of_pos_right _ (by positivity)
  obtain ⟨j,hj⟩ := pow_unbounded_of_one_lt (H / a) hq
  have hex : ∃ n, H ≤ p.t n := by
    have hstep : a * q ^ j ≤ p.t (j+1) := p.geometric_lower xStar hm hd hc hs (j+1) (by omega)
    refine ⟨j+1,le_trans ?_ hstep⟩
    rw [mul_comm]
    exact ((div_lt_iff₀ ha).mp hj).le
  let N := Nat.find hex
  have hfirst : pathFollowingThresholdCrossing ν β ε p.t N :=
    ⟨fun _ hk => lt_of_not_ge (Nat.find_min hex hk),Nat.find_spec hex⟩
  let scheme : BarrierPathFollowingScheme c F ν x₀ β γ ε :=
    ⟨p.t,p.x,p.mem_domain,p.hessian_nondegenerate,by linarith,he,p.t_zero,p.x_zero,
      p.initial_centering,p.t_step,p.x_step,N,hfirst.1,hfirst.2⟩
  exact ⟨N,hfirst,pathFollowing_terminationOutcome c cStar hcStar xStar hm hd hs scheme⟩

/-- Early exit at the initial point when the objective is identically zero. -/
theorem barrierPathFollowing_early_exit_zero
    {D : Set E} {F : E → ℝ} (ν : NNReal) {cStar : ℝ}
    (hcStar : IsBarrierPathFollowingOptimalValue (0 : E) D cStar)
    (xStar : D) (hd : (hessian F (xStar : E)).det ≠ 0)
    (β γ : ℝ) {ε : ℝ} (he : 0 < ε) (x : ℕ → E) :
    pathFollowingTerminationOutcome 0 cStar ν β γ ε
      (barrierPathFollowingObjectiveNorm F 0 xStar hd) x 0 := by
  have h : 0 ≤ cStar := by
    apply hcStar.2
    rintro _ ⟨y,_,rfl⟩
    simp
  exact ⟨Nat.zero_le _,by simp; linarith⟩

end
