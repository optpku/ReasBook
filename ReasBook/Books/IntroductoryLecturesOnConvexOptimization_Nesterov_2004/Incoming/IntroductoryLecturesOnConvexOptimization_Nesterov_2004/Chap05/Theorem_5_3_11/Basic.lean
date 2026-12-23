/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Definition_5_0_20
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Definition_5_3_4_1
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Definition_5_3_6_1
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Lemma_5_2_2
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Theorem_5_1_13
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Theorem_5_3_10
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Lemma_5_3_2
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Theorem_5_2_1

open scoped Gradient NewtonDecrement

noncomputable section

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The safe explicit logarithmic iteration bound obtained by solving the geometric lower
estimate on the path parameters in the proof of Theorem `5.3.11`, clipped below by `1` to
account for the first positive step after `t₀ = 0`. -/
abbrev barrierPathFollowingTerminationBound
    (ν : NNReal) (β γ ε referenceObjectiveNorm : ℝ) : ℝ :=
  max 1 <|
    1 +
      Real.log
          (((barrierPathFollowingStoppingThreshold ν β ε) * (1 - β) * referenceObjectiveNorm) /
            (γ * (1 - 2 * β))) /
        Real.log (1 + γ / (β + Real.sqrt (ν : ℝ)))

-- Proof sketch: unfold `barrierPathFollowingTerminationBound`.
/-- Expanding `barrierPathFollowingTerminationBound ν β γ ε h` gives the logarithmic complexity
expression obtained by solving the geometric lower bound for `tₖ` against the stopping threshold
`(5.3.29)` using the exact geometric ratio `1 + γ / (β + √ν)`, clipped below by `1`. -/
theorem barrierPathFollowingTerminationBound_def
    (ν : NNReal) (β γ ε referenceObjectiveNorm : ℝ) :
    barrierPathFollowingTerminationBound ν β γ ε referenceObjectiveNorm =
      max (1 : ℝ)
        (1 +
          Real.log
              (((barrierPathFollowingStoppingThreshold ν β ε) * (1 - β) *
                  referenceObjectiveNorm) /
                (γ * (1 - 2 * β))) /
            Real.log (1 + γ / (β + Real.sqrt (ν : ℝ))) ) :=
  rfl

/-- Auxiliary infimum-style notation for the closure objective values of `⟪c, x⟫` on
`closure dom`. The source-facing theorem below uses `IsBarrierPathFollowingOptimalValue` as the
authoritative carrier for the prescribed optimal value `c*`. -/
abbrev barrierPathFollowingOptimalValue
    {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (c : E) (dom : Set E) : ℝ :=
  sInf ((fun x : E ↦ inner ℝ c x) '' closure dom)

/-- The scalar `c*` is the optimal value for minimizing `⟪c, x⟫` over `closure dom` when it is
the greatest lower bound of the closure objective values. This is the source-facing carrier for
Theorem `5.3.11`, which presupposes the optimal value rather than constructing it. -/
def IsBarrierPathFollowingOptimalValue
    {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (c : E) (dom : Set E) (cStar : ℝ) : Prop :=
  IsGLB ((fun x : E ↦ inner ℝ c x) '' closure dom) cStar

/-- Unfolding `IsBarrierPathFollowingOptimalValue c dom cStar` says exactly that `cStar` is the
greatest lower bound of the closure objective values. -/
theorem isBarrierPathFollowingOptimalValue_iff
    {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (c : E) (dom : Set E) (cStar : ℝ) :
    IsBarrierPathFollowingOptimalValue c dom cStar ↔
      IsGLB ((fun x : E ↦ inner ℝ c x) '' closure dom) cStar :=
  Iff.rfl

/-- Helper for Theorem 5.3.11: if `cStar` is the optimal value over `closure dom`, then every
closure point bounds `cStar` from above. -/
theorem optimalObjectiveValue_le_of_mem_closure
    {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (c : E) {dom : Set E} {cStar : ℝ}
    (hcStar : IsBarrierPathFollowingOptimalValue c dom cStar)
    (z : closure dom) :
    cStar ≤ inner ℝ c (z : E) :=
  by
  -- Evaluate the lower-bound component of the `IsGLB` witness at the chosen closure point.
  exact hcStar.1 (by exact ⟨z, z.2, rfl⟩)

/-- Helper for Theorem 5.3.11: every point of `closure dom` bounds
`barrierPathFollowingOptimalValue c dom` from above once the closure objective image is known to
be bounded below, so that the auxiliary infimum notation is mathematically meaningful. -/
theorem barrierPathFollowingOptimalValue_le_of_mem_closure
    {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (c : E) {dom : Set E}
    (hbounded :
      BddBelow ((fun x : E ↦ inner ℝ c x) '' closure dom))
    (z : closure dom) :
    barrierPathFollowingOptimalValue c dom ≤ inner ℝ c (z : E) :=
  by
  -- The closure objective value at `z` is one point of the image defining the infimum.
  exact csInf_le hbounded (by exact ⟨z, z.2, rfl⟩)

/-- The threshold-crossing condition from `(5.3.29)` at the index `N`: before `N` the path
parameter stays below the stopping threshold, and at `N` it reaches that threshold. -/
def pathFollowingThresholdCrossing
    (ν : NNReal) (β ε : ℝ) (t : ℕ → ℝ) (N : ℕ) : Prop :=
  (∀ ⦃k : ℕ⦄, k < N → t k < barrierPathFollowingStoppingThreshold ν β ε) ∧
    barrierPathFollowingStoppingThreshold ν β ε ≤ t N

/-- Unfolding `pathFollowingThresholdCrossing ν β ε t N` recovers the two threshold-crossing
conditions from `(5.3.29)` at the index `N`. -/
theorem pathFollowingThresholdCrossing_iff
    (ν : NNReal) (β ε : ℝ) (t : ℕ → ℝ) (N : ℕ) :
    pathFollowingThresholdCrossing ν β ε t N ↔
      (∀ ⦃k : ℕ⦄, k < N → t k < barrierPathFollowingStoppingThreshold ν β ε) ∧
        barrierPathFollowingStoppingThreshold ν β ε ≤ t N :=
  Iff.rfl

/-- The terminal certificate at the index `N`: the path parameter first crosses the stopping
threshold there, and the corresponding iterate already has objective gap at most `ε`. -/
abbrev pathFollowingTerminalCertificate
    (c : E) (cStar : ℝ) (ν : NNReal) (β ε : ℝ)
    (t : ℕ → ℝ) (x : ℕ → E) (N : ℕ) : Prop :=
  pathFollowingThresholdCrossing ν β ε t N ∧
    inner ℝ c (x N) - cStar ≤ ε

/-- The source-faithful `O(√ν log (‖c‖* / ε))` iteration bound from Theorem `5.3.11`, written
with the standard globalized size `1 + ‖ · ‖` so the bound remains meaningful for every positive
target accuracy `ε`. -/
abbrev barrierPathFollowingIterationComplexityBound
    (ν : NNReal) (ε referenceObjectiveNorm : ℝ) (C : NNRealˣ) (N : ℕ) : Prop :=
  N ≤ ⌈((C : NNReal) : ℝ) *
      (1 + ‖Real.sqrt (ν : ℝ) * Real.log (referenceObjectiveNorm / ε)‖)⌉₊

/-- Unfolding `barrierPathFollowingIterationComplexityBound ν ε referenceObjectiveNorm C N`
recovers the source-faithful positive-constant `O(√ν log (‖c‖* / ε))` carrier used in
Theorem `5.3.11`. -/
theorem barrierPathFollowingIterationComplexityBound_iff
    (ν : NNReal) (ε referenceObjectiveNorm : ℝ) (C : NNRealˣ) (N : ℕ) :
    barrierPathFollowingIterationComplexityBound ν ε referenceObjectiveNorm C N ↔
      N ≤ ⌈((C : NNReal) : ℝ) *
        (1 + ‖Real.sqrt (ν : ℝ) * Real.log (referenceObjectiveNorm / ε)‖)⌉₊ :=
  Iff.rfl

/-- A lower-level explicit output package used in the proof-oriented formulation of Theorem
`5.3.11`: the stopping index is controlled by the Chapter 5 logarithmic ceiling bound, and the
stopping iterate already has objective gap at most `ε` relative to the prescribed optimal value
`c*`. -/
abbrev pathFollowingTerminationOutcome
    (c : E) (cStar : ℝ) (ν : NNReal) (β γ ε referenceObjectiveNorm : ℝ)
    (x : ℕ → E) (N : ℕ) : Prop :=
  N ≤ ⌈barrierPathFollowingTerminationBound ν β γ ε referenceObjectiveNorm⌉₊ ∧
    inner ℝ c (x N) - cStar ≤ ε

/-- The calibrated Chapter 5 short-step side conditions on the path-following parameters. The
parameters `β` and `γ` are required to come from one short-step witness `τ`, so the theorem uses
the genuine Chapter 5 update regime rather than only the weaker scalar inequalities
`0 ≤ β`, `β < 1 / 2`, and `0 < γ`. -/
class IsShortStepBarrierPathFollowingParameters (β γ : ℝ) : Prop where
  /-- Calibration by the scalar parameter of the intermediate Newton step. -/
  calibration : ∃ τ : ℝ, 0 ≤ τ ∧ τ ≤ 1 / 2 ∧
    β = pathFollowingCenteringBeta τ ∧ γ = pathFollowingGammaRadius τ
  /-- The centering parameter is nonnegative. -/
  beta_nonneg : 0 ≤ β
  /-- The centering parameter satisfies the textbook short-step threshold. -/
  beta_lt_half : β < 1 / 2
  /-- The step-size parameter is positive. -/
  gamma_pos : 0 < γ

/-- A proof-oriented stopping certificate for one Chapter 5 path-following scheme. It packages
the calibrated short-step witness together with the auxiliary geometric-growth, central-path, and
terminal-centering witnesses used in the textbook proof of Theorem `5.3.11`. -/
structure BarrierPathFollowingStopSpec
    {dom : Set E} (c : E) (F : E → ℝ) (ν : NNReal)
    [IsSelfConcordantBarrierOnWith dom ν F]
    (xStar : dom) (hxStarH : (fderiv ℝ (∇ F) (xStar : E)).det ≠ 0)
    {x0 : dom} (β γ ε : ℝ)
    (scheme : BarrierPathFollowingScheme c F ν x0 β γ ε) where
  /-- The centering parameter is nonnegative. -/
  beta_nonneg : 0 ≤ β
  /-- The centering parameter satisfies the textbook short-step threshold. -/
  beta_lt_half : β < 1 / 2
  /-- The step-size parameter is positive. -/
  gamma_pos : 0 < γ
  /-- The Chapter 5 short-step calibration witness. -/
  tau : ℝ
  /-- The calibration witness is nonnegative. -/
  tau_nonneg : 0 ≤ tau
  /-- The one-step centering-preservation regime uses `τ ≤ 1 / 2`. -/
  tau_le_half : tau ≤ 1 / 2
  /-- The centering parameter equals the Chapter 5 short-step calibration `β(τ)`. -/
  beta_eq : β = pathFollowingCenteringBeta tau
  /-- The step-size parameter equals the Chapter 5 short-step calibration `γ(τ) = τ - β(τ)`. -/
  gamma_eq : γ = pathFollowingGammaRadius tau
  /-- The source dual reference norm is positive. -/
  referenceObjectiveNorm_pos :
    0 <
      HessianDualLocalNorm.ofDetNeZero F (xStar : E)
        (IsSelfConcordantOnWith.hessian_isPositive_of_mem 1 xStar.2)
        hxStarH
        ((InnerProductSpace.toDual ℝ E) c)
  /-- The textbook geometric lower bound for the path parameters along the method. -/
  hgrowth :
    ∀ k : ℕ, 1 ≤ k →
      (γ * (1 - 2 * β)) /
          ((1 - β) *
              HessianDualLocalNorm.ofDetNeZero F (xStar : E)
                (IsSelfConcordantOnWith.hessian_isPositive_of_mem 1 xStar.2)
                hxStarH
                ((InnerProductSpace.toDual ℝ E) c)) *
          (1 + γ / (β + Real.sqrt (ν : ℝ))) ^ (k - 1) ≤
        scheme.t k
  /-- The stopping path parameter, viewed as a nonnegative scalar. -/
  tStop : Set.Ici (0 : ℝ)
  /-- The stopping path parameter matches the scalar parameter of the raw scheme. -/
  htStop : (tStop : ℝ) = scheme.t scheme.stopIndex
  /-- The stopping path parameter is positive. -/
  htStop_pos : 0 < (tStop : ℝ)
  /-- An exact minimizer of the penalty objective at the stopping parameter. -/
  xPath : dom
  /-- The penalty objective is minimized at `xPath` for the stopping parameter. -/
  hpath : IsMinOn (centralPathPenaltyObjective c F tStop) dom (xPath : E)
  /-- The terminal iterate satisfies the approximate-centering estimate from Theorem `5.3.10`. -/
  happrox_stop :
    HessianDualLocalNorm.ofDetNeZero F (scheme scheme.stopIndex)
        (IsSelfConcordantOnWith.hessian_isPositive_of_mem 1
          (scheme.mem_domain scheme.stopIndex))
        (scheme.hessian_nondegenerate scheme.stopIndex)
        ((InnerProductSpace.toDual ℝ E)
          (scheme.t scheme.stopIndex • c + ∇ F (scheme scheme.stopIndex))) ≤
      β

/-- A stopping certificate carries the short-step scalar parameter conditions used throughout the
Chapter 5 path-following argument. -/
abbrev BarrierPathFollowingStopSpec.shortStepParameters
    {dom : Set E} {ν : NNReal} {F : E → ℝ}
    [IsSelfConcordantBarrierOnWith dom ν F]
    {c : E}
    {xStar : dom} {hxStarH : (fderiv ℝ (∇ F) (xStar : E)).det ≠ 0}
    {x0 : dom} {β γ ε : ℝ}
    {scheme : BarrierPathFollowingScheme c F ν x0 β γ ε}
    (hspec : BarrierPathFollowingStopSpec c F ν xStar hxStarH β γ ε scheme) :
    IsShortStepBarrierPathFollowingParameters β γ where
  calibration := ⟨hspec.tau,hspec.tau_nonneg,hspec.tau_le_half,hspec.beta_eq,hspec.gamma_eq⟩
  beta_nonneg := hspec.beta_nonneg
  beta_lt_half := hspec.beta_lt_half
  gamma_pos := hspec.gamma_pos

namespace BarrierPathFollowingScheme

/-- Helper for Theorem 5.3.11: the Hessian at the prescribed starting point `x₀` is
nondegenerate because the path-following scheme stores that fact at index `0`. -/
theorem hessian_nondegenerate_zero
    {dom : Set E} {ν : NNReal} {F : E → ℝ}
    [IsSelfConcordantBarrierOnWith dom ν F]
    {c : E} {x0 : dom} {β γ ε : ℝ}
    (scheme : BarrierPathFollowingScheme c F ν x0 β γ ε) :
    (fderiv ℝ (∇ F) (x0 : E)).det ≠ 0 := by
  simpa [scheme.x_zero] using scheme.hessian_nondegenerate 0

end BarrierPathFollowingScheme

/-- Helper for Theorem 5.3.11: a positive symmetric operator that has zero quadratic form on a
vector already annihilates that vector. -/
private theorem positiveOperator_apply_eq_zero_of_inner_eq_zero
    {H : E →L[ℝ] E} (hH : H.IsPositive) {v : E}
    (hv : inner ℝ v (H v) = 0) :
    H v = 0 := by
  let B : LinearMap.BilinForm ℝ E := ((innerSL ℝ).comp H).toBilinForm
  have hB_apply (u w : E) : B u w = inner ℝ (H u) w := rfl
  have hB_nonneg : ∀ u : E, 0 ≤ B u u := by
    intro u
    simpa [hB_apply, real_inner_comm] using hH.inner_nonneg_right u
  have hB_symm : LinearMap.IsSymm B := by
    rw [← LinearMap.BilinForm.isSymm_iff]
    rw [LinearMap.BilinForm.isSymm_def]
    intro u w
    rw [hB_apply, hB_apply]
    simpa [real_inner_comm] using hH.isSymmetric u w
  have hv_ker : v ∈ LinearMap.ker B := by
    exact (LinearMap.BilinForm.apply_apply_same_eq_zero_iff B hB_nonneg hB_symm).mp
      (by simpa [hB_apply, real_inner_comm] using hv)
  have hv_zero : B v = 0 := by
    simpa [LinearMap.mem_ker] using hv_ker
  -- Compare the operator output against every test vector through the symmetric bilinear form.
  apply ext_inner_right ℝ
  intro u
  have hu := congrArg (fun L : E →ₗ[ℝ] ℝ ↦ L u) hv_zero
  simpa [hB_apply] using hu

/-- Helper for Theorem 5.3.11: a vanishing Hessian dual norm forces the underlying vector to
vanish because the Hessian is positive and invertible. -/
theorem eq_zero_of_hessianDualNormVector_eq_zero
    {F : E → ℝ} {x v : E}
    (hPos : (hessian F x).IsPositive)
    (hH : (fderiv ℝ (∇ F) x).det ≠ 0)
    (hzero : hessianDualNormVector F x hH v = 0) :
    v = 0 := by
  let H : E →L[ℝ] E := hessian F x
  have hInv : H.IsInvertible := hessian_isInvertible_of_det_ne_zero hH
  have hpair_nonneg : 0 ≤ inner ℝ v (H.inverse v) := by
    calc
      0 ≤ inner ℝ (H.inverse v) (H (H.inverse v)) := hPos.inner_nonneg_right (H.inverse v)
      _ = inner ℝ v (H.inverse v) := by
            rw [hInv.self_apply_inverse, real_inner_comm]
  have hsq :
      hessianDualNormVector F x hH v ^ (2 : ℕ) = inner ℝ v (H.inverse v) := by
    rw [hessianDualNormVector_def]
    simpa [H, pow_two, real_inner_comm] using Real.sq_sqrt hpair_nonneg
  have hpair_zero : inner ℝ v (H.inverse v) = 0 := by
    rw [hzero] at hsq
    exact (by simpa using hsq.symm)
  have hz := positiveOperator_apply_eq_zero_of_inner_eq_zero hPos (v := H.inverse v)
    (by rw [hInv.self_apply_inverse, real_inner_comm]; exact hpair_zero)
  exact (hInv.self_apply_inverse v).symm.trans hz

/-- Helper for Theorem 5.3.11: the Chapter 5 stopping threshold is always nonnegative under the
short-step scalar assumptions. -/
theorem barrierPathFollowingStoppingThreshold_nonneg
    (ν : NNReal) {β ε : ℝ} (epsilon_pos : 0 < ε) (beta_nonneg : 0 ≤ β) (beta_lt_half : β < 1 / 2) :
    0 ≤ barrierPathFollowingStoppingThreshold ν β ε := by
  rw [barrierPathFollowingStoppingThreshold_def]
  refine div_nonneg ?_ epsilon_pos.le
  have hbeta_lt_one : β < 1 := by
    linarith
  have hnum_nonneg :
      0 ≤ (ν : ℝ) + ((β + Real.sqrt (ν : ℝ)) * β) / (1 - β) := by
    have hfrac_nonneg :
        0 ≤ ((β + Real.sqrt (ν : ℝ)) * β) / (1 - β) := by
      refine div_nonneg ?_ (sub_pos.mpr hbeta_lt_one).le
      positivity
    positivity
  exact hnum_nonneg

/-- Helper for Theorem 5.3.11: the prescribed optimal value is `0` when the objective vector
vanishes identically. -/
private theorem optimalValue_eq_zero_of_zeroObjective
    {dom : Set E} {cStar : ℝ}
    (hcStar : IsBarrierPathFollowingOptimalValue (0 : E) dom cStar)
    (x : dom) :
    cStar = 0 := by
  have hupper : cStar ≤ 0 :=
    by simpa using
      (optimalObjectiveValue_le_of_mem_closure (c := (0 : E)) hcStar ⟨x, subset_closure x.2⟩)
  have hlower : 0 ≤ cStar := by
    refine hcStar.2 ?_
    intro y hy
    rcases hy with ⟨z, hz, rfl⟩
    simp
  linarith

/-- Helper for Theorem 5.3.11: if the reference dual norm at the analytic center is zero, then
the actual short-step scheme is forced into the degenerate branch `c = 0`, `tₖ = 0`, and
`stopIndex = 0`. -/
theorem pathFollowing_terminationOutcome_of_zeroReferenceObjectiveNorm
    {dom : Set E} {ν : NNReal} {F : E → ℝ}
    [IsSelfConcordantBarrierOnWith dom ν F]
    (c : E)
    (cStar : ℝ)
    (hcStar : IsBarrierPathFollowingOptimalValue c dom cStar)
    (xStar : dom)
    (hxStarH : (fderiv ℝ (∇ F) (xStar : E)).det ≠ 0)
    {x0 : dom} {β γ ε : ℝ}
    (hshort : IsShortStepBarrierPathFollowingParameters β γ)
    (scheme : BarrierPathFollowingScheme c F ν x0 β γ ε)
    (href0 : barrierPathFollowingObjectiveNorm F c (xStar : E) hxStarH = 0) :
    pathFollowingTerminationOutcome
      c cStar ν β γ ε
      (barrierPathFollowingObjectiveNorm F c (xStar : E) hxStarH)
      scheme scheme.stopIndex := by
  have hc_zero : c = 0 := by
    apply eq_zero_of_hessianDualNormVector_eq_zero
      (IsSelfConcordantOnWith.hessian_isPositive_of_mem 1 xStar.2) hxStarH
    simpa [barrierPathFollowingObjectiveNorm_def] using href0
  have ht_zero : ∀ k : ℕ, scheme.t k = 0 := by
    intro k
    induction k with
    | zero =>
        exact scheme.t_zero
    | succ k ih =>
        -- Route correction: once `c = 0`, the scalar update adds `γ / 0 = 0` at every step.
        have hobj_zero :
            barrierPathFollowingObjectiveNorm F c (scheme k) (scheme.hessian_nondegenerate k) = 0 := by
          subst hc_zero
          simp [barrierPathFollowingObjectiveNorm_def, hessianDualNormVector_def]
        rw [scheme.t_step, ih, hobj_zero]
        simp
  have hthreshold_nonneg :
      0 ≤ barrierPathFollowingStoppingThreshold ν β ε :=
    barrierPathFollowingStoppingThreshold_nonneg ν scheme.epsilon_pos
      hshort.beta_nonneg hshort.beta_lt_half
  have hthreshold_eq_zero : barrierPathFollowingStoppingThreshold ν β ε = 0 := by
    have hstop_nonpos : barrierPathFollowingStoppingThreshold ν β ε ≤ 0 := by
      simpa [ht_zero scheme.stopIndex] using scheme.stop_condition
    exact le_antisymm hstop_nonpos hthreshold_nonneg
  have hstopIndex_zero : scheme.stopIndex = 0 := by
    by_cases hN : scheme.stopIndex = 0
    · exact hN
    · have hcont0 : scheme.t 0 < barrierPathFollowingStoppingThreshold ν β ε :=
        scheme.continue_condition (k := 0) (Nat.pos_of_ne_zero hN)
      rw [scheme.t_zero, hthreshold_eq_zero] at hcont0
      linarith
  have hcStar_zero : cStar = 0 := by
    subst hc_zero
    exact optimalValue_eq_zero_of_zeroObjective (dom := dom) hcStar xStar
  constructor
  · -- Once the degenerate branch forces `stopIndex = 0`, the ceiling bound is automatic.
    simpa [hstopIndex_zero, href0] using (Nat.zero_le
      ⌈barrierPathFollowingTerminationBound ν β γ ε 0⌉₊)
  · -- The objective vector and optimal value both vanish in the degenerate branch.
    simpa [hstopIndex_zero, hc_zero, hcStar_zero] using scheme.epsilon_pos.le


end
