/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Order.Filter.Extr
import SunYuanOptimizationTheoryMethods.Chapter01.Definition_1_5_extra_2.Rate
import SunYuanOptimizationTheoryMethods.Chapter01.Theorem_1_4_6
import SunYuanOptimizationTheoryMethods.Chapter01.Theorem_1_3_19
import SunYuanOptimizationTheoryMethods.Chapter02.Theorem_2_2_8.ConvergenceRates
import SunYuanOptimizationTheoryMethods.Chapter03.Definition_3_1_extra_1
import SunYuanOptimizationTheoryMethods.Chapter03.Theorem_3_1_2
import SunYuanOptimizationTheoryMethods.Chapter03.Theorem_3_4_4

noncomputable section

open Filter

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Helper for Chapter03 Theorem 3.1.6: at a `C²` point, the diagonal second iterated
Fréchet derivative agrees with pairing the derivative of `gradient f` against the same
direction. -/
lemma iteratedFDerivDiag_eq_inner_fderivGradient_of_contDiffAt
    {f : E → ℝ} {x y : E}
    (hContDiffAt : ContDiffAt ℝ 2 f x) :
    (iteratedFDeriv ℝ 2 f x) ![y, y] = inner ℝ y ((fderiv ℝ (gradient f) x) y) := by
  let T : StrongDual ℝ E →L[ℝ] E :=
    ((InnerProductSpace.toDual ℝ E).symm).toContinuousLinearEquiv.toContinuousLinearMap
  -- Differentiate `fderiv ℝ f` once and transport it through the Riesz map defining
  -- `gradient`.
  have hfdContDiffAt : ContDiffAt ℝ 1 (fderiv ℝ f) x :=
    hContDiffAt.fderiv_right (m := 1) (by norm_num)
  have hfderiv : HasFDerivAt (fun z ↦ fderiv ℝ f z) (fderiv ℝ (fderiv ℝ f) x) x :=
    (hfdContDiffAt.differentiableAt (by norm_num)).hasFDerivAt
  have hcomp0 := T.hasFDerivAt.comp x hfderiv
  have hcomp :
      HasFDerivAt
        (fun z ↦ ((InnerProductSpace.toDual ℝ E).symm) (fderiv ℝ f z))
        (T.comp (fderiv ℝ (fderiv ℝ f) x)) x := by
    convert hcomp0 using 1
    ext z
    rfl
  have hgradFn :
      gradient f = fun z ↦ ((InnerProductSpace.toDual ℝ E).symm) (fderiv ℝ f z) := by
    funext z
    rfl
  have hgrad :
      fderiv ℝ (gradient f) x = T.comp (fderiv ℝ (fderiv ℝ f) x) := by
    rw [hgradFn]
    exact hcomp.fderiv
  calc
    (iteratedFDeriv ℝ 2 f x) ![y, y]
        = ((fderiv ℝ (fderiv ℝ f) x) y) y := by
            simpa using
              iteratedFDeriv_two_apply
                (𝕜 := ℝ) (E := E) (F := ℝ) f x (![y, y] : Fin 2 → E)
    _ = inner ℝ y ((fderiv ℝ (gradient f) x) y) := by
      rw [hgrad, ContinuousLinearMap.comp_apply, real_inner_comm]
      change
        ((fderiv ℝ (fderiv ℝ f) x) y) y =
          inner ℝ
            (((InnerProductSpace.toDual ℝ E).symm) ((fderiv ℝ (fderiv ℝ f) x) y))
            y
      have hEval :
          inner ℝ
              (((InnerProductSpace.toDual ℝ E).symm) ((fderiv ℝ (fderiv ℝ f) x) y))
              y =
            ((fderiv ℝ (fderiv ℝ f) x) y) y := by
        exact
          congrArg
            (fun φ : StrongDual ℝ E => φ y)
            ((InnerProductSpace.toDual ℝ E).apply_symm_apply ((fderiv ℝ (fderiv ℝ f) x) y))
      exact hEval.symm

/-- Helper for Chapter03 Theorem 3.1.6: if a fixed trial step from `xStar` stays inside the
local `C²` ball, then the corresponding steepest-descent objective gap is continuous at
`xStar`. -/
lemma continuousAt_steepestDescent_trial_gap_onBall
    (f : E → ℝ)
    {xStar : E}
    {ε : ℝ}
    (hC2 : ContDiffOn ℝ 2 f (Metric.ball xStar ε))
    (hC1At : ContDiffAt ℝ 1 f xStar)
    (τ : ℝ) :
    (hStepInside : steepestDescentStep f xStar τ ∈ Metric.ball xStar ε) →
    ContinuousAt (fun y : E ↦ f (steepestDescentStep f y τ) - f y) xStar := by
  intro hStepInside
  -- Continuity of `gradient` at `xStar` gives continuity of the steepest-descent update map.
  have hGradAux :
      ContinuousAt
        (fun y : E ↦ (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ f y))
        xStar :=
    (InnerProductSpace.toDual ℝ E).symm.continuousAt.comp
      (hC1At.continuousAt_fderiv one_ne_zero)
  have hGrad : ContinuousAt (gradient f) xStar := by
    change
      ContinuousAt
        (fun y : E ↦ (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ f y))
        xStar
    exact hGradAux
  have hStep :
      ContinuousAt (fun y : E ↦ steepestDescentStep f y τ) xStar := by
    have hStepAux : ContinuousAt (fun y : E ↦ y + τ • (-gradient f y)) xStar :=
      continuousAt_id.add ((hGrad.neg).const_smul τ)
    simpa [steepestDescentStep, steepestDescentDirection] using hStepAux
  have hBallCont :
      ContinuousAt f (steepestDescentStep f xStar τ) := by
    exact hC2.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds hStepInside)
  have hPullback : ContinuousAt (fun y : E ↦ f (steepestDescentStep f y τ)) xStar := by
    exact ContinuousAt.comp hBallCont hStep
  -- The trial-gap map is the difference of the pulled-back objective and the base objective.
  exact hPullback.sub hC1At.continuousAt

/-- Helper for Chapter03 Theorem 3.1.6: if `gradient f xStar ≠ 0`, then one fixed positive
steepest-descent trial step yields a uniform objective decrease on a neighborhood of `xStar`
inside a `C²` ball. -/
lemma eventually_trial_step_decrease_of_gradient_ne_zero_onBall
    (f : E → ℝ)
    {xStar : E}
    {ε : ℝ}
    (hε : 0 < ε)
    (hC2 : ContDiffOn ℝ 2 f (Metric.ball xStar ε))
    (hGradNe : gradient f xStar ≠ 0) :
    ∃ τ > 0, ∃ η > 0, ∀ᶠ y in nhds xStar, f (steepestDescentStep f y τ) ≤ f y - η := by
  have hC1At : ContDiffAt ℝ 1 f xStar := by
    exact
      (show ContDiffAt ℝ 1 f xStar from
        (hC2.contDiffAt (Metric.ball_mem_nhds xStar hε)).of_le (by norm_num))
  -- A nonzero gradient produces one strictly improving trial step at the limit point.
  have hDescent :
      IsDescentDirectionAt f xStar (steepestDescentDirection f xStar) :=
    steepestDescentDirection_isDescentDirection f xStar hGradNe
  obtain ⟨δ, hδpos, hLocalDecrease⟩ := hDescent.exists_localDecrease_lineSearchObjective
  let ρ : ℝ := ε / (2 * (‖gradient f xStar‖ + 1))
  have hρpos : 0 < ρ := by
    dsimp [ρ]
    positivity
  let τ : ℝ := min (δ / 2) ρ
  have hτpos : 0 < τ := by
    dsimp [τ]
    exact lt_min (by linarith) hρpos
  have hτlt : τ < δ := by
    dsimp [τ]
    exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hτleρ : τ ≤ ρ := by
    dsimp [τ]
    exact min_le_right _ _
  have hDecreaseAt :
      f (steepestDescentStep f xStar τ) < f xStar := by
    simpa [LineSearch.profile_apply, LineSearch.profile_zero, steepestDescentStep] using
      hLocalDecrease τ hτpos hτlt
  let g : E → ℝ := fun y ↦ f (steepestDescentStep f y τ) - f y
  have hStepInside : steepestDescentStep f xStar τ ∈ Metric.ball xStar ε := by
    have hnorm :
        ‖steepestDescentStep f xStar τ - xStar‖ <
          ε := by
      have hτnonneg : 0 ≤ τ := hτpos.le
      calc
        ‖steepestDescentStep f xStar τ - xStar‖
            = ‖τ • steepestDescentDirection f xStar‖ := by
                simp [steepestDescentStep, sub_eq_add_neg, add_comm, add_left_comm]
        _ = |τ| * ‖gradient f xStar‖ := by
              simp [steepestDescentDirection, norm_smul]
        _ ≤ τ * (‖gradient f xStar‖ + 1) := by
              rw [abs_of_nonneg hτnonneg]
              nlinarith [norm_nonneg (gradient f xStar)]
        _ ≤ ρ * (‖gradient f xStar‖ + 1) := by
              gcongr
        _ = ε / 2 := by
              have hden : 2 * (‖gradient f xStar‖ + 1) ≠ 0 := by positivity
              dsimp [ρ]
              field_simp [hden]
        _ < ε := by linarith
    simpa [Metric.mem_ball, dist_eq_norm] using hnorm
  have hgContAt : ContinuousAt g xStar := by
    simpa [g] using
      continuousAt_steepestDescent_trial_gap_onBall f hC2 hC1At τ hStepInside
  have hgNeg : g xStar < 0 := by
    dsimp [g]
    linarith
  let η : ℝ := -g xStar / 2
  have hηpos : 0 < η := by
    dsimp [η]
    linarith
  have hGapEventually : ∀ᶠ y in nhds xStar, g y < -η := by
    have hConst : ContinuousAt (fun _ : E ↦ (-η : ℝ)) xStar := continuousAt_const
    have hPoint : g xStar < (-η : ℝ) := by
      dsimp [η]
      linarith
    exact hgContAt.eventually_lt hConst hPoint
  refine ⟨τ, hτpos, η, hηpos, ?_⟩
  refine hGapEventually.mono ?_
  intro y hy
  -- Rewriting the strict gap yields the uniform decrease inequality.
  dsimp [g] at hy ⊢
  linarith

/-- Helper for Chapter03 Theorem 3.1.6: a convergent steepest-descent sequence inside a local
`C²` ball has a stationary limit point. -/
lemma stationary_of_tendsto_steepestDescent_of_contDiffOnBall
    (f : E → ℝ)
    (x : ℕ → E)
    (α : ℕ → ℝ)
    (xStar : E)
    {ε : ℝ}
    (hε : 0 < ε)
    (hC2 : ContDiffOn ℝ 2 f (Metric.ball xStar ε))
    (hSeq : IsSteepestDescentSequence f x α)
    (hTendsto : Tendsto x atTop (nhds xStar)) :
    IsStationaryPoint f xStar := by
  have hC1At : ContDiffAt ℝ 1 f xStar := by
    exact
      (show ContDiffAt ℝ 1 f xStar from
        (hC2.contDiffAt (Metric.ball_mem_nhds xStar hε)).of_le (by norm_num))
  rw [isStationaryPoint_iff]
  refine ⟨?_, ?_⟩
  · -- A nonstationary limit point would force a fixed objective drop on a tail, contradicting
    -- convergence of the objective values.
    by_contra hGradNe
    obtain ⟨τ, hτpos, η, hηpos, hTrialDecrease⟩ :=
      eventually_trial_step_decrease_of_gradient_ne_zero_onBall f hε hC2 hGradNe
    have hAntitone : Antitone (fun k : ℕ ↦ f (x k)) :=
      steepestDescent_value_antitone f x α hSeq
    have hAlong :
        ∀ᶠ k in atTop, f (steepestDescentStep f (x k) τ) ≤ f (x k) - η := by
      exact hTendsto.eventually hTrialDecrease
    have hDecrease :
        ∀ᶠ k in atTop, f (x (k + 1)) ≤ f (x k) - η := by
      refine hAlong.mono ?_
      intro k hk
      have hExactChoice :
          f (x (k + 1)) ≤ f (steepestDescentStep f (x k) τ) := by
        have hOpt := (hSeq.exactLineSearch k).optimal (α := τ) (le_of_lt hτpos)
        rw [LineSearch.profile_apply, LineSearch.profile_apply] at hOpt
        have hStepChoice :
            f (steepestDescentStep f (x k) (α k)) ≤
              f (steepestDescentStep f (x k) τ) := by
          simpa [steepestDescentStep] using hOpt
        simpa [hSeq.update k] using hStepChoice
      exact hExactChoice.trans hk
    have hValueTendsto :
        Tendsto (fun k ↦ f (x k)) atTop (nhds (f xStar)) := by
      exact hC1At.continuousAt.tendsto.comp hTendsto
    have hValueTendstoTail :
        Tendsto (fun k ↦ f (x (k + 1))) atTop (nhds (f xStar)) := by
      exact (tendsto_add_atTop_iff_nat 1).2 hValueTendsto
    have hRightTendsto :
        Tendsto (fun k ↦ f (x k) - η) atTop (nhds (f xStar - η)) := by
      exact hValueTendsto.sub tendsto_const_nhds
    have hStrictEventually :
        ∀ᶠ k in atTop, f (x k) - η < f (x (k + 1)) := by
      have hSep : f xStar - η < f xStar := by
        linarith
      exact hRightTendsto.eventually_lt hValueTendstoTail hSep
    have hContradiction : ∀ᶠ k in (atTop : Filter ℕ), False := by
      filter_upwards [hStrictEventually, hDecrease] with k hkStrict hkLe
      exact not_lt_of_ge hkLe hkStrict
    rcases hContradiction.exists_forall_of_atTop with ⟨k0, hk0⟩
    exact hk0 k0 le_rfl
  · -- Local `C²` regularity gives differentiability at the limit point.
    exact hC1At.differentiableAt_one

/-- Helper for Chapter03 Theorem 3.1.6: a nonnegative `Q`-linear majorant on a shifted tail
forces a geometric tail bound for the original sequence. -/
lemma tailGeometricBound_of_nonnegQLinearMajorant
    {F : Type*}
    [NormedAddCommGroup F]
    {x : ℕ → F}
    {xStar : F}
    {N : ℕ}
    {q : ℕ → ℝ}
    (hMajorant : IsNonnegErrorMajorant (fun n ↦ x (N + n)) xStar q)
    (hq : HasQLinearConvergenceTo q 0) :
    ∃ Nq : ℕ, ∃ β > 0, β < 1 ∧ ∀ n : ℕ, ‖x (N + Nq + n) - xStar‖ ≤ q Nq * β ^ n := by
  rcases hq with ⟨β, hβ1, hβOrder⟩
  obtain ⟨γ, hβγ, hγ1⟩ := exists_between hβ1
  have hγ0 : 0 < γ := lt_trans hβOrder.beta_pos hβγ
  have hqNonneg : ∀ k : ℕ, 0 ≤ q k := hMajorant.1
  -- On a tail the scalar majorant ratio is bounded by a fixed `γ < 1`.
  have hratioEvent :
      ∀ᶠ k in atTop, qErrorRatio q 0 1 k < γ :=
    hβOrder.ratio_tendsto.eventually (Iio_mem_nhds hβγ)
  have hnonzeroEvent : ∀ᶠ k in atTop, q k ≠ 0 := hβOrder.eventually_ne
  rcases eventually_atTop.1 (hratioEvent.and hnonzeroEvent) with ⟨Nq, hNq⟩
  refine ⟨Nq, γ, hγ0, hγ1, ?_⟩
  intro n
  have hqTail : q (Nq + n) ≤ q Nq * γ ^ n := by
    induction n with
    | zero =>
        simp
    | succ n ihn =>
        rcases hNq (Nq + n) (Nat.le_add_right Nq n) with ⟨hkRatio, hkNe⟩
        have hkPos : 0 < q (Nq + n) := lt_of_le_of_ne (hqNonneg _) (Ne.symm hkNe)
        have hstep : q (Nq + n + 1) ≤ γ * q (Nq + n) := by
          have hkRatio' :
              q (Nq + n + 1) / q (Nq + n) < γ := by
            simpa [qErrorRatio_apply, abs_of_nonneg, hqNonneg (Nq + n),
              hqNonneg (Nq + n + 1)] using hkRatio
          exact (div_lt_iff₀ hkPos).1 hkRatio' |>.le
        calc
          q (Nq + (n + 1)) = q (Nq + n + 1) := by simp [Nat.add_assoc]
          _ ≤ γ * q (Nq + n) := hstep
          _ ≤ γ * (q Nq * γ ^ n) := by
                gcongr
          _ = q Nq * γ ^ (n + 1) := by
                calc
                  γ * (q Nq * γ ^ n) = q Nq * (γ * γ ^ n) := by ring
                  _ = q Nq * γ ^ (n + 1) := by rw [← pow_succ']
  -- The scalar tail bound dominates the original error tail through the majorant hypothesis.
  calc
    ‖x (N + Nq + n) - xStar‖ ≤ q (Nq + n) := by
      simpa [Nat.add_assoc] using hMajorant.2 (Nq + n)
    _ ≤ q Nq * γ ^ n := hqTail

/-- Helper for Chapter03 Theorem 3.1.6: stationarity plus a positive lower Hessian bound on a
ball yields the local quadratic value lower bound used to recover `IsLocalMin f xStar`
without any finite-dimensional hypothesis. -/
lemma stationaryValue_lowerBound_of_hessianQuadratic_bounds
    (f : E → ℝ)
    (xStar : E)
    (ε : ℝ)
    (hStationary : IsStationaryPoint f xStar)
    (hC2 : ContDiffOn ℝ 2 f (Metric.ball xStar ε))
    (x : E)
    (m : ℝ)
    (hLower :
      ∀ z ∈ Metric.ball xStar ε, ∀ y : E,
        m * ‖y‖ ^ (2 : ℕ) ≤ inner ℝ y ((fderiv ℝ (gradient f) z) y))
    (hx : x ∈ Metric.ball xStar ε) :
    (1 / 2 : ℝ) * m * ‖x - xStar‖ ^ (2 : ℕ) ≤ f x - f xStar := by
  let d : E := x - xStar
  have hSegment :
      segment ℝ xStar x ⊆ Metric.ball xStar ε :=
    segment_from_center_subset_ball (xStar := xStar) (ε := ε) hx
  have hSegmentLine :
      segment ℝ xStar (xStar + (1 : ℝ) • d) ⊆ Metric.ball xStar ε := by
    simpa [d, one_smul, sub_eq_add_neg, add_assoc] using hSegment
  have hWeightedInt :=
    weighted_hessianQuadratic_intervalIntegrable
      (f := f) (xStar := xStar) (ε := ε) hC2 hx
  have hLowerInt :
      IntervalIntegrable (fun t : ℝ ↦ (1 - t) * (m * ‖d‖ ^ 2)) MeasureTheory.volume 0 1 :=
    (by continuity : Continuous fun t : ℝ ↦ (1 - t) * (m * ‖d‖ ^ 2)).intervalIntegrable 0 1
  have hMono :
      ∫ t in (0 : ℝ)..1, (1 - t) * (m * ‖d‖ ^ 2) ≤
        ∫ t in (0 : ℝ)..1,
          (1 - t) * inner ℝ d ((fderiv ℝ (gradient f) (xStar + t • d)) d) := by
    -- Integrate the pointwise lower Hessian bound along the segment from `xStar` to `x`.
    apply intervalIntegral.integral_mono_on zero_le_one hLowerInt hWeightedInt
    intro t ht
    have ht' : t ∈ Set.uIcc (0 : ℝ) 1 := Set.mem_uIcc_of_le ht.1 ht.2
    have hz : xStar + t • d ∈ Metric.ball xStar ε := by
      simpa [d] using unit_interval_trace_mapsTo_domain xStar d 1 hSegmentLine ht'
    have htNonneg : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
    exact mul_le_mul_of_nonneg_left (hLower _ hz d) htNonneg
  have hWeightEval :
      ∫ t in (0 : ℝ)..1, (1 - t) * (m * ‖d‖ ^ 2) =
        (1 / 2 : ℝ) * m * ‖d‖ ^ 2 := by
    rw [intervalIntegral.integral_mul_const, unitInterval_integral_one_sub]
    ring
  have hStationaryData := hStationary
  rw [isStationaryPoint_iff] at hStationaryData
  have hgrad0 : gradient f xStar = 0 := hStationaryData.1
  have hTaylor :=
    lineTaylorFormula_withIntegralHessianRemainder
      (D := Metric.ball xStar ε) f xStar d 1 Metric.isOpen_ball hSegmentLine hC2
  have hValueEq :
      f x - f xStar =
        ∫ t in (0 : ℝ)..1,
          (1 - t) * inner ℝ d ((fderiv ℝ (gradient f) (xStar + t • d)) d) := by
    -- The first-order term vanishes because stationarity gives `gradient f xStar = 0`.
    have hTaylorEq :
        f x =
          f xStar +
            ∫ t in (0 : ℝ)..1,
              (1 - t) * inner ℝ d ((fderiv ℝ (gradient f) (xStar + t • d)) d) := by
      simpa [d, LineSearch.profile_apply, LineSearch.profile_zero, hgrad0, one_smul,
        sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using hTaylor
    linarith
  calc
    (1 / 2 : ℝ) * m * ‖d‖ ^ 2 =
        ∫ t in (0 : ℝ)..1, (1 - t) * (m * ‖d‖ ^ 2) := by
          rw [hWeightEval]
    _ ≤ ∫ t in (0 : ℝ)..1,
          (1 - t) * inner ℝ d ((fderiv ℝ (gradient f) (xStar + t • d)) d) := hMono
    _ = f x - f xStar := by
          symm
          exact hValueEq

-- Domain sampling:
-- * primary domain: local linear convergence of steepest descent with exact line search near a
--   nondegenerate limit point;
-- * source-facing surface for this theorem: the iterate sequence `x`, step sizes `α`, and the
--   Chapter 3 owner `IsSteepestDescentSequence f x α`, with the rate conclusion expressed by
--   the Chapter 1 owner `rAtLeastLinearConvergenceTo`;
-- * core/canonical owners inspected: `HasEventuallyLinearConvergenceTo`,
--   `rAtLeastLinearConvergenceTo`,
--   `rLinearConvergenceTo`,
--   `HasHessianLowerBoundOn`,
--   `HasHessianUpperBoundOn`,
--   `exactLineSearch_atLeastLinearConvergenceTo_of_tendsto_isLocalMin_of_angleBound`,
--   `exactLineSearchSteepestDescent_accumulationPoint_stationary`,
--   `isStrictLocalMin_of_isStationaryPoint_of_iteratedFDeriv_pos`,
--   `steepestDescentDirection`, `steepestDescentStep`, `IsExactLineSearchStepOnNonnegativeRay`,
--   `IsStationaryPoint`, and `IsStrictLocalMin.isLocalMin`;
-- * bridge/view precedent: `IsSteepestDescentSequence.exactLineSearch` and
--   `IsSteepestDescentSequence.update` recover the Chapter 2 exact-line-search owner and the
--   Chapter 3 update equation without keeping them as parallel primitive hypotheses.
--
-- Triage:
-- * source-facing: this theorem is about a steepest-descent run converging at least linearly to
--   `xStar`;
-- * core/canonical: the direction/update/exact-line-search owners above together with the
--   Chapter 1 at-least-`R`-linear owner `rAtLeastLinearConvergenceTo`;
-- * bridge/view removed here: the separate exact-line-search and update hypotheses, which are
--   already packaged by the Chapter 3 owner `IsSteepestDescentSequence`, and the redundant
--   stationary-point binder at `xStar`, which is derived from the convergent steepest-descent
--   run plus the local `C²` neighborhood hypothesis; the raw pointwise Hessian quadratic-form
--   binder on `Metric.ball xStar ε`, which is already owned in Chapter 1 by
--   `HasHessianLowerBoundOn` / `HasHessianUpperBoundOn`;
-- * stricter derived companions only: the Chapter 3 eventual/global contraction owners
--   `HasEventuallyLinearConvergenceTo` and `HasLinearConvergenceTo`, together with the Chapter 1
--   rate owner `rLinearConvergenceTo`; these require stronger data than the source-facing local
--   hypotheses and exclude finite termination or superlinear tails.
--
-- Primitive data are therefore just the steepest-descent iterate and step-size sequences together
-- with the Chapter 3 sequence owner `IsSteepestDescentSequence`, the local `C²` hypothesis, and
-- the Chapter 1 Hessian-bound owners on `Metric.ball xStar ε`. The search direction, exact line
-- search, and update clauses are derived through the sequence owner, the limit-point
-- stationarity and local-minimum bridge are internal consequences of the run plus those
-- canonical Hessian-bound owners, and the at-least-linear conclusion is expressed by the Chapter
-- 1 owner `rAtLeastLinearConvergenceTo` reused directly from Theorem 2.2.8.

/-- Chapter03 Theorem 3.1.6 (sun_yuan_otm_ch03_theorem_3_1_6_0149): let `f : E → ℝ` on a real
Hilbert space `E` be `C²` on a ball
about the limit point `xStar`, and suppose its Hessian quadratic form is bounded below by a
positive constant `m` and above by `M` on that ball, expressed by the Chapter 1 owners
`HasHessianLowerBoundOn` and `HasHessianUpperBoundOn`. If `x` and `α` form a Chapter 3
`IsSteepestDescentSequence` whose iterates tend to `xStar`, then `xStar` is forced to be
stationary by the convergent exact-line-search steepest-descent run, the lower Hessian bound
upgrades that stationary limit point to a local minimizer, and therefore `x` converges to
`xStar` at least linearly, expressed by the Chapter 1 owner
`rAtLeastLinearConvergenceTo` reused directly from Theorem 2.2.8 rather than the stronger
Chapter 3 eventual-contraction owner. The local Hessian control is only available near `xStar`,
so the stronger Chapter 3 contraction owners `HasEventuallyLinearConvergenceTo` and
`HasLinearConvergenceTo` would require additional contraction data beyond the source's direct
reuse claim. This keeps the source-faithful “at least linear” owner rather than the stricter
Chapter 1 `R`-linear predicate, without keeping stationarity as redundant public data. -/
theorem steepestDescent_atLeastLinear
    (f : E → ℝ)
    (x : ℕ → E)
    (α : ℕ → ℝ)
    (xStar : E)
    (ε m M : ℝ)
    (hε : 0 < ε)
    (hm : 0 < m)
    (hC2 : ContDiffOn ℝ 2 f (Metric.ball xStar ε))
    (hLower : HasHessianLowerBoundOn (Metric.ball xStar ε) f m)
    (hUpper : HasHessianUpperBoundOn (Metric.ball xStar ε) f M)
    (hSeq : IsSteepestDescentSequence f x α)
    (hTendsto : Tendsto x atTop (nhds xStar)) :
    rAtLeastLinearConvergenceTo x xStar := by
  -- First recover stationarity from the convergent steepest-descent run using only the local
  -- `C²` control on a ball around the limit point.
  have hStationary :
      IsStationaryPoint f xStar :=
    stationary_of_tendsto_steepestDescent_of_contDiffOnBall
      f x α xStar hε hC2 hSeq hTendsto
  have hLowerGradient :
      ∀ ⦃z : E⦄, z ∈ Metric.ball xStar ε → ∀ y : E,
        m * ‖y‖ ^ (2 : ℕ) ≤ inner ℝ y ((fderiv ℝ (gradient f) z) y) := by
    intro z hz y
    have hC2z : ContDiffAt ℝ 2 f z := hC2.contDiffAt (Metric.isOpen_ball.mem_nhds hz)
    rw [← iteratedFDerivDiag_eq_inner_fderivGradient_of_contDiffAt (f := f) (x := z) (y := y)
      hC2z]
    exact hLower z hz y
  have hUpperGradient :
      ∀ ⦃z : E⦄, z ∈ Metric.ball xStar ε → ∀ y : E,
        inner ℝ y ((fderiv ℝ (gradient f) z) y) ≤ M * ‖y‖ ^ (2 : ℕ) := by
    intro z hz y
    have hC2z : ContDiffAt ℝ 2 f z := hC2.contDiffAt (Metric.isOpen_ball.mem_nhds hz)
    rw [← iteratedFDerivDiag_eq_inner_fderivGradient_of_contDiffAt (f := f) (x := z) (y := y)
      hC2z]
    exact hUpper z hz y
  -- The lower Hessian bound and stationarity imply a local minimum on the same ball.
  have hLocalMin : IsLocalMin f xStar := by
    rw [isLocalMin_iff_exists_forall_norm_sub_lt]
    refine ⟨ε, hε, ?_⟩
    intro y hy
    have hyBall : y ∈ Metric.ball xStar ε := by
      simpa [Metric.mem_ball, dist_eq_norm] using hy
    have hLowerValue :
        (1 / 2 : ℝ) * m * ‖y - xStar‖ ^ (2 : ℕ) ≤ f y - f xStar :=
      stationaryValue_lowerBound_of_hessianQuadratic_bounds
        f xStar ε hStationary hC2 y m hLowerGradient hyBall
    have hNonneg :
        0 ≤ (1 / 2 : ℝ) * m * ‖y - xStar‖ ^ (2 : ℕ) := by
      positivity
    have hGapNonneg : 0 ≤ f y - f xStar := le_trans hNonneg hLowerValue
    linarith
  -- Move to a tail that stays inside the controlled ball, so the Chapter 2 local exact-line-
  -- search majorant theorem applies without any global regularity assumptions.
  have hBallEvent : ∀ᶠ k in atTop, x k ∈ Metric.ball xStar ε :=
    hTendsto.eventually (Metric.ball_mem_nhds xStar hε)
  rcases eventually_atTop.1 hBallEvent with ⟨N, hNball⟩
  let xTail : ℕ → E := fun n ↦ x (N + n)
  let αTail : ℕ → ℝ := fun n ↦ α (N + n)
  let dTail : ℕ → E := fun n ↦ steepestDescentDirection f (xTail n)
  have hTailSeq : IsSteepestDescentSequence f xTail αTail := by
    intro k
    refine ⟨?_, ?_⟩
    · simpa [xTail, αTail] using hSeq.exactLineSearch (N + k)
    · simpa [xTail, αTail, Nat.add_assoc] using hSeq.update (N + k)
  have hTailHasGradientAt :
      ∀ k : ℕ, HasGradientAt f (gradient f (xTail k)) (xTail k) := by
    intro k
    have hxkBall : xTail k ∈ Metric.ball xStar ε := by
      simpa [xTail] using hNball (N + k) (Nat.le_add_right N k)
    have hC1Atk : ContDiffAt ℝ 1 f (xTail k) := by
      exact
        (show ContDiffAt ℝ 1 f (xTail k) from
          (hC2.contDiffAt (Metric.isOpen_ball.mem_nhds hxkBall)).of_le (by norm_num))
    exact hC1Atk.differentiableAt_one.hasGradientAt
  have hTailTendsto : Tendsto xTail atTop (nhds xStar) := by
    simpa [xTail, Nat.add_comm] using (tendsto_add_atTop_iff_nat N).2 hTendsto
  have hMu : 0 < Real.pi / 4 := by
    positivity
  have hTailAngle :
      ∀ k : ℕ, gradient f (xTail k) ≠ 0 →
        InnerProductGeometry.angle (dTail k) (-(gradient f (xTail k))) ≤
          Real.pi / 2 - Real.pi / 4 := by
    intro k hk
    have hNegGradNe : -(gradient f (xTail k)) ≠ 0 := by
      exact neg_ne_zero.mpr hk
    calc
      InnerProductGeometry.angle (dTail k) (-(gradient f (xTail k)))
          = 0 := by
              simpa [dTail, xTail, steepestDescentDirection] using
                InnerProductGeometry.angle_self hNegGradNe
      _ ≤ Real.pi / 2 - Real.pi / 4 := by
            have hPiPos : 0 < Real.pi := Real.pi_pos
            linarith
  have hTailLower :
      ∀ ⦃z : E⦄, z ∈ Metric.ball xStar ε → ∀ y : E,
        m * ‖y‖ ^ (2 : ℕ) ≤ inner ℝ y ((fderiv ℝ (gradient f) z) y) := hLowerGradient
  have hTailUpper :
      ∀ ⦃z : E⦄, z ∈ Metric.ball xStar ε → ∀ y : E,
        inner ℝ y ((fderiv ℝ (gradient f) z) y) ≤ M * ‖y‖ ^ (2 : ℕ) := hUpperGradient
  rcases
      ExactLineSearchLocalConvergence.existsNonnegQLinearMajorant_of_localExactLineSearchTail
        (f := f)
        (x := xTail)
        (d := dTail)
        (α := αTail)
        (xStar := xStar)
        (ε := ε)
        (m := m)
        (M := M)
        (μ := Real.pi / 4)
        (h_descent := fun k hk ↦
          steepestDescentDirection_isDescentDirection f (xTail k) hk)
        (h_exactLineSearch := fun k ↦ by
          simpa [dTail] using hTailSeq.exactLineSearch k)
        (h_update := fun k ↦ by
          simpa [dTail, steepestDescentStep] using hTailSeq.update k)
        (h_hasGradientAt := hTailHasGradientAt)
        (h_tendsto := hTailTendsto)
        (h_localMin := hLocalMin)
        (hμ := hMu)
        (h_angle := hTailAngle)
        (hε := hε)
        (hC2 := hC2)
        (hm := hm)
        (h_hessianLower := hTailLower)
        (h_hessianUpper := hTailUpper) with
    ⟨qTail, hMajorantTail, hqTail⟩
  rcases tailGeometricBound_of_nonnegQLinearMajorant hMajorantTail hqTail with
    ⟨Nq, β, hβ0, hβ1, hTailBound⟩
  -- Pad the finite prefix using the generic Chapter 2 tail-geometric-majorant bridge.
  rcases
      qLinearMajorant_of_geometricTail
        (x := x)
        (xStar := xStar)
        (N := N + Nq)
        (K := qTail Nq)
        (β := β)
        hβ0 hβ1 (fun n ↦ by
          simpa [Nat.add_assoc] using hTailBound n) with
    ⟨q, hMajorant, hq⟩
  exact
    (rAtLeastLinearConvergenceTo_iff_exists_nonneg_qLinearMajorant x xStar).2
      ⟨q, hMajorant, hq⟩

end
