/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Order.Filter.AtTopBot.Basic
import SunYuanOptimizationTheoryMethods.Chapter01.Theorem_1_3_14
import SunYuanOptimizationTheoryMethods.Chapter01.Theorem_1_3_19
import SunYuanOptimizationTheoryMethods.Chapter02.Theorem_2_2_4
import SunYuanOptimizationTheoryMethods.Chapter02.Theorem_2_2_9
import SunYuanOptimizationTheoryMethods.Chapter03.Theorem_3_1_6
import SunYuanOptimizationTheoryMethods.Chapter04.Algorithm_4_2_extra_4

open Filter

noncomputable section

section

variable {n : ℕ}

local notation "Point" => ConjugateGradientPoint n

/-- Helper for Chapter04 Theorem 4.3.3: every `C²` point of `f` has a continuous derivative field
`x ↦ fderiv ℝ (gradient f) x` at that point. -/
lemma continuousAt_gradientFDeriv_of_contDiffAt
    {f : Point → ℝ} {x : Point}
    (hC2 : ContDiffAt ℝ 2 f x) :
    ContinuousAt (fderiv ℝ (gradient f)) x := by
  -- Differentiate `fderiv ℝ f` once and transport it through the Riesz isomorphism defining the
  -- gradient field.
  have hfderivContDiffAt : ContDiffAt ℝ 1 (fderiv ℝ f) x :=
    hC2.fderiv_right_succ
  have hgradContDiffAt :
      ContDiffAt ℝ 1
        (((InnerProductSpace.toDual ℝ Point).symm) ∘ (fderiv ℝ f)) x := by
    exact
      (LinearIsometryEquiv.contDiff ((InnerProductSpace.toDual ℝ Point).symm)).contDiffAt.comp x
        hfderivContDiffAt
  have hgradC1 : ContDiffAt ℝ 1 (gradient f) x := by
    change ContDiffAt ℝ 1 (((InnerProductSpace.toDual ℝ Point).symm) ∘ (fderiv ℝ f)) x
    exact hgradContDiffAt
  exact hgradC1.continuousAt_fderiv one_ne_zero

/-- Helper for Chapter04 Theorem 4.3.3: a `C²` function has differentiable gradient field at each
point. -/
lemma differentiableAt_gradient_of_contDiffAt
    {f : Point → ℝ} {x : Point}
    (hC2 : ContDiffAt ℝ 2 f x) :
    DifferentiableAt ℝ (gradient f) x := by
  -- Reexpress `gradient f` through the differentiated `fderiv ℝ f` field.
  have hfderivContDiffAt : ContDiffAt ℝ 1 (fderiv ℝ f) x :=
    hC2.fderiv_right_succ
  have hgradContDiffAt :
      ContDiffAt ℝ 1
        (((InnerProductSpace.toDual ℝ Point).symm) ∘ (fderiv ℝ f)) x := by
    exact
      (LinearIsometryEquiv.contDiff ((InnerProductSpace.toDual ℝ Point).symm)).contDiffAt.comp x
        hfderivContDiffAt
  have hgradC1 : ContDiffAt ℝ 1 (gradient f) x := by
    change ContDiffAt ℝ 1 (((InnerProductSpace.toDual ℝ Point).symm) ∘ (fderiv ℝ f)) x
    exact hgradContDiffAt
  exact hgradC1.differentiableAt one_ne_zero

/-- Helper for Chapter04 Theorem 4.3.3: every PRP iterate stays in the anchored lower level set
`lowerLevelSetOn Set.univ f method.x0`. -/
lemma prp_x_mem_lowerLevelSetOn_univ
    (f : Point → ℝ)
    (method : PolakRibierePolyakConjugateGradientMethod n f)
    (hStationary : method.HasStationaryContinuation)
    (k : ℕ) :
    method.x k ∈ lowerLevelSetOn Set.univ f method.x0 := by
  induction k with
  | zero =>
      -- The initial iterate belongs to its own anchored lower level set.
      simp [lowerLevelSetOn, method.x_zero]
  | succ k ih =>
      by_cases hk : method.g k = 0
      · -- Stationary continuation keeps the next iterate fixed after termination.
        have hEq : method.x (k + 1) = method.x k := hStationary k hk
        simpa [hEq] using ih
      · -- Exact line search makes the accepted step no worse than the zero step.
        have hfxk : f (method.x k) ≤ f method.x0 :=
          ((mem_lowerLevelSetOn Set.univ f method.x0 (method.x k)).1 ih).2
        have hmin :
            LineSearch.profile f (method.x k) (method.d k) (method.α k) ≤
              LineSearch.profile f (method.x k) (method.d k) 0 :=
          (method.exactLineSearch k hk).optimal (by simp)
        have hfxsucc : f (method.x (k + 1)) ≤ f (method.x k) := by
          simpa [LineSearch.profile_apply, LineSearch.profile_zero, method.iterate_eq k hk] using
            hmin
        exact (mem_lowerLevelSetOn Set.univ f method.x0 (method.x (k + 1))).2
          ⟨by simp, le_trans hfxsucc hfxk⟩

/-- Helper for Chapter04 Theorem 4.3.3: the derivative of `gradient f` has uniformly bounded
operator norm on the compact lower level set. -/
lemma existsLevelSetGradientDerivativeNormBound
    (f : Point → ℝ)
    (hC2 : ContDiff ℝ 2 f)
    (x0 : Point)
    (hLevelSetBounded : Bornology.IsBounded (lowerLevelSetOn Set.univ f x0)) :
    ∃ M > 0, ∀ z ∈ lowerLevelSetOn Set.univ f x0, ‖fderiv ℝ (gradient f) z‖ ≤ M := by
  let LevelSet := lowerLevelSetOn Set.univ f x0
  have hClosed : IsClosed LevelSet := by
    -- On `Set.univ`, the anchored lower level set is the ordinary closed sublevel set.
    simpa [LevelSet, lowerLevelSetOn] using isClosed_le hC2.continuous continuous_const
  have hCompact : IsCompact LevelSet :=
    (Metric.isCompact_iff_isClosed_bounded).2 ⟨hClosed, hLevelSetBounded⟩
  have hDerivNormCont :
      ContinuousOn (fun z : Point ↦ ‖fderiv ℝ (gradient f) z‖) LevelSet := by
    intro z hz
    have hCont :
        ContinuousAt (fun w : Point ↦ ‖fderiv ℝ (gradient f) w‖) z :=
      (continuousAt_gradientFDeriv_of_contDiffAt (f := f) (x := z) hC2.contDiffAt).norm
    exact hCont.continuousWithinAt
  have hImageCompact :
      IsCompact ((fun z : Point ↦ ‖fderiv ℝ (gradient f) z‖) '' LevelSet) :=
    hCompact.image_of_continuousOn hDerivNormCont
  have hImageNonempty :
      ((fun z : Point ↦ ‖fderiv ℝ (gradient f) z‖) '' LevelSet).Nonempty := by
    refine ⟨‖fderiv ℝ (gradient f) x0‖, ?_⟩
    refine ⟨x0, ?_, rfl⟩
    simp [LevelSet, lowerLevelSetOn]
  obtain ⟨M0, hM0Greatest⟩ := hImageCompact.exists_isGreatest hImageNonempty
  let M : ℝ := max 1 M0
  have hM_pos : 0 < M := by
    dsimp [M]
    exact lt_of_lt_of_le zero_lt_one (le_max_left 1 M0)
  have hM0_bound :
      ∀ z ∈ LevelSet, ‖fderiv ℝ (gradient f) z‖ ≤ M0 := by
    intro z hz
    exact hM0Greatest.2 ⟨z, hz, rfl⟩
  refine ⟨M, hM_pos, ?_⟩
  intro z hz
  exact le_trans (hM0_bound z hz) (le_max_right 1 M0)

/-- Helper for Chapter04 Theorem 4.3.3: a descent direction accepted by exact line search must
use a strictly positive steplength. -/
lemma prpStepSize_pos
    (f : Point → ℝ)
    (method : PolakRibierePolyakConjugateGradientMethod n f)
    {k : ℕ} (hk : method.g k ≠ 0)
    (hDescent : IsDescentDirectionAt f (method.x k) (method.d k)) :
    0 < method.α k := by
  -- Compare the accepted step with a short locally decreasing trial step.
  rcases hDescent.exists_localDecrease_lineSearchObjective with ⟨δ, hδpos, hDecrease⟩
  by_contra hAlphaNonpos
  have hAlphaEqZero : method.α k = 0 := by
    linarith [(method.exactLineSearch k hk).nonneg]
  have hHalfNonneg : 0 ≤ δ / 2 := by positivity
  have hExactAtHalf :
      LineSearch.profile f (method.x k) (method.d k) (method.α k) ≤
        LineSearch.profile f (method.x k) (method.d k) (δ / 2) :=
    (method.exactLineSearch k hk).optimal hHalfNonneg
  have hStrictAtHalf :
      LineSearch.profile f (method.x k) (method.d k) (δ / 2) <
        LineSearch.profile f (method.x k) (method.d k) 0 := by
    refine hDecrease (δ / 2) ?_ ?_
    · positivity
    · linarith
  rw [hAlphaEqZero] at hExactAtHalf
  linarith

/-- Helper for Chapter04 Theorem 4.3.3: once the current PRP direction is descent, exact line
search makes the next gradient orthogonal to that direction. -/
lemma prpInnerNextGradientDirection_eq_zero
    (f : Point → ℝ)
    (_hC2 : ContDiff ℝ 2 f)
    (method : PolakRibierePolyakConjugateGradientMethod n f)
    {k : ℕ} (hk : method.g k ≠ 0)
    (hDescent : IsDescentDirectionAt f (method.x k) (method.d k)) :
    inner ℝ (method.g (k + 1)) (method.d k) = 0 := by
  -- The accepted step is interior to the nonnegative ray, so the line-search derivative
  -- vanishes there.
  have hAlphaPos : 0 < method.α k := prpStepSize_pos f method hk hDescent
  have hDerivZero :
      deriv (LineSearch.profile f (method.x k) (method.d k)) (method.α k) = 0 := by
    have hNhds : Set.Ici 0 ∈ nhds (method.α k) := Ici_mem_nhds hAlphaPos
    exact (method.exactLineSearch k hk).isMinOn.isLocalMin hNhds |>.deriv_eq_zero
  have hGradAtAccepted :
      HasGradientAt f (method.g (k + 1))
        (method.x k + method.α k • method.d k) := by
    simpa [method.iterate_eq k hk] using method.hasGradientAt (k + 1)
  have hDerivAccepted :
      deriv (LineSearch.profile f (method.x k) (method.d k)) (method.α k) =
        inner ℝ (method.g (k + 1)) (method.d k) := by
    simpa using
      hGradAtAccepted.deriv_lineSearchObjective_apply
        (x := method.x k) (d := method.d k) (t := method.α k)
  simpa [hDerivZero] using hDerivAccepted.symm

/-- Helper for Chapter04 Theorem 4.3.3: every nonstationary PRP search direction satisfies the
descent identity `⟪g_k, d_k⟫ = -‖g_k‖²`. -/
lemma prpInnerGradientDirection_eq_neg_sq
    (f : Point → ℝ)
    (hC2 : ContDiff ℝ 2 f)
    (method : PolakRibierePolyakConjugateGradientMethod n f)
    (hStationary : method.HasStationaryContinuation) :
    ∀ k : ℕ, method.g k ≠ 0 →
      inner ℝ (method.g k) (method.d k) = -‖method.g k‖ ^ (2 : ℕ) := by
  intro k
  induction k with
  | zero =>
      intro hk
      -- The initial direction is exactly steepest descent.
      rw [method.direction_zero]
      simp [inner_neg_right]
  | succ k ih =>
      intro hkNext
      have hk : method.g k ≠ 0 := by
        intro hkZero
        have hkNextZero :
            method.g (k + 1) = 0 :=
          method.g_eq_zero_of_gradient_eq_zero hStationary hkZero (Nat.le_succ k)
        exact hkNext hkNextZero
      have hInnerPrev :
          inner ℝ (method.g k) (method.d k) = -‖method.g k‖ ^ (2 : ℕ) :=
        ih hk
      have hDescentPrev : IsDescentDirectionAt f (method.x k) (method.d k) := by
        rw [IsDescentDirectionAt, method.gradient_eq k, hInnerPrev]
        have hNormSqPos : 0 < ‖method.g k‖ ^ (2 : ℕ) := by positivity
        linarith
      have hOrthPrev :
          inner ℝ (method.g (k + 1)) (method.d k) = 0 := by
        exact prpInnerNextGradientDirection_eq_zero f hC2 method hk hDescentPrev
      rw [method.direction_eq k hk hkNext, inner_add_right, inner_smul_right,
        method.beta_eq k hk hkNext, polakRibierePolyakBeta, hOrthPrev]
      simp [inner_neg_right]

/-- Helper for Chapter04 Theorem 4.3.3: a `C²` function has continuous gradient field at every
point. -/
lemma continuousAt_gradient_of_contDiffAt
    {f : Point → ℝ} {x : Point}
    (hC1 : ContDiffAt ℝ 1 f x) :
    ContinuousAt (gradient f) x := by
  -- Reexpress `gradient f` through the Riesz map applied to `fderiv ℝ f`.
  have hfderivContDiffAt : ContDiffAt ℝ 0 (fderiv ℝ f) x :=
    hC1.fderiv_right (m := 0) (by norm_num)
  have hGradContDiffAt :
      ContDiffAt ℝ 0
        (((InnerProductSpace.toDual ℝ Point).symm) ∘ (fderiv ℝ f)) x := by
    exact
      (LinearIsometryEquiv.contDiff ((InnerProductSpace.toDual ℝ Point).symm)).contDiffAt.comp x
        hfderivContDiffAt
  change ContinuousAt
    (((InnerProductSpace.toDual ℝ Point).symm) ∘ (fderiv ℝ f)) x
  exact hGradContDiffAt.continuousAt

/-- Helper for Chapter04 Theorem 4.3.3: on the anchored lower level set, the second-order Taylor
remainder along a segment is bounded below by `(m / 2) * ‖y - x‖²`. -/
lemma lineRemainder_lowerBound_onLevelSet
    (f : Point → ℝ)
    (hC2 : ContDiff ℝ 2 f)
    (method : PolakRibierePolyakConjugateGradientMethod n f)
    (hLevelSetConvex : Convex ℝ (lowerLevelSetOn Set.univ f method.x0))
    (m : ℝ)
    (hHessianLower : HasLowerLevelHessianLowerBound Set.univ f method.x0 m)
    {x y : Point}
    (hx : x ∈ lowerLevelSetOn Set.univ f method.x0)
    (hy : y ∈ lowerLevelSetOn Set.univ f method.x0) :
    (1 / 2 : ℝ) * m * ‖y - x‖ ^ (2 : ℕ) ≤
      f y - f x - inner ℝ (gradient f x) (y - x) := by
  let d : Point := y - x
  have hTraceCont :
      Continuous
        (fun t : ℝ ↦
          (1 - t) *
            inner ℝ d
              ((fderiv ℝ (gradient f) (x + t • d)) d)) := by
    -- The traced Hessian quadratic form is continuous because `f` is `C²`.
    have hDerivCont : Continuous fun z : Point ↦ fderiv ℝ (gradient f) z := by
      rw [continuous_iff_continuousAt]
      intro z
      exact continuousAt_gradientFDeriv_of_contDiffAt (f := f) (x := z) hC2.contDiffAt
    have hTraceDeriv :
        Continuous fun t : ℝ ↦ (fderiv ℝ (gradient f) (x + t • d)) := by
      exact hDerivCont.comp (continuous_const.add (continuous_id.smul continuous_const))
    have hTraceApply :
        Continuous
          (fun t : ℝ ↦
            (fderiv ℝ (gradient f) (x + t • d)) d) :=
      hTraceDeriv.clm_apply continuous_const
    exact (continuous_const.sub continuous_id).mul (continuous_const.inner hTraceApply)
  have hWeightedInt :
      IntervalIntegrable
        (fun t : ℝ ↦
          (1 - t) *
            inner ℝ d
              ((fderiv ℝ (gradient f) (x + t • d)) d))
        MeasureTheory.volume 0 1 :=
    hTraceCont.intervalIntegrable 0 1
  have hConstInt :
      IntervalIntegrable (fun t : ℝ ↦ (1 - t) * (m * ‖d‖ ^ (2 : ℕ)))
        MeasureTheory.volume 0 1 := by
    -- The scalar comparison integrand is continuous on the unit interval.
    have hConstCont : Continuous (fun t : ℝ ↦ (1 - t) * (m * ‖d‖ ^ (2 : ℕ))) := by
      continuity
    exact hConstCont.intervalIntegrable 0 1
  have hLowerInt :
      ∫ t in (0 : ℝ)..1, (1 - t) * (m * ‖d‖ ^ (2 : ℕ)) ≤
        ∫ t in (0 : ℝ)..1,
          (1 - t) * inner ℝ d ((fderiv ℝ (gradient f) (x + t • d)) d) := by
    -- Integrate the Hessian lower bound along the segment from `x` to `y`.
    apply intervalIntegral.integral_mono_on zero_le_one hConstInt hWeightedInt
    intro t ht
    have hz :
        x + t • d ∈ lowerLevelSetOn Set.univ f method.x0 := by
      have hzLine :
          AffineMap.lineMap x y t ∈ lowerLevelSetOn Set.univ f method.x0 :=
        hLevelSetConvex.lineMap_mem hx hy (by simpa using ht)
      simpa [d, AffineMap.lineMap_apply_module', sub_eq_add_neg,
        add_assoc, add_left_comm, add_comm] using hzLine
    have hzC2 : ContDiffAt ℝ 2 f (x + t • d) := hC2.contDiffAt
    have hLowerPoint :
        m * ‖d‖ ^ (2 : ℕ) ≤
          inner ℝ d ((fderiv ℝ (gradient f) (x + t • d)) d) := by
      have hLower := hHessianLower (x + t • d) hz d
      rwa [iteratedFDerivDiag_eq_inner_fderivGradient_of_contDiffAt
        (f := f) (x := x + t • d) (y := d) hzC2] at hLower
    have htNonneg : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
    exact mul_le_mul_of_nonneg_left hLowerPoint htNonneg
  have hWeightEval :
      ∫ t in (0 : ℝ)..1, (1 - t) * (m * ‖d‖ ^ (2 : ℕ)) =
        (1 / 2 : ℝ) * m * ‖d‖ ^ (2 : ℕ) := by
    rw [intervalIntegral.integral_mul_const, unitInterval_integral_one_sub]
    ring
  have hSegmentUniv :
      segment ℝ x (x + (1 : ℝ) • d) ⊆ (Set.univ : Set Point) := by
    intro z hz
    simp
  have hTaylor :=
    lineTaylorFormula_withIntegralHessianRemainder
      (D := Set.univ) f x d 1 isOpen_univ hSegmentUniv hC2.contDiffOn
  have hValueEq :
      f y - f x - inner ℝ (gradient f x) d =
        ∫ t in (0 : ℝ)..1,
          (1 - t) * inner ℝ d ((fderiv ℝ (gradient f) (x + t • d)) d) := by
    -- Rewrite the Taylor formula at `α = 1` into the exact remainder identity we need.
    have hTaylorEq :
        f y =
          f x + inner ℝ (gradient f x) d +
            ∫ t in (0 : ℝ)..1,
              (1 - t) * inner ℝ d ((fderiv ℝ (gradient f) (x + t • d)) d) := by
      simpa [d, LineSearch.profile_apply, LineSearch.profile_zero, one_smul,
        sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using hTaylor
    linarith
  calc
    (1 / 2 : ℝ) * m * ‖y - x‖ ^ (2 : ℕ)
        = ∫ t in (0 : ℝ)..1, (1 - t) * (m * ‖d‖ ^ (2 : ℕ)) := by
            simpa [d] using hWeightEval.symm
    _ ≤ ∫ t in (0 : ℝ)..1,
          (1 - t) * inner ℝ d ((fderiv ℝ (gradient f) (x + t • d)) d) := hLowerInt
    _ = f y - f x - inner ℝ (gradient f x) d := by
          symm
          exact hValueEq

/-- Helper for Chapter04 Theorem 4.3.3: a stationary point in the anchored lower level set is a
quadratic lower-bound center for the objective on that level set. -/
lemma stationaryValue_lowerBound_onLevelSet
    (f : Point → ℝ)
    (hC2 : ContDiff ℝ 2 f)
    (method : PolakRibierePolyakConjugateGradientMethod n f)
    (hLevelSetConvex : Convex ℝ (lowerLevelSetOn Set.univ f method.x0))
    (m : ℝ)
    (hHessianLower : HasLowerLevelHessianLowerBound Set.univ f method.x0 m)
    {xStar y : Point}
    (hxStar : xStar ∈ lowerLevelSetOn Set.univ f method.x0)
    (hStationary : IsStationaryPoint f xStar)
    (hy : y ∈ lowerLevelSetOn Set.univ f method.x0) :
    (1 / 2 : ℝ) * m * ‖y - xStar‖ ^ (2 : ℕ) ≤ f y - f xStar := by
  -- Specialize the segment remainder bound and use `gradient f xStar = 0`.
  have hRemainder :=
    lineRemainder_lowerBound_onLevelSet
      f hC2 method hLevelSetConvex m hHessianLower hxStar hy
  have hStationaryData := hStationary
  rw [isStationaryPoint_iff] at hStationaryData
  have hgrad0 : gradient f xStar = 0 := hStationaryData.1
  simpa [hgrad0] using hRemainder

/-- Helper for Chapter04 Theorem 4.3.3: the lower Hessian bound makes `gradient f` strongly
monotone on the anchored lower level set. -/
lemma gradientStrongMonotoneOn_lowerLevelSet
    (f : Point → ℝ)
    (hC2 : ContDiff ℝ 2 f)
    (method : PolakRibierePolyakConjugateGradientMethod n f)
    (hLevelSetConvex : Convex ℝ (lowerLevelSetOn Set.univ f method.x0))
    (m : ℝ)
    (hHessianLower : HasLowerLevelHessianLowerBound Set.univ f method.x0 m)
    {x y : Point}
    (hx : x ∈ lowerLevelSetOn Set.univ f method.x0)
    (hy : y ∈ lowerLevelSetOn Set.univ f method.x0) :
    m * ‖y - x‖ ^ (2 : ℕ) ≤
      inner ℝ (gradient f y - gradient f x) (y - x) := by
  have hxy :
      (1 / 2 : ℝ) * m * ‖y - x‖ ^ (2 : ℕ) ≤
        f y - f x - inner ℝ (gradient f x) (y - x) :=
    lineRemainder_lowerBound_onLevelSet
      f hC2 method hLevelSetConvex m hHessianLower hx hy
  have hyx :
      (1 / 2 : ℝ) * m * ‖y - x‖ ^ (2 : ℕ) ≤
        f x - f y + inner ℝ (gradient f y) (y - x) := by
    have hyx0 :
        (1 / 2 : ℝ) * m * ‖x - y‖ ^ (2 : ℕ) ≤
          f x - f y - inner ℝ (gradient f y) (x - y) :=
      lineRemainder_lowerBound_onLevelSet
        f hC2 method hLevelSetConvex m hHessianLower hy hx
    have hNormRev : ‖x - y‖ ^ (2 : ℕ) = ‖y - x‖ ^ (2 : ℕ) := by
      rw [norm_sub_rev]
    rw [hNormRev] at hyx0
    simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using hyx0
  have hAdd := add_le_add hxy hyx
  have hLeft :
      (1 / 2 : ℝ) * m * ‖y - x‖ ^ (2 : ℕ) +
        (1 / 2 : ℝ) * m * ‖y - x‖ ^ (2 : ℕ) =
      m * ‖y - x‖ ^ (2 : ℕ) := by
    ring
  have hRight :
      (f y - f x - inner ℝ (gradient f x) (y - x)) +
        (f x - f y + inner ℝ (gradient f y) (y - x)) =
      inner ℝ (gradient f y - gradient f x) (y - x) := by
    rw [inner_sub_left]
    ring
  rw [hLeft, hRight] at hAdd
  exact hAdd

/-- Helper for Chapter04 Theorem 4.3.3: the derivative-norm bound on the compact lower level set
upgrades to a Lipschitz bound for `gradient f` there. -/
lemma gradientLipschitzOn_lowerLevelSet
    (f : Point → ℝ)
    (hC2 : ContDiff ℝ 2 f)
    (method : PolakRibierePolyakConjugateGradientMethod n f)
    (hLevelSetConvex : Convex ℝ (lowerLevelSetOn Set.univ f method.x0))
    (hLevelSetBounded : Bornology.IsBounded (lowerLevelSetOn Set.univ f method.x0)) :
    ∃ L : NNReal, LipschitzOnWith L (gradient f) (lowerLevelSetOn Set.univ f method.x0) := by
  obtain ⟨M, hMPos, hM⟩ :=
    existsLevelSetGradientDerivativeNormBound f hC2 method.x0 hLevelSetBounded
  let L : NNReal := ⟨M, le_of_lt hMPos⟩
  refine ⟨L, ?_⟩
  -- Package the operator-norm estimate as the reusable lower-level-set Lipschitz owner.
  refine Convex.lipschitzOnWith_of_nnnorm_fderiv_le (𝕜 := ℝ) ?_ ?_ hLevelSetConvex
  · intro z hz
    exact differentiableAt_gradient_of_contDiffAt (f := f) (x := z) hC2.contDiffAt
  · intro z hz
    rw [← NNReal.coe_le_coe]
    change ‖fderiv ℝ (gradient f) z‖ ≤ M
    exact hM z hz

/-- Helper for Chapter04 Theorem 4.3.3: strong monotonicity of `gradient f` along one PRP step
forces the exact-step scalar inequality `m * α_k * ‖d_k‖² ≤ ‖g_k‖²`. -/
lemma prpStepSize_mul_sqDirectionNorm_le_sqGradient
    (f : Point → ℝ)
    (hC2 : ContDiff ℝ 2 f)
    (method : PolakRibierePolyakConjugateGradientMethod n f)
    (hStationary : method.HasStationaryContinuation)
    (hLevelSetConvex : Convex ℝ (lowerLevelSetOn Set.univ f method.x0))
    (m : ℝ)
    (_hm : 0 < m)
    (hHessianLower : HasLowerLevelHessianLowerBound Set.univ f method.x0 m)
    (k : ℕ)
    (hk : method.g k ≠ 0) :
    m * method.α k * ‖method.d k‖ ^ (2 : ℕ) ≤ ‖method.g k‖ ^ (2 : ℕ) := by
  have hInnerEq :
      inner ℝ (method.g k) (method.d k) = -‖method.g k‖ ^ (2 : ℕ) :=
    prpInnerGradientDirection_eq_neg_sq f hC2 method hStationary k hk
  have hDescent : IsDescentDirectionAt f (method.x k) (method.d k) := by
    rw [IsDescentDirectionAt, method.gradient_eq k, hInnerEq]
    have hNormSqPos : 0 < ‖method.g k‖ ^ (2 : ℕ) := by positivity
    linarith
  have hOrth :
      inner ℝ (method.g (k + 1)) (method.d k) = 0 :=
    prpInnerNextGradientDirection_eq_zero f hC2 method hk hDescent
  have hAlphaPos : 0 < method.α k :=
    prpStepSize_pos f method hk hDescent
  have hxk :
      method.x k ∈ lowerLevelSetOn Set.univ f method.x0 :=
    prp_x_mem_lowerLevelSetOn_univ f method hStationary k
  have hxkp1 :
      method.x (k + 1) ∈ lowerLevelSetOn Set.univ f method.x0 :=
    prp_x_mem_lowerLevelSetOn_univ f method hStationary (k + 1)
  have hStrong :
      m * ‖method.x (k + 1) - method.x k‖ ^ (2 : ℕ) ≤
        inner ℝ (gradient f (method.x (k + 1)) - gradient f (method.x k))
          (method.x (k + 1) - method.x k) :=
    gradientStrongMonotoneOn_lowerLevelSet
      f hC2 method hLevelSetConvex m hHessianLower hxk hxkp1
  have hStepEq :
      method.x (k + 1) - method.x k = method.α k • method.d k := by
    rw [method.iterate_eq k hk]
    simp [sub_eq_add_neg, add_assoc]
  have hStrongStep :
      m * ‖method.α k • method.d k‖ ^ (2 : ℕ) ≤
        inner ℝ (method.g (k + 1) - method.g k) (method.α k • method.d k) := by
    simpa [hStepEq, method.gradient_eq k, method.gradient_eq (k + 1)] using hStrong
  have hRightEq :
      inner ℝ (method.g (k + 1) - method.g k) (method.α k • method.d k) =
        method.α k * ‖method.g k‖ ^ (2 : ℕ) := by
    calc
      inner ℝ (method.g (k + 1) - method.g k) (method.α k • method.d k)
          = method.α k * inner ℝ (method.g (k + 1) - method.g k) (method.d k) := by
              rw [real_inner_smul_right]
      _ = method.α k *
            (inner ℝ (method.g (k + 1)) (method.d k) -
              inner ℝ (method.g k) (method.d k)) := by
              rw [inner_sub_left]
      _ = method.α k * ‖method.g k‖ ^ (2 : ℕ) := by
              rw [hOrth, hInnerEq]
              ring
  rw [hRightEq, norm_smul, Real.norm_eq_abs, abs_of_nonneg hAlphaPos.le] at hStrongStep
  nlinarith

/-- Helper for Chapter04 Theorem 4.3.3: the PRP coefficient is controlled by the next gradient
norm once the lower level set supplies both a Lipschitz gradient bound and a Hessian lower bound.
-/
lemma prpBeta_mul_directionNorm_le_mul_nextGradientNorm
    (f : Point → ℝ)
    (hC2 : ContDiff ℝ 2 f)
    (method : PolakRibierePolyakConjugateGradientMethod n f)
    (hStationary : method.HasStationaryContinuation)
    (hLevelSetConvex : Convex ℝ (lowerLevelSetOn Set.univ f method.x0))
    (m M : ℝ)
    (hm : 0 < m)
    (hM : ∀ z ∈ lowerLevelSetOn Set.univ f method.x0, ‖fderiv ℝ (gradient f) z‖ ≤ M)
    (hHessianLower : HasLowerLevelHessianLowerBound Set.univ f method.x0 m)
    (k : ℕ)
    (hk : method.g k ≠ 0)
    (hkNext : method.g (k + 1) ≠ 0) :
    |method.β k| * ‖method.d k‖ ≤ (M / m) * ‖method.g (k + 1)‖ := by
  have hDescent : IsDescentDirectionAt f (method.x k) (method.d k) := by
    rw [IsDescentDirectionAt, method.gradient_eq k,
      prpInnerGradientDirection_eq_neg_sq f hC2 method hStationary k hk]
    have hNormSqPos : 0 < ‖method.g k‖ ^ (2 : ℕ) := by positivity
    linarith
  have hAlphaPos : 0 < method.α k :=
    prpStepSize_pos f method hk hDescent
  have hxk :
      method.x k ∈ lowerLevelSetOn Set.univ f method.x0 :=
    prp_x_mem_lowerLevelSetOn_univ f method hStationary k
  have hxkp1 :
      method.x (k + 1) ∈ lowerLevelSetOn Set.univ f method.x0 :=
    prp_x_mem_lowerLevelSetOn_univ f method hStationary (k + 1)
  have hGradDiff :
      ‖method.g (k + 1) - method.g k‖ ≤
        M * ‖method.x (k + 1) - method.x k‖ := by
    -- The derivative bound gives a one-step Lipschitz estimate for `gradient f`.
    have hLipStep :=
      Convex.norm_image_sub_le_of_norm_fderiv_le
        (𝕜 := ℝ)
        (f := gradient f)
        (s := lowerLevelSetOn Set.univ f method.x0)
        (x := method.x k)
        (y := method.x (k + 1))
        (fun z hz ↦ differentiableAt_gradient_of_contDiffAt (f := f) (x := z) hC2.contDiffAt)
        hM
        hLevelSetConvex
        hxk
        hxkp1
    simpa [method.gradient_eq k, method.gradient_eq (k + 1),
      dist_eq_norm, norm_sub_rev] using hLipStep
  have hStepEq :
      method.x (k + 1) - method.x k = method.α k • method.d k := by
    rw [method.iterate_eq k hk]
    simp [sub_eq_add_neg, add_assoc]
  have hGradDiffStep :
      ‖method.g (k + 1) - method.g k‖ ≤
        M * method.α k * ‖method.d k‖ := by
    simpa [hStepEq, norm_smul, Real.norm_eq_abs, abs_of_nonneg hAlphaPos.le,
      mul_assoc, mul_left_comm, mul_comm] using hGradDiff
  have hBetaBound :
      |method.β k| ≤
        (‖method.g (k + 1)‖ * ‖method.g (k + 1) - method.g k‖) /
          ‖method.g k‖ ^ (2 : ℕ) := by
    calc
      |method.β k|
          = |inner ℝ (method.g (k + 1)) (method.g (k + 1) - method.g k)| /
              ‖method.g k‖ ^ (2 : ℕ) := by
                rw [method.beta_eq k hk hkNext, polakRibierePolyakBeta, abs_div]
                simp
      _ ≤ (‖method.g (k + 1)‖ * ‖method.g (k + 1) - method.g k‖) /
            ‖method.g k‖ ^ (2 : ℕ) := by
              exact
                div_le_div_of_nonneg_right
                  (by simpa [Real.norm_eq_abs] using
                    abs_real_inner_le_norm (method.g (k + 1)) (method.g (k + 1) - method.g k))
                  (by positivity)
  have hBetaMul :
      |method.β k| * ‖method.d k‖ ≤
        (‖method.g (k + 1)‖ * ‖method.g (k + 1) - method.g k‖) /
          ‖method.g k‖ ^ (2 : ℕ) * ‖method.d k‖ := by
    exact mul_le_mul_of_nonneg_right hBetaBound (norm_nonneg _)
  have hStepBound :
      m * method.α k * ‖method.d k‖ ^ (2 : ℕ) ≤ ‖method.g k‖ ^ (2 : ℕ) :=
    prpStepSize_mul_sqDirectionNorm_le_sqGradient
      f hC2 method hStationary hLevelSetConvex m hm hHessianLower k hk
  have hMNonneg : 0 ≤ M := by
    have hx0Bound : ‖fderiv ℝ (gradient f) method.x0‖ ≤ M := by
      exact hM method.x0 (by simp [lowerLevelSetOn])
    exact le_trans (norm_nonneg _) hx0Bound
  have hBetaMul' :
      |method.β k| * ‖method.d k‖ ≤
        ‖method.g (k + 1)‖ *
          ((M * method.α k * ‖method.d k‖ ^ (2 : ℕ)) / ‖method.g k‖ ^ (2 : ℕ)) := by
    have hTmp :
        (‖method.g (k + 1)‖ * ‖method.g (k + 1) - method.g k‖) /
            ‖method.g k‖ ^ (2 : ℕ) * ‖method.d k‖
          ≤
        (‖method.g (k + 1)‖ * (M * method.α k * ‖method.d k‖)) /
            ‖method.g k‖ ^ (2 : ℕ) * ‖method.d k‖ := by
      gcongr
    refine le_trans hBetaMul ?_
    calc
      (‖method.g (k + 1)‖ * ‖method.g (k + 1) - method.g k‖) /
          ‖method.g k‖ ^ (2 : ℕ) * ‖method.d k‖
          ≤
        (‖method.g (k + 1)‖ * (M * method.α k * ‖method.d k‖)) /
          ‖method.g k‖ ^ (2 : ℕ) * ‖method.d k‖ := hTmp
      _ = ‖method.g (k + 1)‖ *
            (M * method.α k * ‖method.d k‖ ^ (2 : ℕ) / ‖method.g k‖ ^ (2 : ℕ)) := by
            ring
  have hScale :
      (M * method.α k * ‖method.d k‖ ^ (2 : ℕ)) / ‖method.g k‖ ^ (2 : ℕ) ≤ M / m := by
    have hStepBound' :
        M * method.α k * ‖method.d k‖ ^ (2 : ℕ) ≤
          (M / m) * ‖method.g k‖ ^ (2 : ℕ) := by
      have hScaled :=
        mul_le_mul_of_nonneg_left hStepBound (div_nonneg hMNonneg hm.le)
      have hLeftEq :
          (M / m) * (m * method.α k * ‖method.d k‖ ^ (2 : ℕ)) =
            M * method.α k * ‖method.d k‖ ^ (2 : ℕ) := by
        field_simp [hm.ne']
      rw [hLeftEq] at hScaled
      exact hScaled
    have hDenPos : 0 < ‖method.g k‖ ^ (2 : ℕ) := by positivity
    exact (div_le_iff₀ hDenPos).2 (by
      simpa [mul_assoc, mul_left_comm, mul_comm] using hStepBound')
  have hFinal :
      ‖method.g (k + 1)‖ *
          (M * method.α k * ‖method.d k‖ ^ (2 : ℕ) / ‖method.g k‖ ^ (2 : ℕ))
        ≤ ‖method.g (k + 1)‖ * (M / m) := by
    gcongr
  simpa [mul_comm] using le_trans hBetaMul' hFinal

/-- Helper for Chapter04 Theorem 4.3.3: every nonstationary PRP direction is controlled by the
current gradient norm with a uniform lower-level-set constant. -/
lemma prpDirectionNorm_le_mulGradientNorm
    (f : Point → ℝ)
    (hC2 : ContDiff ℝ 2 f)
    (method : PolakRibierePolyakConjugateGradientMethod n f)
    (hStationary : method.HasStationaryContinuation)
    (hLevelSetConvex : Convex ℝ (lowerLevelSetOn Set.univ f method.x0))
    (m M : ℝ)
    (hm : 0 < m)
    (hM : ∀ z ∈ lowerLevelSetOn Set.univ f method.x0, ‖fderiv ℝ (gradient f) z‖ ≤ M)
    (hHessianLower : HasLowerLevelHessianLowerBound Set.univ f method.x0 m) :
    ∀ k : ℕ, method.g k ≠ 0 → ‖method.d k‖ ≤ (1 + M / m) * ‖method.g k‖ := by
  intro k
  induction k with
  | zero =>
      intro hk
      -- The initial PRP direction is exactly `-g₀`.
      rw [method.direction_zero]
      have hMNonneg : 0 ≤ M := by
        have hx0Bound : ‖fderiv ℝ (gradient f) method.x0‖ ≤ M := by
          exact hM method.x0 (by simp [lowerLevelSetOn])
        exact le_trans (norm_nonneg _) hx0Bound
      have hFactor : 1 ≤ 1 + M / m := by
        have hFracNonneg : 0 ≤ M / m := div_nonneg hMNonneg hm.le
        linarith
      have hScaled :=
        mul_le_mul_of_nonneg_right hFactor (norm_nonneg (method.g 0))
      simpa using hScaled
  | succ k ih =>
      intro hkNext
      have hk : method.g k ≠ 0 := by
        intro hkZero
        have hkNextZero :
            method.g (k + 1) = 0 :=
          method.g_eq_zero_of_gradient_eq_zero hStationary hkZero (Nat.le_succ k)
        exact hkNext hkNextZero
      have hBetaBound :
          |method.β k| * ‖method.d k‖ ≤ (M / m) * ‖method.g (k + 1)‖ :=
        prpBeta_mul_directionNorm_le_mul_nextGradientNorm
          f hC2 method hStationary hLevelSetConvex m M hm hM hHessianLower k hk hkNext
      calc
        ‖method.d (k + 1)‖ = ‖-method.g (k + 1) + method.β k • method.d k‖ := by
            rw [method.direction_eq k hk hkNext]
        _ ≤ ‖method.g (k + 1)‖ + |method.β k| * ‖method.d k‖ := by
            simpa [norm_neg, norm_smul, Real.norm_eq_abs, add_comm] using
              norm_add_le (-method.g (k + 1)) (method.β k • method.d k)
        _ ≤ ‖method.g (k + 1)‖ + (M / m) * ‖method.g (k + 1)‖ := by
            gcongr
        _ = (1 + M / m) * ‖method.g (k + 1)‖ := by
            ring

/-- Helper for Chapter04 Theorem 4.3.3: compactness of the bounded closed lower level set makes
the objective values on that set bounded below. -/
lemma objective_bddBelow_image_lowerLevelSet
    (f : Point → ℝ)
    (hC2 : ContDiff ℝ 2 f)
    (x0 : Point)
    (hLevelSetBounded : Bornology.IsBounded (lowerLevelSetOn Set.univ f x0)) :
    BddBelow (f '' lowerLevelSetOn Set.univ f x0) := by
  let LevelSet := lowerLevelSetOn Set.univ f x0
  have hClosed : IsClosed LevelSet := by
    -- On `Set.univ`, the anchored lower level set is the ordinary closed sublevel set.
    simpa [LevelSet, lowerLevelSetOn] using isClosed_le hC2.continuous continuous_const
  have hCompact : IsCompact LevelSet :=
    (Metric.isCompact_iff_isClosed_bounded).2 ⟨hClosed, hLevelSetBounded⟩
  exact hCompact.bddBelow_image hC2.continuous.continuousOn

/-- Helper for Chapter04 Theorem 4.3.3: a stationary point in the lower level set controls the
distance of every lower-level-set point by its gradient norm. -/
lemma gradientNorm_ge_mul_dist_of_stationary_onLevelSet
    (f : Point → ℝ)
    (hC2 : ContDiff ℝ 2 f)
    (method : PolakRibierePolyakConjugateGradientMethod n f)
    (hLevelSetConvex : Convex ℝ (lowerLevelSetOn Set.univ f method.x0))
    (m : ℝ)
    (_hm : 0 < m)
    (hHessianLower : HasLowerLevelHessianLowerBound Set.univ f method.x0 m)
    {xStar y : Point}
    (hxStar : xStar ∈ lowerLevelSetOn Set.univ f method.x0)
    (hStationary : IsStationaryPoint f xStar)
    (hy : y ∈ lowerLevelSetOn Set.univ f method.x0) :
    m * ‖y - xStar‖ ≤ ‖gradient f y‖ := by
  have hStrong :
      m * ‖y - xStar‖ ^ (2 : ℕ) ≤
        inner ℝ (gradient f y - gradient f xStar) (y - xStar) :=
    gradientStrongMonotoneOn_lowerLevelSet
      f hC2 method hLevelSetConvex m hHessianLower hxStar hy
  have hStationaryData := hStationary
  rw [isStationaryPoint_iff] at hStationaryData
  have hgrad0 : gradient f xStar = 0 := hStationaryData.1
  have hInnerLe :
      inner ℝ (gradient f y) (y - xStar) ≤ ‖gradient f y‖ * ‖y - xStar‖ := by
    exact real_inner_le_norm (gradient f y) (y - xStar)
  rw [hgrad0, sub_zero] at hStrong
  by_cases hDistZero : ‖y - xStar‖ = 0
  · have hZero : m * ‖y - xStar‖ = 0 := by simp [hDistZero]
    rw [hZero]
    exact norm_nonneg _
  · have hyNe : y ≠ xStar := by
      intro hEq
      apply hDistZero
      simp [hEq]
    have hDistPos : 0 < ‖y - xStar‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hyNe)
    nlinarith [hStrong, hInnerLe]


/-- Chapter04 Theorem 4.3.3. Let
`f : ConjugateGradientPoint n → ℝ` be twice continuously differentiable, let `method` be a
Polak-Ribiere-Polyak conjugate-gradient run with exact line search, and assume the run has the
standard stationary-continuation property once a recorded gradient vanishes. Assume the anchored
lower level set `lowerLevelSetOn Set.univ f method.x0` is convex and bounded, and assume there is
a constant `m > 0` such that the Hessian quadratic form of `f` is bounded below by `m * ‖y‖²`
for every `y : ℝ^n` and every `x ∈ lowerLevelSetOn Set.univ f method.x0`. Then the generated
sequence converges to the unique global minimizer of `f`. -/
theorem polakRibierePolyakConjugateGradient_tendsto_uniqueGlobalMinimizer
    (f : ConjugateGradientPoint n → ℝ)
    (hC2 : ContDiff ℝ 2 f)
    (method : PolakRibierePolyakConjugateGradientMethod n f)
    (hStationary : method.HasStationaryContinuation)
    (hLevelSetConvex : Convex ℝ (lowerLevelSetOn Set.univ f method.x0))
    (hLevelSetBounded : Bornology.IsBounded (lowerLevelSetOn Set.univ f method.x0))
    (m : ℝ) (hm : 0 < m)
    (hHessianLower : HasLowerLevelHessianLowerBound Set.univ f method.x0 m) :
    ∃ xStar : ConjugateGradientPoint n,
      IsMinOn f Set.univ xStar ∧
        (∀ y : ConjugateGradientPoint n, IsMinOn f Set.univ y → y = xStar) ∧
        Tendsto method.x atTop (nhds xStar) := by
  let LevelSet := lowerLevelSetOn Set.univ f method.x0
  have hDescent :
      ∀ k : ℕ, method.g k ≠ 0 → IsDescentDirectionAt f (method.x k) (method.d k) := by
    intro k hk
    -- The descent identity `⟪g_k, d_k⟫ = -‖g_k‖²` is the PRP input for Chapter 2.
    rw [IsDescentDirectionAt, method.gradient_eq k,
      prpInnerGradientDirection_eq_neg_sq f hC2 method hStationary k hk]
    have hNormSqPos : 0 < ‖method.g k‖ ^ (2 : ℕ) := by positivity
    linarith
  obtain ⟨M, hMPos, hM⟩ :=
    existsLevelSetGradientDerivativeNormBound f hC2 method.x0 hLevelSetBounded
  obtain ⟨L, hGradLipschitz⟩ :=
    gradientLipschitzOn_lowerLevelSet
      f hC2 method hLevelSetConvex hLevelSetBounded
  have hGradUniform :
      UniformContinuousOn (gradient f) (initialSublevelSet f (method.x 0)) := by
    -- The canonical initial sublevel set is exactly the anchored lower level set here.
    simpa [initialSublevelSet, method.x_zero, LevelSet, lowerLevelSetOn] using
      hGradLipschitz.uniformContinuousOn
  let κ : ℝ := 1 + M / m
  have hκ : 1 < κ := by
    dsimp [κ]
    have hFracPos : 0 < M / m := div_pos hMPos hm
    linarith
  have hAngle :
      ∀ k : ℕ, gradient f (method.x k) ≠ 0 →
        InnerProductGeometry.angle (method.d k) (-(gradient f (method.x k))) ≤
          Real.pi / 2 - (Real.pi / 2 - Real.arccos (1 / κ)) := by
    intro k hkGrad
    let θ := InnerProductGeometry.angle (method.d k) (-(gradient f (method.x k)))
    have hk : method.g k ≠ 0 := by
      simpa [method.gradient_eq k] using hkGrad
    have hGradPos : 0 < ‖gradient f (method.x k)‖ := norm_pos_iff.mpr hkGrad
    have hDirectionBound :
        ‖method.d k‖ ≤ κ * ‖gradient f (method.x k)‖ := by
      simpa [κ, method.gradient_eq k] using
        prpDirectionNorm_le_mulGradientNorm
          f hC2 method hStationary hLevelSetConvex m M hm hM hHessianLower k hk
    have hInnerEq :
        inner ℝ (gradient f (method.x k)) (method.d k) =
          -‖gradient f (method.x k)‖ ^ (2 : ℕ) := by
      simpa [method.gradient_eq k] using
        prpInnerGradientDirection_eq_neg_sq f hC2 method hStationary k hk
    have hdir_ne : method.d k ≠ 0 := by
      intro hdZero
      have hZeroInner : inner ℝ (gradient f (method.x k)) (method.d k) = 0 := by
        simp [hdZero]
      rw [hInnerEq] at hZeroInner
      have hNormZero : ‖gradient f (method.x k)‖ = 0 := by
        nlinarith
      exact hkGrad (norm_eq_zero.mp hNormZero)
    have hdir_pos : 0 < ‖method.d k‖ := norm_pos_iff.mpr hdir_ne
    have hestimate' :
        (1 / κ) * ‖gradient f (method.x k)‖ ≤
          -(inner ℝ (gradient f (method.x k)) (method.d k) / ‖method.d k‖) := by
      have hDiv :
          ‖method.d k‖ / κ ≤ ‖gradient f (method.x k)‖ := by
        exact (div_le_iff₀ (show 0 < κ by linarith)).2 (by simpa [mul_comm] using hDirectionBound)
      have hDiv' :
          1 / κ ≤ ‖gradient f (method.x k)‖ / ‖method.d k‖ := by
        have hDivScaled : (1 / κ) * ‖method.d k‖ ≤ ‖gradient f (method.x k)‖ := by
          simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hDiv
        exact (le_div_iff₀ hdir_pos).2 hDivScaled
      have hEstimate'' :
          (1 / κ) * ‖gradient f (method.x k)‖ ≤
            ‖gradient f (method.x k)‖ ^ (2 : ℕ) / ‖method.d k‖ := by
        have hMul :=
          mul_le_mul_of_nonneg_left hDiv' (norm_nonneg (gradient f (method.x k)))
        simpa [pow_two, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hMul
      have hInnerFormula :
          ‖gradient f (method.x k)‖ ^ (2 : ℕ) / ‖method.d k‖ =
            -(inner ℝ (gradient f (method.x k)) (method.d k) / ‖method.d k‖) := by
        rw [hInnerEq]
        ring
      calc
        (1 / κ) * ‖gradient f (method.x k)‖ ≤
            ‖gradient f (method.x k)‖ ^ (2 : ℕ) / ‖method.d k‖ := hEstimate''
        _ = -(inner ℝ (gradient f (method.x k)) (method.d k) / ‖method.d k‖) := hInnerFormula
    have hCosTimes :
        (1 / κ) * ‖gradient f (method.x k)‖ ≤ ‖gradient f (method.x k)‖ * Real.cos θ := by
      simpa [θ] using
        (show
          (1 / κ) * ‖gradient f (method.x k)‖ ≤
            ‖gradient f (method.x k)‖ *
              Real.cos (InnerProductGeometry.angle (method.d k)
                (-(gradient f (method.x k)))) by
          simpa [
            gradientNorm_mul_cos_angle_searchDirection_negGradient_eq_neg_gradientInner_div_norm,
            θ
          ] using hestimate')
    have hCosLower : 1 / κ ≤ Real.cos θ := by
      nlinarith
    have hθNonneg : 0 ≤ θ := by
      simpa [θ] using
        InnerProductGeometry.angle_nonneg (method.d k) (-(gradient f (method.x k)))
    have hθLePi : θ ≤ Real.pi := by
      simpa [θ] using
        InnerProductGeometry.angle_le_pi (method.d k) (-(gradient f (method.x k)))
    have hθLeArccos : θ ≤ Real.arccos (1 / κ) := by
      -- Monotonicity of `arccos` on `[0, π]` turns the cosine lower bound into the desired angle
      -- bound.
      have hArccosCmp :
          Real.arccos (Real.cos θ) ≤ Real.arccos (1 / κ) :=
        Real.arccos_le_arccos hCosLower
      simpa [Real.arccos_cos hθNonneg hθLePi] using hArccosCmp
    simpa [θ, sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using hθLeArccos
  have hMu :
      0 < Real.pi / 2 - Real.arccos (1 / κ) := by
    have hArccosLt :
        Real.arccos (1 / κ) < Real.pi / 2 :=
      (Real.arccos_lt_pi_div_two).2 (one_div_pos.mpr (lt_trans zero_lt_one hκ))
    linarith
  have hHasGradient : ∀ y : Point, HasGradientAt f (gradient f y) y := by
    intro y
    have hC1y : ContDiffAt ℝ 1 f y := (hC2.of_le (by norm_num)).contDiffAt
    exact (hC1y.differentiableAt one_ne_zero).hasGradientAt
  have hObjectiveBddBelow : BddBelow (f '' LevelSet) :=
    objective_bddBelow_image_lowerLevelSet f hC2 method.x0 hLevelSetBounded
  have hNotAtBot :
      ¬ Tendsto (fun k : ℕ ↦ f (method.x k)) atTop atBot := by
    intro hAtBot
    rcases hObjectiveBddBelow with ⟨c, hc⟩
    rw [tendsto_atTop_atBot] at hAtBot
    rcases hAtBot (c - 1) with ⟨N, hN⟩
    have hLowerN : c ≤ f (method.x N) := by
      exact hc ⟨method.x N, prp_x_mem_lowerLevelSetOn_univ f method hStationary N, rfl⟩
    have hUpperN : f (method.x N) ≤ c - 1 := hN N le_rfl
    linarith
  have hGlobalConvergence :=
    exactLineSearch_globalConvergence
      f
      method.x
      method.d
      method.α
      (Real.pi / 2 - Real.arccos (1 / κ))
      (fun k hk ↦ hDescent k (by simpa [method.gradient_eq k] using hk))
      (fun k hk ↦ method.exactLineSearch k (by simpa [method.gradient_eq k] using hk))
      (fun k hk ↦ method.iterate_eq k (by simpa [method.gradient_eq k] using hk))
      hHasGradient
      hGradUniform
      hMu
      hAngle
  have finishStationary :
      ∀ {xStar : Point},
        xStar ∈ LevelSet →
        IsStationaryPoint f xStar →
        Tendsto method.x atTop (nhds xStar) →
        IsMinOn f Set.univ xStar ∧
          (∀ y : Point, IsMinOn f Set.univ y → y = xStar) ∧
          Tendsto method.x atTop (nhds xStar) := by
    intro xStar hxStar hStationaryStar hTendstoX
    have hMinLevel : IsMinOn f LevelSet xStar := by
      -- The level-set Taylor lower bound makes the stationary point a minimizer on `LevelSet`.
      intro y hy
      have hLower :
          (1 / 2 : ℝ) * m * ‖y - xStar‖ ^ (2 : ℕ) ≤ f y - f xStar :=
        stationaryValue_lowerBound_onLevelSet
          f hC2 method hLevelSetConvex m hHessianLower hxStar hStationaryStar hy
      have hNonneg :
          0 ≤ (1 / 2 : ℝ) * m * ‖y - xStar‖ ^ (2 : ℕ) := by
        positivity
      exact sub_nonneg.mp (le_trans hNonneg hLower)
    have hMinUniv : IsMinOn f Set.univ xStar := by
      intro y hyUniv
      by_cases hyLevel : y ∈ LevelSet
      · exact hMinLevel hyLevel
      · have hyNotLe : ¬ f y ≤ f method.x0 := by
          intro hyLe
          exact hyLevel ((mem_lowerLevelSetOn Set.univ f method.x0 y).2 ⟨by simp, hyLe⟩)
        have hyGt : f method.x0 < f y := lt_of_not_ge hyNotLe
        have hxStarLe : f xStar ≤ f method.x0 :=
          ((mem_lowerLevelSetOn Set.univ f method.x0 xStar).1 hxStar).2
        exact le_of_lt (lt_of_le_of_lt hxStarLe hyGt)
    have hUnique :
        ∀ y : Point, IsMinOn f Set.univ y → y = xStar := by
      intro y hyMin
      have hyLevel : y ∈ LevelSet := by
        exact (mem_lowerLevelSetOn Set.univ f method.x0 y).2 ⟨by simp, hyMin (by simp)⟩
      have hGap :
          (1 / 2 : ℝ) * m * ‖y - xStar‖ ^ (2 : ℕ) ≤ f y - f xStar :=
        stationaryValue_lowerBound_onLevelSet
          f hC2 method hLevelSetConvex m hHessianLower hxStar hStationaryStar hyLevel
      have hValueEq : f y = f xStar := by
        apply le_antisymm
        · exact hyMin (by simp)
        · exact hMinUniv (by simp)
      have hNormSqZero : ‖y - xStar‖ ^ (2 : ℕ) = 0 := by
        nlinarith [hGap, hm]
      have hNormZero : ‖y - xStar‖ = 0 := by
        nlinarith [hNormSqZero]
      exact sub_eq_zero.mp (norm_eq_zero.mp hNormZero)
    exact ⟨hMinUniv, hUnique, hTendstoX⟩
  rcases hGlobalConvergence with hZero | hAtBotOrGrad
  · rcases hZero with ⟨k, hkGrad⟩
    have hk : method.g k = 0 := by
      simpa [method.gradient_eq k] using hkGrad
    let xStar : Point := method.x k
    have hxStar : xStar ∈ LevelSet := by
      exact prp_x_mem_lowerLevelSetOn_univ f method hStationary k
    have hStationaryStar : IsStationaryPoint f xStar := by
      simpa [xStar] using method.isStationaryPoint_of_gradient_eq_zero hk
    have hTendstoX : Tendsto method.x atTop (nhds xStar) := by
      -- Stationary continuation freezes the entire tail once a zero gradient is reached.
      have hEventuallyEq :
          (fun _ : ℕ ↦ xStar) =ᶠ[atTop] method.x := by
        rw [Filter.EventuallyEq, Filter.eventually_atTop]
        refine ⟨k, ?_⟩
        intro t ht
        simpa [xStar] using (method.x_eq_of_gradient_eq_zero hStationary hk ht).symm
      exact Tendsto.congr' hEventuallyEq tendsto_const_nhds
    exact ⟨xStar, (finishStationary hxStar hStationaryStar hTendstoX)⟩
  · rcases hAtBotOrGrad with hAtBot | hGradTendsto
    · exact False.elim (hNotAtBot hAtBot)
    · have hClosed : IsClosed LevelSet := by
        -- The canonical lower level set is a closed sublevel set of the continuous objective.
        simpa [LevelSet, lowerLevelSetOn] using isClosed_le hC2.continuous continuous_const
      have hCompact : IsCompact LevelSet :=
        (Metric.isCompact_iff_isClosed_bounded).2 ⟨hClosed, hLevelSetBounded⟩
      have hIterateMem : ∀ k : ℕ, method.x k ∈ LevelSet := by
        intro k
        exact prp_x_mem_lowerLevelSetOn_univ f method hStationary k
      rcases hCompact.tendsto_subseq hIterateMem with
        ⟨xStar, hxStar, subsequence, hSubsequenceStrictMono, hSubsequenceTendsto⟩
      have hGradSubseqTendsto :
          Tendsto (fun k : ℕ ↦ gradient f (method.x (subsequence k))) atTop (nhds 0) :=
        hGradTendsto.comp hSubsequenceStrictMono.tendsto_atTop
      have hGradContinuousAt : ContinuousAt (gradient f) xStar :=
        continuousAt_gradient_of_contDiffAt
          (f := f)
          (show ContDiffAt ℝ 1 f xStar from (hC2.of_le (by norm_num)).contDiffAt)
      have hGradAtStar :
          Tendsto (fun k : ℕ ↦ gradient f (method.x (subsequence k))) atTop
            (nhds (gradient f xStar)) := by
        exact hGradContinuousAt.tendsto.comp hSubsequenceTendsto
      have hGradZero : gradient f xStar = 0 :=
        tendsto_nhds_unique hGradAtStar hGradSubseqTendsto
      have hStationaryStar : IsStationaryPoint f xStar := by
        have hC1Star : ContDiffAt ℝ 1 f xStar := (hC2.of_le (by norm_num)).contDiffAt
        exact (isStationaryPoint_iff f xStar).2
          ⟨hGradZero, hC1Star.differentiableAt one_ne_zero⟩
      have hTendstoX : Tendsto method.x atTop (nhds xStar) := by
        -- Strong monotonicity turns gradient convergence into convergence of the iterates
        -- themselves.
        have hGradNormTendsto :
            Tendsto (fun k : ℕ ↦ ‖gradient f (method.x k)‖) atTop (nhds 0) := by
          simpa using hGradTendsto.norm
        rw [Metric.tendsto_atTop]
        intro ε hε
        have hmε : 0 < m * ε := mul_pos hm hε
        rcases Metric.tendsto_atTop.1 hGradNormTendsto (m * ε) hmε with ⟨N, hN⟩
        refine ⟨N, ?_⟩
        intro k hk
        have hGradSmall : ‖gradient f (method.x k)‖ < m * ε := by
          simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg _)] using hN k hk
        have hDistBound :
            m * dist (method.x k) xStar ≤ ‖gradient f (method.x k)‖ := by
          simpa [dist_eq_norm] using
            gradientNorm_ge_mul_dist_of_stationary_onLevelSet
              f hC2 method hLevelSetConvex m hm hHessianLower hxStar hStationaryStar
              (hIterateMem k)
        have hDistSmall : dist (method.x k) xStar < ε := by
          nlinarith
        exact hDistSmall
      exact ⟨xStar, (finishStationary hxStar hStationaryStar hTendstoX)⟩

end
