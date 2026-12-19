/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.PSeries
import Mathlib.Order.Filter.ENNReal
import Mathlib.Order.Filter.Extr
import Mathlib.Topology.Instances.NNReal.Lemmas
import SunYuanOptimizationTheoryMethods.Chapter01.Theorem_1_3_19
import SunYuanOptimizationTheoryMethods.Chapter02.Definition_2_5_extra_3
import SunYuanOptimizationTheoryMethods.Chapter02.Lemma_2_5_6
import SunYuanOptimizationTheoryMethods.Chapter04.Theorem_4_3_4

noncomputable section

open Filter

section

variable {n : ℕ}

local notation "Point" => ConjugateGradientPoint n

namespace ConjugateGradientRun

/-- A nonlinear conjugate-gradient run is a Fletcher-Reeves run when it starts in the
steepest-descent direction, each nonstationary/nonterminated step satisfies the textbook
Fletcher-Reeves direction recurrence, and stationary continuation keeps the run fixed after a
zero-gradient step. This is a run-level bridge/view carrying the source method-specific data
without adding the exact-line-search field baked into `FletcherReevesMethod`. -/
structure FletcherReeves (f : Point → ℝ) (method : ConjugateGradientRun Point f) where
  direction_zero : method.d 0 = -method.g 0
  direction_update (k : ℕ) (hk : method.g k ≠ 0) (hkNext : method.g (k + 1) ≠ 0) :
      method.d (k + 1) =
        -method.g (k + 1) +
          fletcherReevesCoefficient (method.g k) (method.g (k + 1)) • method.d k
  stationaryContinuation : method.HasStationaryContinuation

end ConjugateGradientRun

namespace ConjugateGradientRun

/-- Helper for Chapter04 Theorem 4.3.5: a strong Wolfe step is also a weak Wolfe-Powell step
once the initial directional derivative is known to be negative. -/
lemma strongWolfeCondition_toWolfePowellCondition_of_neg_deriv0
    {φ φ' : ℝ → ℝ} {ρ σ α : ℝ}
    (hStrong : StrongWolfeCondition φ φ' ρ σ α)
    (hDeriv0Neg : φ' 0 < 0) :
    WolfePowellCondition φ φ' ρ σ α := by
  -- Expand the strong-Wolfe fields, then recover the weak curvature inequality from the
  -- absolute-value slope bound and the negative initial slope.
  rcases strongWolfeCondition_iff.mp hStrong with ⟨hParams, hα, hDec, hCurv⟩
  refine wolfePowellCondition_iff.mpr ⟨hParams, hα, hDec, ?_⟩
  have hLower : -(-σ * φ' 0) ≤ φ' α :=
    (abs_le.mp hCurv).1
  have hDeriv0Neg' : φ' 0 < 0 := hDeriv0Neg
  nlinarith [hLower, hDeriv0Neg']

/-- Helper for Chapter04 Theorem 4.3.5: the Fletcher-Reeves ratio at step `k + 1` rewrites to
`-1` plus the normalized cross term with the previous direction. -/
lemma fletcherReeves_directionRatioStepEq
    {f : Point → ℝ} {method : ConjugateGradientRun Point f}
    (hFletcherReeves : ConjugateGradientRun.FletcherReeves f method)
    (k : ℕ)
    (hk : method.g k ≠ 0)
    (hkNext : method.g (k + 1) ≠ 0) :
    method.directionRatio (k + 1) =
      -1 + inner ℝ (method.g (k + 1)) (method.d k) / ‖method.g k‖ ^ (2 : ℕ) := by
  have hPrevDenNe : ‖method.g k‖ ^ (2 : ℕ) ≠ 0 := by
    exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hk)
  have hNextDenNe : ‖method.g (k + 1)‖ ^ (2 : ℕ) ≠ 0 := by
    exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hkNext)
  -- Expand the Fletcher-Reeves update, then isolate the previous-direction cross term.
  calc
    method.directionRatio (k + 1) =
        (-(‖method.g (k + 1)‖ ^ (2 : ℕ)) +
            (‖method.g (k + 1)‖ ^ (2 : ℕ) / ‖method.g k‖ ^ (2 : ℕ)) *
              inner ℝ (method.g (k + 1)) (method.d k)) /
          ‖method.g (k + 1)‖ ^ (2 : ℕ) := by
      simp [ConjugateGradientRun.directionRatio, hFletcherReeves.direction_update k hk hkNext,
        fletcherReevesCoefficient, inner_add_right, inner_smul_right]
    _ = -1 + inner ℝ (method.g (k + 1)) (method.d k) / ‖method.g k‖ ^ (2 : ℕ) := by
      field_simp [hPrevDenNe, hNextDenNe]

/-- Helper for Chapter04 Theorem 4.3.5: the strong Wolfe curvature condition gives the
two-sided one-step estimate for the run-level Fletcher-Reeves direction ratio. -/
lemma fletcherReeves_directionRatioStepBounds
    {f : Point → ℝ} {method : ConjugateGradientRun Point f}
    (hFletcherReeves : ConjugateGradientRun.FletcherReeves f method)
    (hWolfe : ConjugateGradientRun.StrongWolfePowell f method)
    (k : ℕ)
    (hk : method.g k ≠ 0)
    (hkNext : method.g (k + 1) ≠ 0) :
    -1 + hWolfe.σ * method.directionRatio k ≤
      method.directionRatio (k + 1) ∧
      method.directionRatio (k + 1) ≤
        -1 - hWolfe.σ * method.directionRatio k := by
  have hPrevDenPos : 0 < ‖method.g k‖ ^ (2 : ℕ) := by
    exact pow_pos (norm_pos_iff.mpr hk) 2
  have hCurvDiv :=
    div_le_div_of_nonneg_right (hWolfe.strongCurvature k hk) hPrevDenPos.le
  have hRatioAbs :
      |inner ℝ (method.g (k + 1)) (method.d k) / ‖method.g k‖ ^ (2 : ℕ)| ≤
        -hWolfe.σ * method.directionRatio k := by
    -- Divide the strong-curvature bound by the positive previous norm square.
    simpa [ConjugateGradientRun.directionRatio, abs_div, abs_of_nonneg hPrevDenPos.le,
      div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hCurvDiv
  rcases abs_le.mp hRatioAbs with ⟨hLowerCross, hUpperCross⟩
  have hStepEq :=
    fletcherReeves_directionRatioStepEq hFletcherReeves k hk hkNext
  constructor
  · -- Insert the lower cross-term bound into the ratio recurrence.
    nlinarith [hLowerCross, hStepEq]
  · -- Insert the upper cross-term bound into the ratio recurrence.
    nlinarith [hUpperCross, hStepEq]

/-- Helper for Chapter04 Theorem 4.3.5: a geometric partial sum with ratio `σ ∈ [0, 1)` is
bounded by the infinite geometric series. -/
lemma geometricPartialSum_le_inv_one_sub_of_nonneg_lt_one
    {σ : ℝ} (hσNonneg : 0 ≤ σ) (hσLtOne : σ < 1) (k : ℕ) :
    Finset.sum (Finset.range (k + 1)) (fun j ↦ σ ^ j) ≤ 1 / (1 - σ) := by
  have hSummable : Summable (fun j : ℕ ↦ σ ^ j) :=
    summable_geometric_of_lt_one hσNonneg hσLtOne
  have hPartialLe :
      Finset.sum (Finset.range (k + 1)) (fun j ↦ σ ^ j) ≤
        ∑' j : ℕ, σ ^ j :=
    hSummable.sum_le_tsum _ (fun _ _ ↦ pow_nonneg hσNonneg _)
  -- Compare the finite partial sum with the closed form of the infinite geometric series.
  calc
    Finset.sum (Finset.range (k + 1)) (fun j ↦ σ ^ j) ≤ ∑' j : ℕ, σ ^ j := hPartialLe
    _ = 1 / (1 - σ) := by
      simpa [one_div] using tsum_geometric_of_lt_one hσNonneg hσLtOne

/-- Helper for Chapter04 Theorem 4.3.5: every nonstationary Fletcher-Reeves stage satisfies the
same geometric direction-ratio bounds as in Theorem 4.3.4. -/
lemma fletcherReeves_directionRatio_bounds
    {f : Point → ℝ} {method : ConjugateGradientRun Point f}
    (hFletcherReeves : ConjugateGradientRun.FletcherReeves f method)
    (hWolfe : ConjugateGradientRun.StrongWolfePowell f method)
    (k : ℕ)
    (hk : method.g k ≠ 0) :
    -(Finset.sum (Finset.range (k + 1)) fun j ↦ hWolfe.σ ^ j) ≤
      method.directionRatio k ∧
      method.directionRatio k ≤
        -2 + Finset.sum (Finset.range (k + 1)) (fun j ↦ hWolfe.σ ^ j) := by
  -- Induct on the stage while using stationary continuation to propagate any previous zero
  -- gradient forward, contradicting the present nonstationary hypothesis.
  induction k with
  | zero =>
      have hDenPos : 0 < ‖method.g 0‖ ^ (2 : ℕ) := by
        exact pow_pos (norm_pos_iff.mpr hk) 2
      have hDenNe : ‖method.g 0‖ ^ (2 : ℕ) ≠ 0 := ne_of_gt hDenPos
      have hRatioZero : method.directionRatio 0 = -1 := by
        -- At the initial stage the search direction is exactly `-g₀`.
        calc
          method.directionRatio 0 =
              (-(‖method.g 0‖ ^ (2 : ℕ))) / ‖method.g 0‖ ^ (2 : ℕ) := by
            simp [ConjugateGradientRun.directionRatio, hFletcherReeves.direction_zero]
          _ = -1 := by
            calc
              (-(‖method.g 0‖ ^ (2 : ℕ))) / ‖method.g 0‖ ^ (2 : ℕ) =
                  -((‖method.g 0‖ ^ (2 : ℕ)) / ‖method.g 0‖ ^ (2 : ℕ)) := by
                ring
              _ = -1 := by
                rw [div_self hDenNe]
      constructor
      · -- The lower bound reduces to the identity `-1 ≤ -1`.
        norm_num [hRatioZero]
      · -- The upper bound reduces to the identity `-1 ≤ -1`.
        norm_num [hRatioZero]
  | succ k ih =>
      have hσPos : 0 < hWolfe.σ := by
        exact lt_trans hWolfe.wolfeParameters.rho_pos hWolfe.wolfeParameters.rho_lt_sigma
      have hkPrev : method.g k ≠ 0 := by
        intro hkPrevZero
        exact hk <|
          method.g_eq_zero_of_gradient_eq_zero hFletcherReeves.stationaryContinuation
            hkPrevZero (Nat.le_succ k)
      rcases ih hkPrev with ⟨hLowerPrev, _⟩
      rcases fletcherReeves_directionRatioStepBounds hFletcherReeves hWolfe k hkPrev hk with
          ⟨hLowerStep, hUpperStep⟩
      have hGeomSucc :
          Finset.sum (Finset.range (k + 2)) (fun j ↦ hWolfe.σ ^ j) =
            hWolfe.σ * Finset.sum (Finset.range (k + 1)) (fun j ↦ hWolfe.σ ^ j) + 1 := by
        simpa using (geom_sum_succ (x := hWolfe.σ) (n := k + 1))
      constructor
      · -- Combine the previous lower bound with the one-step lower recurrence.
        have hAux :
            -1 - hWolfe.σ * Finset.sum (Finset.range (k + 1)) (fun j ↦ hWolfe.σ ^ j) ≤
              method.directionRatio (k + 1) := by
          nlinarith [hLowerPrev, hLowerStep, hσPos]
        rw [hGeomSucc]
        nlinarith [hAux]
      · -- Combine the previous lower bound with the one-step upper recurrence.
        have hAux :
            method.directionRatio (k + 1) ≤
              -1 + hWolfe.σ *
                Finset.sum (Finset.range (k + 1)) (fun j ↦ hWolfe.σ ^ j) := by
          nlinarith [hLowerPrev, hUpperStep, hσPos]
        rw [hGeomSucc]
        nlinarith [hAux]

/-- Helper for Chapter04 Theorem 4.3.5: the no-zero branch can reuse the stagewise ratio bounds
without repeating the stationary-continuation argument. -/
lemma fletcherReeves_directionRatio_bounds_of_noZero
    {f : Point → ℝ} {method : ConjugateGradientRun Point f}
    (hFletcherReeves : ConjugateGradientRun.FletcherReeves f method)
    (hWolfe : ConjugateGradientRun.StrongWolfePowell f method)
    (hNoZero : ∀ k : ℕ, method.g k ≠ 0)
    (k : ℕ) :
    -(Finset.sum (Finset.range (k + 1)) fun j ↦ hWolfe.σ ^ j) ≤
      method.directionRatio k ∧
      method.directionRatio k ≤
        -2 + Finset.sum (Finset.range (k + 1)) (fun j ↦ hWolfe.σ ^ j) :=
  fletcherReeves_directionRatio_bounds hFletcherReeves hWolfe k (hNoZero k)

/-- Helper for Chapter04 Theorem 4.3.5: under the no-zero branch, every run-level Fletcher-Reeves
search direction has strictly negative gradient pairing. -/
lemma fletcherReeves_descentDirection_inner_neg_of_noZero
    {f : Point → ℝ} {method : ConjugateGradientRun Point f}
    (hFletcherReeves : ConjugateGradientRun.FletcherReeves f method)
    (hWolfe : ConjugateGradientRun.StrongWolfePowell f method)
    (hNoZero : ∀ k : ℕ, method.g k ≠ 0)
    (k : ℕ) :
    inner ℝ (method.g k) (method.d k) < 0 := by
  have hσPos : 0 < hWolfe.σ := by
    exact lt_trans hWolfe.wolfeParameters.rho_pos hWolfe.wolfeParameters.rho_lt_sigma
  have hσNonneg : 0 ≤ hWolfe.σ := le_of_lt hσPos
  have hUpper :=
    (fletcherReeves_directionRatio_bounds_of_noZero hFletcherReeves hWolfe hNoZero k).2
  have hGeomLtTwo :
      Finset.sum (Finset.range (k + 1)) (fun j ↦ hWolfe.σ ^ j) < 2 :=
    geometricPartialSum_lt_two_of_nonneg_lt_half hσNonneg hWolfe.sigma_lt_half k
  have hRatioNeg : method.directionRatio k < 0 := by
    -- The geometric upper bound is strict because `σ < 1 / 2`.
    nlinarith [hUpper, hGeomLtTwo]
  have hDenPos : 0 < ‖method.g k‖ ^ (2 : ℕ) := by
    exact pow_pos (norm_pos_iff.mpr (hNoZero k)) 2
  have hRatioExpr :
      inner ℝ (method.g k) (method.d k) / ‖method.g k‖ ^ (2 : ℕ) < 0 := by
    simpa [ConjugateGradientRun.directionRatio] using hRatioNeg
  -- A negative normalized ratio forces the numerator itself to be negative.
  by_contra hInnerNonneg
  have hInnerNonneg' : 0 ≤ inner ℝ (method.g k) (method.d k) := le_of_not_gt hInnerNonneg
  have hDivNonneg :
      0 ≤ inner ℝ (method.g k) (method.d k) / ‖method.g k‖ ^ (2 : ℕ) :=
    div_nonneg hInnerNonneg' hDenPos.le
  linarith

/-- Helper for Chapter04 Theorem 4.3.5: every Fletcher-Reeves iterate stays in the anchored lower
level set once the run either follows Armijo steps or stays fixed after a zero gradient. -/
lemma fletcherReeves_x_mem_lowerLevelSetOn_univ
    {f : Point → ℝ} {method : ConjugateGradientRun Point f}
    (hFletcherReeves : ConjugateGradientRun.FletcherReeves f method)
    (hWolfe : ConjugateGradientRun.StrongWolfePowell f method)
    (k : ℕ) :
    method.x k ∈ lowerLevelSetOn Set.univ f method.x0 := by
  induction k with
  | zero =>
      -- The initial iterate belongs to its own anchored lower level set.
      simp [lowerLevelSetOn, method.x_zero]
  | succ k ih =>
      by_cases hkZero : method.g k = 0
      · -- Stationary continuation keeps the next iterate fixed after a zero gradient.
        have hEq : method.x (k + 1) = method.x k :=
          hFletcherReeves.stationaryContinuation k hkZero
        simpa [hEq] using ih
      · have hPrevLevel :
            f (method.x k) ≤ f method.x0 :=
          ((mem_lowerLevelSetOn Set.univ f method.x0 (method.x k)).1 ih).2
        have hArmijo :
            f (method.x (k + 1)) ≤
              f (method.x k) + hWolfe.ρ * method.α k *
                inner ℝ (method.g k) (method.d k) := by
          simpa [hWolfe.update k hkZero] using hWolfe.armijo k hkZero
        have hInnerNeg :
            inner ℝ (method.g k) (method.d k) < 0 := by
          have hσPos : 0 < hWolfe.σ := by
            exact lt_trans hWolfe.wolfeParameters.rho_pos hWolfe.wolfeParameters.rho_lt_sigma
          have hσNonneg : 0 ≤ hWolfe.σ := le_of_lt hσPos
          have hUpper :=
            (fletcherReeves_directionRatio_bounds hFletcherReeves hWolfe k hkZero).2
          have hGeomLtTwo :
              Finset.sum (Finset.range (k + 1)) (fun j ↦ hWolfe.σ ^ j) < 2 :=
            geometricPartialSum_lt_two_of_nonneg_lt_half hσNonneg hWolfe.sigma_lt_half k
          have hRatioNeg : method.directionRatio k < 0 := by
            nlinarith [hUpper, hGeomLtTwo]
          have hDenPos : 0 < ‖method.g k‖ ^ (2 : ℕ) := by
            exact pow_pos (norm_pos_iff.mpr hkZero) 2
          have hRatioExpr :
              inner ℝ (method.g k) (method.d k) / ‖method.g k‖ ^ (2 : ℕ) < 0 := by
            simpa [ConjugateGradientRun.directionRatio] using hRatioNeg
          by_contra hInnerNonneg
          have hInnerNonneg' : 0 ≤ inner ℝ (method.g k) (method.d k) :=
            le_of_not_gt hInnerNonneg
          have hDivNonneg :
              0 ≤ inner ℝ (method.g k) (method.d k) / ‖method.g k‖ ^ (2 : ℕ) :=
            div_nonneg hInnerNonneg' hDenPos.le
          linarith
        have hRhoAlphaPos : 0 < hWolfe.ρ * method.α k := by
          exact mul_pos hWolfe.wolfeParameters.rho_pos (hWolfe.alpha_pos k hkZero)
        have hStepMonotone : f (method.x (k + 1)) ≤ f (method.x k) := by
          have hProdNeg :
              hWolfe.ρ * method.α k * inner ℝ (method.g k) (method.d k) < 0 :=
            mul_neg_of_pos_of_neg hRhoAlphaPos hInnerNeg
          linarith
        exact (mem_lowerLevelSetOn Set.univ f method.x0 (method.x (k + 1))).2
          ⟨by simp, le_trans hStepMonotone hPrevLevel⟩

/-- Helper for Chapter04 Theorem 4.3.5: a nonstationary Fletcher-Reeves search direction cannot
vanish, because its gradient pairing is strictly negative on the no-zero branch. -/
lemma fletcherReeves_direction_ne_of_noZero
    {f : Point → ℝ} {method : ConjugateGradientRun Point f}
    (hFletcherReeves : ConjugateGradientRun.FletcherReeves f method)
    (hWolfe : ConjugateGradientRun.StrongWolfePowell f method)
    (hNoZero : ∀ k : ℕ, method.g k ≠ 0)
    {k : ℕ} :
    method.d k ≠ 0 := by
  -- The strict descent pairing rules out the zero direction.
  intro hdZero
  have hInnerNeg :
      inner ℝ (method.g k) (method.d k) < 0 :=
    fletcherReeves_descentDirection_inner_neg_of_noZero
      hFletcherReeves hWolfe hNoZero k
  simp [hdZero] at hInnerNeg

/-- Helper for Chapter04 Theorem 4.3.5: finite sums of consecutive objective drops telescope to
the endpoint objective gap. -/
lemma sumRangeAdjacentSub (a : ℕ → ℝ) (N : ℕ) :
    Finset.sum (Finset.range N) (fun i ↦ a i - a (i + 1)) = a 0 - a N := by
  induction N with
  | zero =>
      simp
  | succ N ih =>
      -- Peel off the last summand and close the remaining prefix by induction.
      rw [Finset.sum_range_succ, ih]
      ring

/-- Helper for Chapter04 Theorem 4.3.5: a nonnegative real sequence with no positive eventual
lower bound has `liminf = 0`. -/
lemma liminf_eq_zero_of_noPositiveEventualLowerBound
    (u : ℕ → ℝ)
    (hu_nonneg : ∀ k : ℕ, 0 ≤ u k)
    (h_noLower :
      ¬ ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ k : ℕ in atTop, δ ≤ u k) :
    Filter.liminf u Filter.atTop = 0 := by
  let uNN : ℕ → NNReal := fun k ↦ ⟨u k, hu_nonneg k⟩
  have hNN : Filter.liminf uNN Filter.atTop = 0 := by
    by_contra hliminf
    have hpos : 0 < Filter.liminf uNN Filter.atTop := by
      exact pos_iff_ne_zero.mpr hliminf
    have hhalf :
        Filter.liminf uNN Filter.atTop / 2 <
          Filter.liminf uNN Filter.atTop := by
      -- Halving a positive `liminf` gives a smaller positive candidate tail lower bound.
      simpa using half_lt_self hpos
    have hEvent :
        ∀ᶠ k : ℕ in atTop,
          Filter.liminf uNN Filter.atTop / 2 < uNN k := by
      -- The `NNReal` liminf API turns the positive `liminf` into an eventual strict lower bound.
      exact eventually_lt_of_lt_liminf hhalf ⟨0, by simp⟩
    have hEventReal :
        ∀ᶠ k : ℕ in atTop,
          ((Filter.liminf uNN Filter.atTop / 2 : NNReal) : ℝ) ≤ u k := by
      -- Transport the `NNReal` eventual bound back to the original real sequence.
      filter_upwards [hEvent] with k hk
      have hkReal :
          ((Filter.liminf uNN Filter.atTop / 2 : NNReal) : ℝ) < u k := by
        exact_mod_cast hk
      exact le_of_lt hkReal
    exact
      h_noLower
        ⟨((Filter.liminf uNN Filter.atTop / 2 : NNReal) : ℝ), by positivity, hEventReal⟩
  have hCast : ((Filter.liminf uNN Filter.atTop : NNReal) : ℝ) = 0 := by
    exact_mod_cast hNN
  -- Identify the real liminf with the transported `NNReal` liminf.
  change Filter.liminf (fun k : ℕ ↦ ((uNN k : NNReal) : ℝ)) Filter.atTop = 0
  have hToReal :
      Filter.liminf (fun k : ℕ ↦ ((uNN k : NNReal) : ℝ)) Filter.atTop =
        ((Filter.liminf uNN Filter.atTop : NNReal) : ℝ) :=
    NNReal.toReal_liminf
  exact (by simpa [uNN] using hToReal.trans hCast)

/-- Helper for Chapter04 Theorem 4.3.5: every `C²` point of `f` has a continuous derivative
field `x ↦ fderiv ℝ (gradient f) x` at that point. -/
lemma continuousAt_gradientFDeriv_of_contDiffAt
    {f : Point → ℝ} {x : Point}
    (hC2 : ContDiffAt ℝ 2 f x) :
    ContinuousAt (fderiv ℝ (gradient f)) x := by
  -- Differentiate `fderiv ℝ f` once, then transport the result through the Riesz isomorphism
  -- defining the gradient field.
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

/-- Helper for Chapter04 Theorem 4.3.5: a `C²` objective has a differentiable gradient field at
every point. -/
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

/-- Helper for Chapter04 Theorem 4.3.5: compactness of the bounded closed lower level set makes
the objective values on that level set bounded below. -/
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
  -- Continuous images of compact sets are compact, hence bounded below in `ℝ`.
  exact hCompact.bddBelow_image hC2.continuous.continuousOn

/-- Helper for Chapter04 Theorem 4.3.5: a bounded anchored lower level set is contained in one
closed ball on which `gradient f` is Lipschitz. -/
lemma existsClosedBallGradientLipschitzContainingLevelSet
    {f : Point → ℝ}
    (hC2 : ContDiff ℝ 2 f)
    (x0 : Point)
    (hLevelSetBounded : Bornology.IsBounded (lowerLevelSetOn Set.univ f x0)) :
    ∃ R M : ℝ, ∃ hMPos : 0 < M,
      lowerLevelSetOn Set.univ f x0 ⊆ Metric.closedBall (0 : Point) R ∧
      LipschitzOnWith ⟨M, le_of_lt hMPos⟩ (gradient f) (Metric.closedBall (0 : Point) R) := by
  obtain ⟨R0, hR0Ball⟩ :=
    hLevelSetBounded.subset_closedBall (0 : Point)
  let R : ℝ := max R0 0
  let K : Set Point := Metric.closedBall (0 : Point) R
  have hLevelSubsetBall :
      lowerLevelSetOn Set.univ f x0 ⊆ K := by
    intro z hz
    exact Metric.closedBall_subset_closedBall (le_max_left _ _) (hR0Ball hz)
  have hKCompact : IsCompact K := by
    simpa [K] using (isCompact_closedBall (0 : Point) R)
  have hDerivNormCont :
      ContinuousOn (fun z : Point ↦ ‖fderiv ℝ (gradient f) z‖) K := by
    intro z hz
    -- The derivative field is continuous at each point of the closed ball under the global `C²`
    -- hypothesis.
    have hCont :
        ContinuousAt (fun w : Point ↦ ‖fderiv ℝ (gradient f) w‖) z :=
      (continuousAt_gradientFDeriv_of_contDiffAt (f := f) (x := z) hC2.contDiffAt).norm
    exact hCont.continuousWithinAt
  have hImageCompact :
      IsCompact ((fun z : Point ↦ ‖fderiv ℝ (gradient f) z‖) '' K) :=
    hKCompact.image_of_continuousOn hDerivNormCont
  have hZeroMemK : (0 : Point) ∈ K := by
    simp [K, R]
  have hImageNonempty :
      ((fun z : Point ↦ ‖fderiv ℝ (gradient f) z‖) '' K).Nonempty := by
    refine ⟨‖fderiv ℝ (gradient f) 0‖, ?_⟩
    exact ⟨0, hZeroMemK, rfl⟩
  obtain ⟨M0, hM0Greatest⟩ := hImageCompact.exists_isGreatest hImageNonempty
  let M : ℝ := max 1 M0
  have hMPos : 0 < M := by
    dsimp [M]
    exact lt_of_lt_of_le zero_lt_one (le_max_left 1 M0)
  have hMbound :
      ∀ z ∈ K, ‖fderiv ℝ (gradient f) z‖ ≤ M := by
    intro z hz
    exact le_trans (hM0Greatest.2 ⟨z, hz, rfl⟩) (le_max_right 1 M0)
  refine ⟨R, M, hMPos, hLevelSubsetBall, ?_⟩
  -- Package the operator-norm bound on the convex ball as a Lipschitz bound for `gradient f`.
  refine Convex.lipschitzOnWith_of_nnnorm_fderiv_le (𝕜 := ℝ) ?_ ?_ (convex_closedBall _ _)
  · intro z hz
    exact differentiableAt_gradient_of_contDiffAt (f := f) (x := z) hC2.contDiffAt
  · intro z hz
    rw [← NNReal.coe_le_coe]
    change ‖fderiv ℝ (gradient f) z‖ ≤ M
    exact hMbound z hz

/-- Helper for Chapter04 Theorem 4.3.5: the normalized Fletcher-Reeves direction norm expands in
the exact additive normal form used by the step recurrence. -/
lemma fletcherReeves_directionNormSqDivGradientNormPowFour_expand
    {f : Point → ℝ} {method : ConjugateGradientRun Point f}
    (hFletcherReeves : ConjugateGradientRun.FletcherReeves f method)
    (hNoZero : ∀ k : ℕ, method.g k ≠ 0)
    (k : ℕ) :
    ‖method.d (k + 1)‖ ^ (2 : ℕ) / ‖method.g (k + 1)‖ ^ (4 : ℕ) =
      1 / ‖method.g (k + 1)‖ ^ (2 : ℕ) +
        ((-(2 * (inner ℝ (method.g (k + 1)) (method.d k) / ‖method.g k‖ ^ (2 : ℕ)))) /
            ‖method.g (k + 1)‖ ^ (2 : ℕ) +
          ‖method.d k‖ ^ (2 : ℕ) / ‖method.g k‖ ^ (4 : ℕ)) := by
  have hk : method.g k ≠ 0 := hNoZero k
  have hkNext : method.g (k + 1) ≠ 0 := hNoZero (k + 1)
  have hNormPrevNe : ‖method.g k‖ ≠ 0 := norm_ne_zero_iff.mpr hk
  have hNormNextNe : ‖method.g (k + 1)‖ ≠ 0 := norm_ne_zero_iff.mpr hkNext
  have hNormPrevSqNe : ‖method.g k‖ ^ (2 : ℕ) ≠ 0 := pow_ne_zero 2 hNormPrevNe
  have hNormNextSqNe : ‖method.g (k + 1)‖ ^ (2 : ℕ) ≠ 0 := pow_ne_zero 2 hNormNextNe
  have hNormPrevPowFourNe : ‖method.g k‖ ^ (4 : ℕ) ≠ 0 := pow_ne_zero 4 hNormPrevNe
  have hNormNextPowFourNe : ‖method.g (k + 1)‖ ^ (4 : ℕ) ≠ 0 := pow_ne_zero 4 hNormNextNe
  have hNum :
      ‖method.d (k + 1)‖ ^ (2 : ℕ) =
        ‖method.g (k + 1)‖ ^ (2 : ℕ) -
          2 * (‖method.g (k + 1)‖ ^ (2 : ℕ) / ‖method.g k‖ ^ (2 : ℕ)) *
            inner ℝ (method.g (k + 1)) (method.d k) +
          (‖method.g (k + 1)‖ ^ (2 : ℕ) / ‖method.g k‖ ^ (2 : ℕ)) ^ (2 : ℕ) *
            ‖method.d k‖ ^ (2 : ℕ) := by
    -- Expand the Fletcher-Reeves direction update and rewrite inner squares as norm squares.
    rw [hFletcherReeves.direction_update k hk hkNext, ← real_inner_self_eq_norm_sq,
      real_inner_add_add_self]
    simp [fletcherReevesCoefficient, norm_smul, pow_two,
      sub_eq_add_neg, mul_comm, mul_left_comm, mul_assoc]
    rw [inner_smul_right]
    ring
  -- Normalize every term onto the common denominator `‖g_{k+1}‖⁴`.
  rw [hNum]
  field_simp [hNormPrevSqNe, hNormNextSqNe, hNormPrevPowFourNe, hNormNextPowFourNe]
  ring

/-- Helper for Chapter04 Theorem 4.3.5: the ratio lower bound gives the exact mixed-term bound
used in the normalized Fletcher-Reeves recurrence. -/
lemma fletcherReeves_crossTermDivGradientNormSq_le_sigmaDivOneSubSigma
    {f : Point → ℝ} {method : ConjugateGradientRun Point f}
    (hFletcherReeves : ConjugateGradientRun.FletcherReeves f method)
    (hWolfe : ConjugateGradientRun.StrongWolfePowell f method)
    (hNoZero : ∀ k : ℕ, method.g k ≠ 0)
    (k : ℕ) :
    (-(2 * (inner ℝ (method.g (k + 1)) (method.d k) / ‖method.g k‖ ^ (2 : ℕ)))) /
        ‖method.g (k + 1)‖ ^ (2 : ℕ) ≤
      (2 * (hWolfe.σ / (1 - hWolfe.σ))) / ‖method.g (k + 1)‖ ^ (2 : ℕ) := by
  have hk : method.g k ≠ 0 := hNoZero k
  have hkNext : method.g (k + 1) ≠ 0 := hNoZero (k + 1)
  have hσPos : 0 < hWolfe.σ := by
    exact lt_trans hWolfe.wolfeParameters.rho_pos hWolfe.wolfeParameters.rho_lt_sigma
  have hσNonneg : 0 ≤ hWolfe.σ := le_of_lt hσPos
  have hσLtOne : hWolfe.σ < 1 := by
    linarith [hWolfe.sigma_lt_half]
  have hOneSubPos : 0 < 1 - hWolfe.σ := by
    linarith [hWolfe.sigma_lt_half]
  have hRatioLower :=
    (fletcherReeves_directionRatio_bounds_of_noZero hFletcherReeves hWolfe hNoZero (k + 1)).1
  have hGeomLe :
      Finset.sum (Finset.range (k + 2)) (fun j ↦ hWolfe.σ ^ j) ≤ 1 / (1 - hWolfe.σ) :=
    geometricPartialSum_le_inv_one_sub_of_nonneg_lt_one hσNonneg hσLtOne (k + 1)
  have hRatioLower' :
      -(1 / (1 - hWolfe.σ)) ≤ method.directionRatio (k + 1) := by
    have hNegGeom :
        -(1 / (1 - hWolfe.σ)) ≤
          -(Finset.sum (Finset.range (k + 2)) fun j ↦ hWolfe.σ ^ j) := by
      nlinarith [hGeomLe]
    exact le_trans hNegGeom hRatioLower
  have hStepEq := fletcherReeves_directionRatioStepEq hFletcherReeves k hk hkNext
  have hCrossLower :
      -(hWolfe.σ / (1 - hWolfe.σ)) ≤
        inner ℝ (method.g (k + 1)) (method.d k) / ‖method.g k‖ ^ (2 : ℕ) := by
    -- Rewrite the next-step ratio once, then isolate the mixed inner-product term.
    rw [hStepEq] at hRatioLower'
    have hCrossLower' :
        1 - 1 / (1 - hWolfe.σ) ≤
          inner ℝ (method.g (k + 1)) (method.d k) / ‖method.g k‖ ^ (2 : ℕ) := by
      linarith
    have hRewrite :
        1 - 1 / (1 - hWolfe.σ) = -(hWolfe.σ / (1 - hWolfe.σ)) := by
      field_simp [hOneSubPos.ne']
      ring
    calc
      -(hWolfe.σ / (1 - hWolfe.σ)) = 1 - 1 / (1 - hWolfe.σ) := by
        simpa using hRewrite.symm
      _ ≤ inner ℝ (method.g (k + 1)) (method.d k) / ‖method.g k‖ ^ (2 : ℕ) := hCrossLower'
  have hScaled :
      -(2 * (inner ℝ (method.g (k + 1)) (method.d k) / ‖method.g k‖ ^ (2 : ℕ))) ≤
        2 * (hWolfe.σ / (1 - hWolfe.σ)) := by
    nlinarith [hCrossLower]
  have hNextDenPos : 0 < ‖method.g (k + 1)‖ ^ (2 : ℕ) := by
    exact pow_pos (norm_pos_iff.mpr hkNext) 2
  -- Divide the mixed-term inequality by the positive next gradient norm square.
  exact div_le_div_of_nonneg_right hScaled hNextDenPos.le

/-- Helper for Chapter04 Theorem 4.3.5: the normalized Fletcher-Reeves direction norm is bounded
one step at a time by the next inverse gradient square and the previous normalized norm. -/
lemma fletcherReeves_directionNormSqDivGradientNormPowFour_step_le
    {f : Point → ℝ} {method : ConjugateGradientRun Point f}
    (hFletcherReeves : ConjugateGradientRun.FletcherReeves f method)
    (hWolfe : ConjugateGradientRun.StrongWolfePowell f method)
    (hNoZero : ∀ k : ℕ, method.g k ≠ 0)
    (k : ℕ) :
    ‖method.d (k + 1)‖ ^ (2 : ℕ) / ‖method.g (k + 1)‖ ^ (4 : ℕ) ≤
      ((1 + hWolfe.σ) / (1 - hWolfe.σ)) / ‖method.g (k + 1)‖ ^ (2 : ℕ) +
        ‖method.d k‖ ^ (2 : ℕ) / ‖method.g k‖ ^ (4 : ℕ) := by
  have hkNext : method.g (k + 1) ≠ 0 := hNoZero (k + 1)
  have hσLtOne : hWolfe.σ < 1 := by
    linarith [hWolfe.sigma_lt_half]
  have hOneSubPos : 0 < 1 - hWolfe.σ := by
    linarith
  have hNormNextNe : ‖method.g (k + 1)‖ ≠ 0 := norm_ne_zero_iff.mpr hkNext
  have hExpand :=
    fletcherReeves_directionNormSqDivGradientNormPowFour_expand hFletcherReeves hNoZero k
  have hCrossTermLe :=
    fletcherReeves_crossTermDivGradientNormSq_le_sigmaDivOneSubSigma
      hFletcherReeves hWolfe hNoZero k
  -- Route correction: keep the mixed term in one additive normal form, then replace only that
  -- summand before collapsing the scalar coefficient.
  calc
    ‖method.d (k + 1)‖ ^ (2 : ℕ) / ‖method.g (k + 1)‖ ^ (4 : ℕ) =
        1 / ‖method.g (k + 1)‖ ^ (2 : ℕ) +
          ((-(2 * (inner ℝ (method.g (k + 1)) (method.d k) / ‖method.g k‖ ^ (2 : ℕ)))) /
              ‖method.g (k + 1)‖ ^ (2 : ℕ) +
            ‖method.d k‖ ^ (2 : ℕ) / ‖method.g k‖ ^ (4 : ℕ)) := hExpand
    _ ≤
        1 / ‖method.g (k + 1)‖ ^ (2 : ℕ) +
          (2 * (hWolfe.σ / (1 - hWolfe.σ))) / ‖method.g (k + 1)‖ ^ (2 : ℕ) +
          ‖method.d k‖ ^ (2 : ℕ) / ‖method.g k‖ ^ (4 : ℕ) := by
      have hTail :
          (-(2 * (inner ℝ (method.g (k + 1)) (method.d k) / ‖method.g k‖ ^ (2 : ℕ)))) /
              ‖method.g (k + 1)‖ ^ (2 : ℕ) +
            ‖method.d k‖ ^ (2 : ℕ) / ‖method.g k‖ ^ (4 : ℕ) ≤
            (2 * (hWolfe.σ / (1 - hWolfe.σ))) / ‖method.g (k + 1)‖ ^ (2 : ℕ) +
              ‖method.d k‖ ^ (2 : ℕ) / ‖method.g k‖ ^ (4 : ℕ) :=
        by
          simpa [add_comm] using
            add_le_add_right hCrossTermLe
              (‖method.d k‖ ^ (2 : ℕ) / ‖method.g k‖ ^ (4 : ℕ))
      have hMain :
          1 / ‖method.g (k + 1)‖ ^ (2 : ℕ) +
              ((-(2 * (inner ℝ (method.g (k + 1)) (method.d k) / ‖method.g k‖ ^ (2 : ℕ)))) /
                  ‖method.g (k + 1)‖ ^ (2 : ℕ) +
                ‖method.d k‖ ^ (2 : ℕ) / ‖method.g k‖ ^ (4 : ℕ)) ≤
            1 / ‖method.g (k + 1)‖ ^ (2 : ℕ) +
              ((2 * (hWolfe.σ / (1 - hWolfe.σ))) / ‖method.g (k + 1)‖ ^ (2 : ℕ) +
                ‖method.d k‖ ^ (2 : ℕ) / ‖method.g k‖ ^ (4 : ℕ)) :=
        by
          simpa [add_assoc] using
            add_le_add_left hTail (1 / ‖method.g (k + 1)‖ ^ (2 : ℕ))
      simpa [add_assoc] using hMain
    _ =
        ((1 + hWolfe.σ) / (1 - hWolfe.σ)) / ‖method.g (k + 1)‖ ^ (2 : ℕ) +
          ‖method.d k‖ ^ (2 : ℕ) / ‖method.g k‖ ^ (4 : ℕ) := by
        field_simp [hOneSubPos.ne', hNormNextNe]
        ring

/-- Helper for Chapter04 Theorem 4.3.5: the ratio upper bound implies the textbook lower bound
for `-⟪g_k, d_k⟫`. -/
lemma fletcherReeves_negInner_ge_oneSubTwoSigma_div_oneSubSigma_mul_gradNormSq
    {f : Point → ℝ} {method : ConjugateGradientRun Point f}
    (hFletcherReeves : ConjugateGradientRun.FletcherReeves f method)
    (hWolfe : ConjugateGradientRun.StrongWolfePowell f method)
    (hNoZero : ∀ k : ℕ, method.g k ≠ 0)
    (k : ℕ) :
    ((1 - 2 * hWolfe.σ) / (1 - hWolfe.σ)) * ‖method.g k‖ ^ (2 : ℕ) ≤
      -inner ℝ (method.g k) (method.d k) := by
  have hσPos : 0 < hWolfe.σ := by
    exact lt_trans hWolfe.wolfeParameters.rho_pos hWolfe.wolfeParameters.rho_lt_sigma
  have hσNonneg : 0 ≤ hWolfe.σ := le_of_lt hσPos
  have hσLtOne : hWolfe.σ < 1 := by
    linarith [hWolfe.sigma_lt_half]
  have hOneSubPos : 0 < 1 - hWolfe.σ := by
    linarith [hWolfe.sigma_lt_half]
  have hUpper :=
    (fletcherReeves_directionRatio_bounds_of_noZero hFletcherReeves hWolfe hNoZero k).2
  have hGeomLe :
      Finset.sum (Finset.range (k + 1)) (fun j ↦ hWolfe.σ ^ j) ≤ 1 / (1 - hWolfe.σ) :=
    geometricPartialSum_le_inv_one_sub_of_nonneg_lt_one hσNonneg hσLtOne k
  have hRatioLe :
      method.directionRatio k ≤ -((1 - 2 * hWolfe.σ) / (1 - hWolfe.σ)) := by
    -- Substitute the infinite geometric-series bound into the stagewise ratio estimate.
    have hUpper' :
        method.directionRatio k ≤ -2 + 1 / (1 - hWolfe.σ) :=
      le_trans hUpper (by nlinarith [hGeomLe])
    have hRewrite :
        -2 + 1 / (1 - hWolfe.σ) = -((1 - 2 * hWolfe.σ) / (1 - hWolfe.σ)) := by
      field_simp [hOneSubPos.ne']
      ring
    calc
      method.directionRatio k ≤ -2 + 1 / (1 - hWolfe.σ) := hUpper'
      _ = -((1 - 2 * hWolfe.σ) / (1 - hWolfe.σ)) := hRewrite
  have hDenPos : 0 < ‖method.g k‖ ^ (2 : ℕ) := by
    exact pow_pos (norm_pos_iff.mpr (hNoZero k)) 2
  have hRatioLe' :
      inner ℝ (method.g k) (method.d k) / ‖method.g k‖ ^ (2 : ℕ) ≤
        -((1 - 2 * hWolfe.σ) / (1 - hWolfe.σ)) := by
    simpa [ConjugateGradientRun.directionRatio] using hRatioLe
  have hInnerLe :
      inner ℝ (method.g k) (method.d k) ≤
        -((1 - 2 * hWolfe.σ) / (1 - hWolfe.σ)) * ‖method.g k‖ ^ (2 : ℕ) :=
    (div_le_iff₀ hDenPos).1 hRatioLe'
  nlinarith

/-- Helper for Chapter04 Theorem 4.3.5: a positive affine denominator dominates the harmonic
denominator up to the factor `max A 1`. -/
lemma oneDivAffineNat_lowerBoundHarmonic
    {A : ℝ}
    (hA : 0 < A)
    (n : ℕ) :
    (1 / max A 1) * (1 / (n + 1 : ℝ)) ≤ 1 / (A + n) := by
  have hDenPos : 0 < A + n := by
    positivity
  have hDenLe : A + n ≤ max A 1 * (n + 1 : ℝ) := by
    by_cases hA1 : A ≤ 1
    · rw [max_eq_right hA1]
      have hn : (0 : ℝ) ≤ n := by
        exact_mod_cast Nat.zero_le n
      nlinarith
    · have hOneLeA : 1 ≤ A := le_of_not_ge hA1
      rw [max_eq_left hOneLeA]
      have hn : (0 : ℝ) ≤ n := by
        exact_mod_cast Nat.zero_le n
      nlinarith
  -- Reverse the denominator comparison through reciprocals on positive reals.
  have hInv := one_div_le_one_div_of_le hDenPos hDenLe
  simpa [one_div, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hInv

/-- Helper for Chapter04 Theorem 4.3.5: the normalized Fletcher-Reeves direction norm is bounded
by the accumulated inverse gradient squares. -/
lemma fletcherReeves_directionNormSqDivGradientNormPowFour_le_invGradSqSum
    {f : Point → ℝ} {method : ConjugateGradientRun Point f}
    (hFletcherReeves : ConjugateGradientRun.FletcherReeves f method)
    (hWolfe : ConjugateGradientRun.StrongWolfePowell f method)
    (hNoZero : ∀ k : ℕ, method.g k ≠ 0)
    (k : ℕ) :
    ‖method.d k‖ ^ (2 : ℕ) / ‖method.g k‖ ^ (4 : ℕ) ≤
      ((1 + hWolfe.σ) / (1 - hWolfe.σ)) *
        (Finset.sum (Finset.range (k + 1)) fun j ↦ (1 / ‖method.g j‖ ^ (2 : ℕ))) := by
  let C : ℝ := (1 + hWolfe.σ) / (1 - hWolfe.σ)
  have hσPos : 0 < hWolfe.σ := by
    exact lt_trans hWolfe.wolfeParameters.rho_pos hWolfe.wolfeParameters.rho_lt_sigma
  have hOneSubPos : 0 < 1 - hWolfe.σ := by
    linarith [hWolfe.sigma_lt_half]
  have hCGeOne : 1 ≤ C := by
    dsimp [C]
    field_simp [hOneSubPos.ne']
    nlinarith [hσPos.le]
  have hCNonneg : 0 ≤ C := le_trans zero_le_one hCGeOne
  induction k with
  | zero =>
      have hNorm0Ne : ‖method.g 0‖ ≠ 0 := norm_ne_zero_iff.mpr (hNoZero 0)
      have hBase :
          ‖method.d 0‖ ^ (2 : ℕ) / ‖method.g 0‖ ^ (4 : ℕ) =
            1 / ‖method.g 0‖ ^ (2 : ℕ) := by
        -- At the initial stage the Fletcher-Reeves direction is exactly `-g₀`.
        rw [hFletcherReeves.direction_zero, norm_neg]
        field_simp [hNorm0Ne]
      calc
        ‖method.d 0‖ ^ (2 : ℕ) / ‖method.g 0‖ ^ (4 : ℕ) = 1 / ‖method.g 0‖ ^ (2 : ℕ) := hBase
        _ ≤ C * (1 / ‖method.g 0‖ ^ (2 : ℕ)) := by
          have hInvNonneg : 0 ≤ 1 / ‖method.g 0‖ ^ (2 : ℕ) := by
            positivity
          nlinarith
        _ = C * Finset.sum (Finset.range (0 + 1)) (fun j ↦ 1 / ‖method.g j‖ ^ (2 : ℕ)) := by
          simp
  | succ k ih =>
      have hStep :=
        fletcherReeves_directionNormSqDivGradientNormPowFour_step_le
          hFletcherReeves hWolfe hNoZero k
      -- Sum the one-step recurrence to recover the textbook prefix bound.
      calc
        ‖method.d (k + 1)‖ ^ (2 : ℕ) / ‖method.g (k + 1)‖ ^ (4 : ℕ) ≤
            C / ‖method.g (k + 1)‖ ^ (2 : ℕ) +
              ‖method.d k‖ ^ (2 : ℕ) / ‖method.g k‖ ^ (4 : ℕ) := by
          simpa [C] using hStep
        _ ≤ C / ‖method.g (k + 1)‖ ^ (2 : ℕ) +
              C * Finset.sum (Finset.range (k + 1)) (fun j ↦ 1 / ‖method.g j‖ ^ (2 : ℕ)) := by
          nlinarith [ih]
        _ = C * Finset.sum (Finset.range (k + 2)) (fun j ↦ 1 / ‖method.g j‖ ^ (2 : ℕ)) := by
          rw [div_eq_mul_inv]
          simp [Finset.sum_range_succ, add_left_comm, add_comm, mul_add]

/-- Helper for Chapter04 Theorem 4.3.5: one strong-Wolfe Fletcher-Reeves step yields a lower
bound on the objective drop in terms of the normalized directional derivative. -/
lemma objectiveDrop_lowerBound_normalizedInnerSq
    {f : Point → ℝ} {method : ConjugateGradientRun Point f}
    (hFletcherReeves : ConjugateGradientRun.FletcherReeves f method)
    (hWolfe : ConjugateGradientRun.StrongWolfePowell f method)
    (hNoZero : ∀ k : ℕ, method.g k ≠ 0)
    {R M : ℝ}
    (hMPos : 0 < M)
    (hLevelSubsetBall :
      lowerLevelSetOn Set.univ f method.x0 ⊆ Metric.closedBall (0 : Point) R)
    (hGradLipschitz :
      LipschitzOnWith ⟨M, le_of_lt hMPos⟩ (gradient f) (Metric.closedBall (0 : Point) R))
    (k : ℕ) :
    ((hWolfe.ρ * (1 - hWolfe.σ)) / M) *
        (((-inner ℝ (method.g k) (method.d k)) ^ (2 : ℕ)) / ‖method.d k‖ ^ (2 : ℕ)) ≤
      f (method.x k) - f (method.x (k + 1)) := by
  have hxkLevel :
      method.x k ∈ lowerLevelSetOn Set.univ f method.x0 :=
    fletcherReeves_x_mem_lowerLevelSetOn_univ hFletcherReeves hWolfe k
  have hxkBall : method.x k ∈ Metric.closedBall (0 : Point) R :=
    hLevelSubsetBall hxkLevel
  have hxkNextLevel :
      method.x (k + 1) ∈ lowerLevelSetOn Set.univ f method.x0 :=
    fletcherReeves_x_mem_lowerLevelSetOn_univ hFletcherReeves hWolfe (k + 1)
  have hxkNextBall : method.x (k + 1) ∈ Metric.closedBall (0 : Point) R :=
    hLevelSubsetBall hxkNextLevel
  have hInnerNeg :
      inner ℝ (method.g k) (method.d k) < 0 :=
    fletcherReeves_descentDirection_inner_neg_of_noZero hFletcherReeves hWolfe hNoZero k
  have hdNe : method.d k ≠ 0 :=
    fletcherReeves_direction_ne_of_noZero hFletcherReeves hWolfe hNoZero
  have hAlphaLower :
      ((1 - hWolfe.σ) / M) *
          (-(inner ℝ (gradient f (method.x k)) (method.d k)) / ‖method.d k‖ ^ (2 : ℕ)) ≤
        method.α k := by
    -- Reproduce the Chapter 2 Wolfe step lower bound directly on the chosen ambient ball.
    have hxStepBall :
        method.x k + method.α k • method.d k ∈ Metric.closedBall (0 : Point) R := by
      simpa [hWolfe.update k (hNoZero k)] using hxkNextBall
    have hDescent :
        inner ℝ (gradient f (method.x k)) (method.d k) < 0 := by
      simpa [method.gradient_eq k] using hInnerNeg
    have hCurvature :
        hWolfe.σ * inner ℝ (gradient f (method.x k)) (method.d k) ≤
          inner ℝ (gradient f (method.x (k + 1))) (method.d k) := by
      have hStrong := hWolfe.strongCurvature k (hNoZero k)
      have hLower :
          -(-hWolfe.σ * inner ℝ (method.g k) (method.d k)) ≤
            inner ℝ (method.g (k + 1)) (method.d k) :=
        (abs_le.mp hStrong).1
      rw [method.gradient_eq k, method.gradient_eq (k + 1)]
      nlinarith
    have hGradientChange :
        inner ℝ (gradient f (method.x (k + 1)) - gradient f (method.x k)) (method.d k) ≤
          M * method.α k * ‖method.d k‖ ^ (2 : ℕ) :=
      by
        simpa [hWolfe.update k (hNoZero k)] using
          directionalGradientChange_le_stepNormSq
            (Metric.closedBall (0 : Point) R) f (method.x k) (method.d k) (method.α k) M
            hxkBall hxStepBall hMPos hGradLipschitz (hWolfe.alpha_pos k (hNoZero k))
    have hMain :
        (1 - hWolfe.σ) * (-(inner ℝ (gradient f (method.x k)) (method.d k))) ≤
          M * method.α k * ‖method.d k‖ ^ (2 : ℕ) := by
      have hCurvDiff :
          (1 - hWolfe.σ) * (-(inner ℝ (gradient f (method.x k)) (method.d k))) ≤
            inner ℝ (gradient f (method.x (k + 1)) - gradient f (method.x k)) (method.d k) := by
        calc
          (1 - hWolfe.σ) * (-(inner ℝ (gradient f (method.x k)) (method.d k))) =
              (hWolfe.σ - 1) * inner ℝ (gradient f (method.x k)) (method.d k) := by
                ring
          _ ≤
              inner ℝ (gradient f (method.x (k + 1))) (method.d k) -
                inner ℝ (gradient f (method.x k)) (method.d k) := by
                  nlinarith
          _ =
              inner ℝ (gradient f (method.x (k + 1)) - gradient f (method.x k)) (method.d k) := by
                rw [inner_sub_left]
      exact le_trans hCurvDiff hGradientChange
    have hNormSqPos : 0 < ‖method.d k‖ ^ (2 : ℕ) := by
      positivity
    have hMNormSqPos : 0 < M * ‖method.d k‖ ^ (2 : ℕ) := by
      positivity
    have hDiv :
        ((1 - hWolfe.σ) * (-(inner ℝ (gradient f (method.x k)) (method.d k)))) /
            (M * ‖method.d k‖ ^ (2 : ℕ)) ≤
          method.α k := by
      exact (div_le_iff₀ hMNormSqPos).2 <| by
        nlinarith [hMain]
    calc
      ((1 - hWolfe.σ) / M) *
          (-(inner ℝ (gradient f (method.x k)) (method.d k)) / ‖method.d k‖ ^ (2 : ℕ)) =
        ((1 - hWolfe.σ) * (-(inner ℝ (gradient f (method.x k)) (method.d k)))) /
          (M * ‖method.d k‖ ^ (2 : ℕ)) := by
            field_simp [hMPos.ne', ne_of_gt hNormSqPos]
      _ ≤ method.α k := hDiv
  have hScaleNonneg :
      0 ≤ hWolfe.ρ * (-(inner ℝ (method.g k) (method.d k))) := by
    have hNegInnerPos : 0 < -(inner ℝ (method.g k) (method.d k)) := by
      linarith
    exact mul_nonneg hWolfe.wolfeParameters.rho_pos.le hNegInnerPos.le
  have hScaled :
      (((1 - hWolfe.σ) / M) *
          (-(inner ℝ (gradient f (method.x k)) (method.d k)) / ‖method.d k‖ ^ (2 : ℕ))) *
        (hWolfe.ρ * (-(inner ℝ (method.g k) (method.d k)))) ≤
      method.α k * (hWolfe.ρ * (-(inner ℝ (method.g k) (method.d k)))) := by
    -- Multiply the step-length lower bound by the positive directional factor.
    exact mul_le_mul_of_nonneg_right hAlphaLower hScaleNonneg
  have hArmijoGap :
      hWolfe.ρ * method.α k * (-(inner ℝ (method.g k) (method.d k))) ≤
        f (method.x k) - f (method.x (k + 1)) := by
    have hArmijo :
        f (method.x (k + 1)) ≤
          f (method.x k) + hWolfe.ρ * method.α k *
            inner ℝ (method.g k) (method.d k) := by
      simpa [hWolfe.update k (hNoZero k)] using hWolfe.armijo k (hNoZero k)
    linarith
  have hNormalized :
      (hWolfe.ρ * (1 - hWolfe.σ) / M) *
          ((-inner ℝ (method.g k) (method.d k)) ^ (2 : ℕ) / ‖method.d k‖ ^ (2 : ℕ)) ≤
        hWolfe.ρ * method.α k * (-(inner ℝ (method.g k) (method.d k))) := by
    calc
      (hWolfe.ρ * (1 - hWolfe.σ) / M) *
          ((-inner ℝ (method.g k) (method.d k)) ^ (2 : ℕ) / ‖method.d k‖ ^ (2 : ℕ)) =
          (((1 - hWolfe.σ) / M) *
              (-(inner ℝ (gradient f (method.x k)) (method.d k)) / ‖method.d k‖ ^ (2 : ℕ))) *
            (hWolfe.ρ * (-(inner ℝ (method.g k) (method.d k)))) := by
        rw [method.gradient_eq k]
        field_simp [pow_ne_zero 2 (norm_ne_zero_iff.mpr hdNe), hMPos.ne']
      _ ≤ method.α k * (hWolfe.ρ * (-(inner ℝ (method.g k) (method.d k)))) := hScaled
      _ = hWolfe.ρ * method.α k * (-(inner ℝ (method.g k) (method.d k))) := by
        ring
  exact le_trans hNormalized hArmijoGap

/-- Helper for Chapter04 Theorem 4.3.5: the run-level Fletcher-Reeves contradiction argument
rules out any positive eventual lower bound on `‖gradient f (x_k)‖`. -/
lemma noPositiveEventualLowerBound_gradientNorm
    {f : Point → ℝ} {method : ConjugateGradientRun Point f}
    (hFletcherReeves : ConjugateGradientRun.FletcherReeves f method)
    (hWolfe : ConjugateGradientRun.StrongWolfePowell f method)
    (hC2 : ContDiff ℝ 2 f)
    (hLevelSetBounded : Bornology.IsBounded (lowerLevelSetOn Set.univ f method.x0))
    (hNoZero : ∀ k : ℕ, method.g k ≠ 0) :
    ¬ ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ k : ℕ in atTop, ε ≤ ‖gradient f (method.x k)‖ := by
  rintro ⟨δ, hδ, hEventually⟩
  obtain ⟨R, M, hMPos, hLevelSubsetBall, hGradLipschitz⟩ :=
    existsClosedBallGradientLipschitzContainingLevelSet hC2 method.x0 hLevelSetBounded
  rcases Filter.eventually_atTop.1 hEventually with ⟨N, hN⟩
  rcases objective_bddBelow_image_lowerLevelSet f hC2 method.x0 hLevelSetBounded with ⟨b, hb⟩
  let C : ℝ := (1 + hWolfe.σ) / (1 - hWolfe.σ)
  let cσ : ℝ := (1 - 2 * hWolfe.σ) / (1 - hWolfe.σ)
  let cDrop : ℝ := (hWolfe.ρ * (1 - hWolfe.σ)) / M
  let prefixSum : ℝ :=
    Finset.sum (Finset.range N) (fun j ↦ 1 / ‖method.g j‖ ^ (2 : ℕ))
  let A : ℝ := δ ^ (2 : ℕ) * prefixSum + 1
  let cBase : ℝ := cDrop * cσ ^ (2 : ℕ) * (δ ^ (2 : ℕ) / C)
  let cTail : ℝ := cBase / max A 1
  have hσPos : 0 < hWolfe.σ := by
    exact lt_trans hWolfe.wolfeParameters.rho_pos hWolfe.wolfeParameters.rho_lt_sigma
  have hOneSubPos : 0 < 1 - hWolfe.σ := by
    linarith [hWolfe.sigma_lt_half]
  have hOneSubTwoSigmaPos : 0 < 1 - 2 * hWolfe.σ := by
    linarith [hWolfe.sigma_lt_half]
  have hCPos : 0 < C := by
    dsimp [C]
    positivity
  have hcσPos : 0 < cσ := by
    dsimp [cσ]
    positivity
  have hcDropPos : 0 < cDrop := by
    dsimp [cDrop]
    exact div_pos
      (mul_pos hWolfe.wolfeParameters.rho_pos hOneSubPos)
      hMPos
  have hδSqPos : 0 < δ ^ (2 : ℕ) := by
    positivity
  have hδSqNe : δ ^ (2 : ℕ) ≠ 0 := ne_of_gt hδSqPos
  have hPrefixNonneg : 0 ≤ prefixSum := by
    dsimp [prefixSum]
    exact Finset.sum_nonneg fun _ _ ↦ by positivity
  have hAPos : 0 < A := by
    dsimp [A]
    positivity
  have hCTailPos : 0 < cTail := by
    dsimp [cTail, cBase]
    exact div_pos
      (mul_pos (mul_pos hcDropPos (pow_pos hcσPos 2))
        (div_pos hδSqPos hCPos))
      (lt_of_lt_of_le zero_lt_one (le_max_right A 1))
  have hTail : ∀ n : ℕ, δ ≤ ‖method.g (N + n)‖ := by
    intro n
    -- Move the eventual lower bound from the canonical gradient to the recorded gradient field.
    simpa [method.gradient_eq (N + n)] using hN (N + n) (Nat.le_add_right N n)
  have hSumBound :
      ∀ n : ℕ,
        Finset.sum (Finset.range (N + n + 1)) (fun j ↦ 1 / ‖method.g j‖ ^ (2 : ℕ)) ≤
          prefixSum + (n + 1) / δ ^ (2 : ℕ) := by
    intro n
    have hSplit :
        Finset.sum (Finset.range (N + (n + 1))) (fun j ↦ 1 / ‖method.g j‖ ^ (2 : ℕ)) =
          prefixSum +
            Finset.sum (Finset.range (n + 1))
              (fun i ↦ 1 / ‖method.g (N + i)‖ ^ (2 : ℕ)) := by
      simpa [prefixSum, Nat.add_assoc, add_comm, add_left_comm] using
        (Finset.sum_range_add (fun j ↦ 1 / ‖method.g j‖ ^ (2 : ℕ)) N (n + 1))
    have hTailSumLe :
        Finset.sum (Finset.range (n + 1))
            (fun i ↦ 1 / ‖method.g (N + i)‖ ^ (2 : ℕ)) ≤
          Finset.sum (Finset.range (n + 1)) (fun _ ↦ 1 / δ ^ (2 : ℕ)) := by
      refine Finset.sum_le_sum ?_
      intro i hi
      have hNormLe : δ ≤ ‖method.g (N + i)‖ := hTail i
      have hSqLe : δ ^ (2 : ℕ) ≤ ‖method.g (N + i)‖ ^ (2 : ℕ) := by
        nlinarith [norm_nonneg (method.g (N + i)), hNormLe]
      simpa using one_div_le_one_div_of_le hδSqPos hSqLe
    calc
      Finset.sum (Finset.range (N + n + 1)) (fun j ↦ 1 / ‖method.g j‖ ^ (2 : ℕ)) =
          prefixSum +
            Finset.sum (Finset.range (n + 1))
              (fun i ↦ 1 / ‖method.g (N + i)‖ ^ (2 : ℕ)) := by
        simpa [Nat.add_assoc] using hSplit
      _ ≤ prefixSum + Finset.sum (Finset.range (n + 1)) (fun _ ↦ 1 / δ ^ (2 : ℕ)) := by
        simpa [add_comm] using add_le_add_left hTailSumLe prefixSum
      _ = prefixSum + (n + 1) / δ ^ (2 : ℕ) := by
        simp [div_eq_mul_inv]
  have hGapLower :
      ∀ n : ℕ,
        cTail * (1 / (n + 1 : ℝ)) ≤
          f (method.x (N + n)) - f (method.x (N + n + 1)) := by
    intro n
    have hk : method.g (N + n) ≠ 0 := hNoZero (N + n)
    have hdNe : method.d (N + n) ≠ 0 :=
      fletcherReeves_direction_ne_of_noZero hFletcherReeves hWolfe hNoZero
    have hObjectiveDrop :=
      objectiveDrop_lowerBound_normalizedInnerSq
        hFletcherReeves hWolfe hNoZero hMPos hLevelSubsetBall hGradLipschitz (N + n)
    have hPairLower :
        cσ * ‖method.g (N + n)‖ ^ (2 : ℕ) ≤
          -inner ℝ (method.g (N + n)) (method.d (N + n)) :=
      fletcherReeves_negInner_ge_oneSubTwoSigma_div_oneSubSigma_mul_gradNormSq
        hFletcherReeves hWolfe hNoZero (N + n)
    have hPairSq :
        cσ ^ (2 : ℕ) * ‖method.g (N + n)‖ ^ (4 : ℕ) ≤
          (-inner ℝ (method.g (N + n)) (method.d (N + n))) ^ (2 : ℕ) := by
      have hPairNonneg : 0 ≤ -inner ℝ (method.g (N + n)) (method.d (N + n)) :=
        le_trans (by positivity) hPairLower
      have hScaled :=
        mul_le_mul hPairLower hPairLower
          (by positivity : 0 ≤ cσ * ‖method.g (N + n)‖ ^ (2 : ℕ))
          hPairNonneg
      calc
        cσ ^ (2 : ℕ) * ‖method.g (N + n)‖ ^ (4 : ℕ) =
            (cσ * ‖method.g (N + n)‖ ^ (2 : ℕ)) *
              (cσ * ‖method.g (N + n)‖ ^ (2 : ℕ)) := by
          ring
        _ ≤
            (-inner ℝ (method.g (N + n)) (method.d (N + n))) *
              (-inner ℝ (method.g (N + n)) (method.d (N + n))) := hScaled
        _ = (-inner ℝ (method.g (N + n)) (method.d (N + n))) ^ (2 : ℕ) := by
          ring
    have hQBound :
        ‖method.d (N + n)‖ ^ (2 : ℕ) / ‖method.g (N + n)‖ ^ (4 : ℕ) ≤
          C * (prefixSum + (n + 1) / δ ^ (2 : ℕ)) := by
      have hBase :=
        fletcherReeves_directionNormSqDivGradientNormPowFour_le_invGradSqSum
          hFletcherReeves hWolfe hNoZero (N + n)
      have hScaled :
          C *
              Finset.sum (Finset.range (N + n + 1))
                (fun j ↦ 1 / ‖method.g j‖ ^ (2 : ℕ)) ≤
            C * (prefixSum + (n + 1) / δ ^ (2 : ℕ)) := by
        exact mul_le_mul_of_nonneg_left (hSumBound n) hCPos.le
      exact le_trans hBase hScaled
    have hQPos :
        0 <
          ‖method.d (N + n)‖ ^ (2 : ℕ) / ‖method.g (N + n)‖ ^ (4 : ℕ) := by
      exact div_pos
        (pow_pos (norm_pos_iff.mpr hdNe) 2)
        (pow_pos (norm_pos_iff.mpr hk) 4)
    have hReciprocal :
        1 /
            (‖method.d (N + n)‖ ^ (2 : ℕ) / ‖method.g (N + n)‖ ^ (4 : ℕ)) =
          ‖method.g (N + n)‖ ^ (4 : ℕ) / ‖method.d (N + n)‖ ^ (2 : ℕ) := by
      have hNormDNe : ‖method.d (N + n)‖ ≠ 0 := norm_ne_zero_iff.mpr hdNe
      have hNormGNe : ‖method.g (N + n)‖ ≠ 0 := norm_ne_zero_iff.mpr hk
      field_simp [hNormDNe, hNormGNe]
    have hInvQ :
        1 / (C * (prefixSum + (n + 1) / δ ^ (2 : ℕ))) ≤
          ‖method.g (N + n)‖ ^ (4 : ℕ) / ‖method.d (N + n)‖ ^ (2 : ℕ) := by
      have hInv :
          1 / (C * (prefixSum + (n + 1) / δ ^ (2 : ℕ))) ≤
            1 /
              (‖method.d (N + n)‖ ^ (2 : ℕ) / ‖method.g (N + n)‖ ^ (4 : ℕ)) :=
        one_div_le_one_div_of_le hQPos hQBound
      simpa [hReciprocal] using hInv
    have hAffineRewrite :
        1 / (C * (prefixSum + (n + 1) / δ ^ (2 : ℕ))) =
          (δ ^ (2 : ℕ) / C) / (A + n) := by
      dsimp [A]
      field_simp [hδSqNe, hCPos.ne']
      ring
    have hAffineHarmonic :
        cTail * (1 / (n + 1 : ℝ)) ≤ cBase * (1 / (A + n)) := by
      have hCompare := oneDivAffineNat_lowerBoundHarmonic hAPos n
      have hScaled :=
        mul_le_mul_of_nonneg_left hCompare
          (show 0 ≤ cBase by
            dsimp [cBase]
            positivity)
      dsimp [cTail]
      simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hScaled
    have hDropFromQ :
        cBase * (1 / (A + n)) ≤
          cDrop * cσ ^ (2 : ℕ) *
            (‖method.g (N + n)‖ ^ (4 : ℕ) / ‖method.d (N + n)‖ ^ (2 : ℕ)) := by
      calc
        cBase * (1 / (A + n)) =
            cDrop * cσ ^ (2 : ℕ) *
              (1 / (C * (prefixSum + (n + 1) / δ ^ (2 : ℕ)))) := by
          rw [hAffineRewrite]
          dsimp [cBase]
          ring
        _ ≤
            cDrop * cσ ^ (2 : ℕ) *
              (‖method.g (N + n)‖ ^ (4 : ℕ) / ‖method.d (N + n)‖ ^ (2 : ℕ)) := by
          exact mul_le_mul_of_nonneg_left hInvQ (show 0 ≤ cDrop * cσ ^ (2 : ℕ) by positivity)
    have hDropFromPair :
        cDrop * cσ ^ (2 : ℕ) *
            (‖method.g (N + n)‖ ^ (4 : ℕ) / ‖method.d (N + n)‖ ^ (2 : ℕ)) ≤
          cDrop *
            (((-inner ℝ (method.g (N + n)) (method.d (N + n))) ^ (2 : ℕ)) /
              ‖method.d (N + n)‖ ^ (2 : ℕ)) := by
      have hScaleNonneg : 0 ≤ cDrop / ‖method.d (N + n)‖ ^ (2 : ℕ) := by
        positivity
      have hScaled := mul_le_mul_of_nonneg_left hPairSq hScaleNonneg
      simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hScaled
    -- Combine the harmonic comparison, the normalized `Q` bound, and the one-step drop estimate.
    calc
      cTail * (1 / (n + 1 : ℝ)) ≤ cBase * (1 / (A + n)) := hAffineHarmonic
      _ ≤
          cDrop * cσ ^ (2 : ℕ) *
            (‖method.g (N + n)‖ ^ (4 : ℕ) / ‖method.d (N + n)‖ ^ (2 : ℕ)) := hDropFromQ
      _ ≤
          cDrop *
            (((-inner ℝ (method.g (N + n)) (method.d (N + n))) ^ (2 : ℕ)) /
              ‖method.d (N + n)‖ ^ (2 : ℕ)) := hDropFromPair
      _ ≤ f (method.x (N + n)) - f (method.x (N + n + 1)) := by
        simpa [cDrop, mul_assoc, mul_left_comm, mul_comm] using hObjectiveDrop
  let harm : ℕ → ℝ := fun m ↦
    Finset.sum (Finset.range m) (fun i ↦ (1 / (i + 1 : ℝ)))
  have hScaledHarmAtTop :
      Tendsto (fun m : ℕ ↦ cTail * harm m) atTop atTop := by
    have hHarmAtTop : Tendsto harm atTop atTop := by
      simpa [harm] using Real.tendsto_sum_range_one_div_nat_succ_atTop
    simpa [mul_comm] using Filter.Tendsto.atTop_mul_const hCTailPos hHarmAtTop
  have hScaledHarmBound :
      ∀ m : ℕ, cTail * harm m ≤ f (method.x N) - b := by
    intro m
    have hSumLower :
        cTail * harm m ≤
          Finset.sum (Finset.range m)
            (fun i ↦ f (method.x (N + i)) - f (method.x (N + i + 1))) := by
      calc
        cTail * harm m =
            Finset.sum (Finset.range m) (fun i ↦ cTail * (1 / (i + 1 : ℝ))) := by
          simp [harm, Finset.mul_sum]
        _ ≤ Finset.sum (Finset.range m)
              (fun i ↦ f (method.x (N + i)) - f (method.x (N + i + 1))) := by
          refine Finset.sum_le_sum ?_
          intro i hi
          exact hGapLower i
    have hTelescoped :
        Finset.sum (Finset.range m)
            (fun i ↦ f (method.x (N + i)) - f (method.x (N + i + 1))) =
          f (method.x N) - f (method.x (N + m)) := by
      simpa [Nat.add_assoc] using
        (sumRangeAdjacentSub (fun i : ℕ ↦ f (method.x (N + i))) m)
    have hLowerAtTail :
        b ≤ f (method.x (N + m)) := by
      exact
        hb ⟨method.x (N + m),
          fletcherReeves_x_mem_lowerLevelSetOn_univ hFletcherReeves hWolfe (N + m), rfl⟩
    calc
      cTail * harm m ≤
          Finset.sum (Finset.range m)
            (fun i ↦ f (method.x (N + i)) - f (method.x (N + i + 1))) := hSumLower
      _ = f (method.x N) - f (method.x (N + m)) := hTelescoped
      _ ≤ f (method.x N) - b := by
        linarith
  have hEventuallyLarge :
      ∀ᶠ m : ℕ in atTop, f (method.x N) - b + 1 ≤ cTail * harm m :=
    (tendsto_atTop.1 hScaledHarmAtTop) (f (method.x N) - b + 1)
  have hEventuallySmall :
      ∀ᶠ m : ℕ in atTop, cTail * harm m < f (method.x N) - b + 1 := by
    refine Filter.Eventually.of_forall ?_
    intro m
    linarith [hScaledHarmBound m]
  have hEventuallyFalse : ∀ᶠ m : ℕ in atTop, False := by
    filter_upwards [hEventuallyLarge, hEventuallySmall] with m hLarge hSmall
    linarith
  rcases Filter.eventually_atTop.1 hEventuallyFalse with ⟨M, hM⟩
  exact hM M le_rfl

end ConjugateGradientRun

/-- Chapter04 Theorem 4.3.5: let
`f : ℝ^n → ℝ` be twice continuously
differentiable, assume the initial lower level set
`lowerLevelSetOn Set.univ f method.x0` is bounded, and assume `method` is a
conjugate-gradient run whose line search satisfies the strong Wolfe-Powell rule
`0 < ρ < σ < 1 / 2` and whose search directions satisfy the Fletcher-Reeves
recurrence with stationary continuation after a zero-gradient step, allowing
finite termination at a stationary point. Then the method is globally
convergent in the source sense:
`liminf ‖gradient f (x_k)‖ = 0`. -/
theorem fletcherReevesConjugateGradient_liminf_gradientNorm_eq_zero
    (f : Point → ℝ) (hC2 : ContDiff ℝ 2 f)
    (method : ConjugateGradientRun Point f)
    (hFletcherReeves : ConjugateGradientRun.FletcherReeves f method)
    (hWolfe : ConjugateGradientRun.StrongWolfePowell f method)
    (hLevelSetBounded : Bornology.IsBounded (lowerLevelSetOn Set.univ f method.x0)) :
    liminf (fun k : ℕ ↦ ‖gradient f (method.x k)‖) atTop = 0 := by
  by_cases hZero : ∃ k : ℕ, method.g k = 0
  · rcases hZero with ⟨k, hk⟩
    have hEventuallyZero :
        (fun t : ℕ ↦ ‖gradient f (method.x t)‖) =ᶠ[atTop] fun _ : ℕ ↦ 0 := by
      refine Filter.eventually_atTop.2 ⟨k, ?_⟩
      intro t ht
      -- Once a recorded gradient vanishes, stationary continuation keeps every later gradient at
      -- zero.
      have hgt : method.g t = 0 :=
        method.g_eq_zero_of_gradient_eq_zero hFletcherReeves.stationaryContinuation hk ht
      simp [method.gradient_eq t, hgt]
    -- Replace the tail by the constant-zero sequence and read off its `liminf`.
    rw [liminf_congr hEventuallyZero]
    simp
  · have hNoZero : ∀ k : ℕ, method.g k ≠ 0 := by
      intro k hk
      exact hZero ⟨k, hk⟩
    have hNoLower :
        ¬ ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ k : ℕ in atTop, ε ≤ ‖gradient f (method.x k)‖ := by
      -- Route correction: the run-level proof packages the FR recurrence into the normalized
      -- quantity `‖d_k‖² / ‖g_k‖⁴` and combines it with the one-step objective-drop bound.
      exact
        ConjugateGradientRun.noPositiveEventualLowerBound_gradientNorm
          hFletcherReeves hWolfe hC2 hLevelSetBounded hNoZero
    -- Reduce the theorem to the generic nonnegative-sequence `liminf = 0` criterion.
    exact
      ConjugateGradientRun.liminf_eq_zero_of_noPositiveEventualLowerBound
        (fun k : ℕ ↦ ‖gradient f (method.x k)‖)
        (fun _ ↦ norm_nonneg _)
        hNoLower

end
