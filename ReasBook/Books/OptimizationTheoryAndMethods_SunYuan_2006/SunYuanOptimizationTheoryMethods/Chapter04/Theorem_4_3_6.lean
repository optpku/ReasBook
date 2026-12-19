/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.PSeries
import Mathlib.Order.Filter.ENNReal
import Mathlib.Order.Filter.Extr
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Topology.MetricSpace.Lipschitz

import SunYuanOptimizationTheoryMethods.Chapter01.Theorem_1_3_19
import SunYuanOptimizationTheoryMethods.Chapter02.Lemma_2_5_6
import SunYuanOptimizationTheoryMethods.Chapter04.Algorithm_4_2_extra_1
import SunYuanOptimizationTheoryMethods.Chapter04.Theorem_4_3_4

noncomputable section

open Filter

section DaiYuanCoefficient

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The Dai-Yuan coefficient
`β_k = ‖g_(k + 1)‖² / ⟪d_k, g_(k + 1) - g_k⟫_ℝ`. -/
def daiYuanBeta (gPrev gNext dPrev : E) : ℝ :=
  ‖gNext‖ ^ (2 : ℕ) / inner ℝ dPrev (gNext - gPrev)

end DaiYuanCoefficient

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {f : E → ℝ}

-- Domain sampling pass:
-- * primary domain: nonlinear conjugate-gradient runs on a real complete inner-product space
--   with Wolfe-Powell inexact line
--   search and Dai-Yuan direction updates
-- * inspected owner declarations in this domain:
--   - `ConjugateGradientRun E` from `Algorithm_4_2_extra_1` for the primitive nonlinear
--     conjugate-gradient run data and the `HasGradientAt`-backed gradient interface
--   - `ConjugateGradientRun.gradient_eq` from `Algorithm_4_2_extra_1` for the canonical bridge
--     from recorded gradients `method.g k` to the owner `gradient f (method.x k)`
--   - `ConjugateGradientRun.HasStationaryContinuation` from `Algorithm_4_2_extra_1` for the
--     canonical post-termination stationarity bridge on the infinite-sequence run owner
--   - `ConjugateGradientRun.WolfePowell` and `ConjugateGradientRun.StrongWolfePowell` from
--     `Theorem_4_3_4` as the run-level Wolfe bridges layered on the existing run owner
--   - `IsDescentDirectionAt` from `Chapter01.Definition_1_4_3` as the canonical owner of the
--     descent-direction notion used by the first theorem
--   - `WolfePowellParameters` from Chapter 2 as the canonical owner of the admissible
--     Wolfe-Powell parameter inequalities
-- * best owner abstraction here: the chapter owner `ConjugateGradientRun`, with a Dai-Yuan
--   bridge carrying only the Wolfe-Powell and Dai-Yuan-specific step laws
-- * layer targeted by the rewrite: `source-facing` theorem surfaces over the `bridge/view`
--   owner `ConjugateGradientRun.DaiYuan`
-- Primitive data vs derived API:
-- * primitive data: the initial point, iterate sequence, explicit gradient sequence, search
--   directions, step sizes, and `HasGradientAt` witnesses already owned by
--   `ConjugateGradientRun`
-- * derived API here: the canonical weak-Wolfe acceptance predicate on the accepted line-search
--   profile together with the canonical post-termination stationarity bridge, the nonvanishing
--   Dai-Yuan denominator, and the Dai-Yuan direction update

namespace ConjugateGradientRun

/-- A nonlinear conjugate-gradient run is a Dai-Yuan run with Wolfe-Powell line search when it
starts in the steepest-descent direction, each nonstationary step satisfies the reusable
run-level Wolfe-Powell bridge from `Theorem_4_3_4`, the Dai-Yuan denominator is nonzero whenever
the current and next gradients are nonzero, and the next direction is given by the Dai-Yuan
update formula. This is a `bridge/view` on the chapter owner `ConjugateGradientRun`, not a
second run owner. -/
structure DaiYuan (f : E → ℝ) (method : ConjugateGradientRun E f)
    extends WolfePowell f method where
  direction_zero : method.d 0 = -method.g 0
  betaDenominatorNonzero (k : ℕ) (hk : method.g k ≠ 0) (hkNext : method.g (k + 1) ≠ 0) :
      inner ℝ (method.d k) (method.g (k + 1) - method.g k) ≠ 0
  direction_update (k : ℕ) (hk : method.g k ≠ 0) (hkNext : method.g (k + 1) ≠ 0) :
      method.d (k + 1) =
        -method.g (k + 1) + daiYuanBeta (method.g k) (method.g (k + 1)) (method.d k) • method.d k

end ConjugateGradientRun

namespace ConjugateGradientRun.DaiYuan

variable {method : ConjugateGradientRun E f}

local notation "LevelSet" => lowerLevelSetOn Set.univ f method.x0

/-- Helper for sun_yuan_otm_ch04_theorem_4_3_6_0212: once the previous Dai-Yuan search direction
has negative gradient pairing, the Wolfe curvature bound forces the Dai-Yuan denominator
`⟪d_k, g_(k + 1) - g_k⟫_ℝ` to be strictly positive. -/
lemma betaDenominator_pos_of_inner_neg
    (hDaiYuan : DaiYuan f method)
    {k : ℕ}
    (hk : method.g k ≠ 0)
    (hInnerNeg : inner ℝ (method.g k) (method.d k) < 0) :
    0 < inner ℝ (method.d k) (method.g (k + 1) - method.g k) := by
  have hCurvature :
      hDaiYuan.σ * inner ℝ (method.g k) (method.d k) ≤
        inner ℝ (method.g (k + 1)) (method.d k) :=
    hDaiYuan.curvature k hk
  have hLower :
      (hDaiYuan.σ - 1) * inner ℝ (method.g k) (method.d k) ≤
        inner ℝ (method.d k) (method.g (k + 1) - method.g k) := by
    calc
      (hDaiYuan.σ - 1) * inner ℝ (method.g k) (method.d k) =
          hDaiYuan.σ * inner ℝ (method.g k) (method.d k) -
            inner ℝ (method.g k) (method.d k) := by
        ring
      _ ≤ inner ℝ (method.g (k + 1)) (method.d k) -
            inner ℝ (method.g k) (method.d k) := by
        exact sub_le_sub_right hCurvature _
      _ = inner ℝ (method.d k) (method.g (k + 1) - method.g k) := by
        rw [inner_sub_right, real_inner_comm (method.d k) (method.g (k + 1)),
          real_inner_comm (method.d k) (method.g k)]
  have hPos :
      0 < (hDaiYuan.σ - 1) * inner ℝ (method.g k) (method.d k) := by
    have hSigmaMinusOneNeg : hDaiYuan.σ - 1 < 0 := by
      linarith [hDaiYuan.wolfeParameters.sigma_lt_one]
    exact mul_pos_of_neg_of_neg hSigmaMinusOneNeg hInnerNeg
  exact lt_of_lt_of_le hPos hLower

/-- Helper for sun_yuan_otm_ch04_theorem_4_3_6_0212: every nonstationary Dai-Yuan step has
strictly negative gradient-direction pairing. -/
lemma innerGradient_direction_neg
    (hDaiYuan : DaiYuan f method)
    (hStationary : method.HasStationaryContinuation) :
    ∀ k : ℕ, method.g k ≠ 0 → inner ℝ (method.g k) (method.d k) < 0 := by
  intro k
  induction k with
  | zero =>
      intro hk
      -- The initial Dai-Yuan direction is the steepest-descent direction `-g₀`.
      rw [hDaiYuan.direction_zero]
      have hNormSqPos : 0 < ‖method.g 0‖ ^ (2 : ℕ) := by
        exact pow_pos (norm_pos_iff.mpr hk) 2
      have hNeg :
          -(‖method.g 0‖ ^ (2 : ℕ)) < 0 := by
        linarith
      simpa [inner_neg_right] using hNeg
  | succ k ih =>
      intro hkNext
      have hk : method.g k ≠ 0 := by
        intro hkZero
        have hkNextZero :
            method.g (k + 1) = 0 :=
          method.g_eq_zero_of_gradient_eq_zero hStationary hkZero (Nat.le_succ k)
        exact hkNext hkNextZero
      have hInnerPrev :
          inner ℝ (method.g k) (method.d k) < 0 :=
        ih hk
      have hDenPos :
          0 < inner ℝ (method.d k) (method.g (k + 1) - method.g k) :=
        betaDenominator_pos_of_inner_neg hDaiYuan hk hInnerPrev
      have hDenNe :
          inner ℝ (method.d k) (method.g (k + 1) - method.g k) ≠ 0 :=
        ne_of_gt hDenPos
      have hDenEq :
          inner ℝ (method.d k) (method.g (k + 1) - method.g k) =
            inner ℝ (method.g (k + 1)) (method.d k) -
              inner ℝ (method.g k) (method.d k) := by
        rw [inner_sub_right, real_inner_comm (method.d k) (method.g (k + 1)),
          real_inner_comm (method.d k) (method.g k)]
      have hInnerEq :
          inner ℝ (method.g (k + 1)) (method.d (k + 1)) =
            (‖method.g (k + 1)‖ ^ (2 : ℕ) * inner ℝ (method.g k) (method.d k)) /
              inner ℝ (method.d k) (method.g (k + 1) - method.g k) := by
        -- Expand the Dai-Yuan update and isolate the previous gradient-direction pairing.
        rw [hDaiYuan.direction_update k hk hkNext, daiYuanBeta]
        have hScalar :
            -1 +
                inner ℝ (method.g (k + 1)) (method.d k) *
                  (inner ℝ (method.g (k + 1)) (method.d k) -
                    inner ℝ (method.g k) (method.d k))⁻¹ =
              inner ℝ (method.g k) (method.d k) *
                (inner ℝ (method.g (k + 1)) (method.d k) -
                  inner ℝ (method.g k) (method.d k))⁻¹ := by
          have hDenNe' :
              inner ℝ (method.g (k + 1)) (method.d k) -
                  inner ℝ (method.g k) (method.d k) ≠ 0 := by
            simpa [hDenEq] using hDenNe
          calc
            -1 +
                inner ℝ (method.g (k + 1)) (method.d k) *
                  (inner ℝ (method.g (k + 1)) (method.d k) -
                    inner ℝ (method.g k) (method.d k))⁻¹ =
                -((inner ℝ (method.g (k + 1)) (method.d k) -
                    inner ℝ (method.g k) (method.d k)) *
                    (inner ℝ (method.g (k + 1)) (method.d k) -
                      inner ℝ (method.g k) (method.d k))⁻¹) +
                  inner ℝ (method.g (k + 1)) (method.d k) *
                    (inner ℝ (method.g (k + 1)) (method.d k) -
                      inner ℝ (method.g k) (method.d k))⁻¹ := by
              rw [mul_inv_cancel₀ hDenNe']
            _ =
                (-(inner ℝ (method.g (k + 1)) (method.d k) -
                    inner ℝ (method.g k) (method.d k)) +
                  inner ℝ (method.g (k + 1)) (method.d k)) *
                  (inner ℝ (method.g (k + 1)) (method.d k) -
                    inner ℝ (method.g k) (method.d k))⁻¹ := by
              ring
            _ =
                inner ℝ (method.g k) (method.d k) *
                  (inner ℝ (method.g (k + 1)) (method.d k) -
                    inner ℝ (method.g k) (method.d k))⁻¹ := by
              ring
        have hAlg :
            -‖method.g (k + 1)‖ ^ (2 : ℕ) +
                ‖method.g (k + 1)‖ ^ (2 : ℕ) *
                  (inner ℝ (method.g (k + 1)) (method.d k) *
                    (inner ℝ (method.g (k + 1)) (method.d k) -
                      inner ℝ (method.g k) (method.d k))⁻¹) =
              ‖method.g (k + 1)‖ ^ (2 : ℕ) *
                (inner ℝ (method.g k) (method.d k) *
                  (inner ℝ (method.g (k + 1)) (method.d k) -
                    inner ℝ (method.g k) (method.d k))⁻¹) := by
          nlinarith [hScalar]
        simpa [div_eq_mul_inv, inner_add_right, inner_neg_right, inner_smul_right,
          mul_assoc, mul_left_comm, mul_comm, hDenEq] using hAlg
      have hNumNeg :
          ‖method.g (k + 1)‖ ^ (2 : ℕ) * inner ℝ (method.g k) (method.d k) < 0 := by
        have hNormSqPos : 0 < ‖method.g (k + 1)‖ ^ (2 : ℕ) := by
          exact pow_pos (norm_pos_iff.mpr hkNext) 2
        exact mul_neg_of_pos_of_neg hNormSqPos hInnerPrev
      have hDivNeg :
          (‖method.g (k + 1)‖ ^ (2 : ℕ) * inner ℝ (method.g k) (method.d k)) /
              inner ℝ (method.d k) (method.g (k + 1) - method.g k) < 0 :=
        div_neg_of_neg_of_pos hNumNeg hDenPos
      simpa [hInnerEq] using hDivNeg

/-- sun_yuan_otm_ch04_theorem_4_3_6_0212: Chapter04 Theorem 4.3.6 (1): in a Dai-Yuan
conjugate-gradient run with Wolfe-Powell steps and the standard post-termination
stationary-continuation bridge on the infinite run encoding, every nonstationary search
direction is a descent direction at the current iterate, expressed through the canonical owner
`IsDescentDirectionAt f (method.x k) (method.d k)`. -/
theorem descentDirection
    (hDaiYuan : DaiYuan f method)
    (hStationary : method.HasStationaryContinuation)
    (k : ℕ) (hk : method.g k ≠ 0) :
    IsDescentDirectionAt f (method.x k) (method.d k) := by
  -- Convert the Dai-Yuan pairing invariant into the Chapter 1 descent-direction predicate.
  have hInnerNeg :
      inner ℝ (method.g k) (method.d k) < 0 :=
    innerGradient_direction_neg hDaiYuan hStationary k hk
  simpa [IsDescentDirectionAt, method.gradient_eq k] using hInnerNeg

/-- Helper for sun_yuan_otm_ch04_theorem_4_3_6_0212: a nonstationary Dai-Yuan search direction
cannot vanish, because its gradient pairing is strictly negative. -/
lemma direction_ne_of_gradient_ne
    (hDaiYuan : DaiYuan f method)
    (hStationary : method.HasStationaryContinuation)
    {k : ℕ}
    (hk : method.g k ≠ 0) :
    method.d k ≠ 0 := by
  -- The descent pairing from part (1) rules out the zero direction.
  intro hdZero
  have hInnerNeg :
      inner ℝ (method.g k) (method.d k) < 0 :=
    innerGradient_direction_neg hDaiYuan hStationary k hk
  simpa [hdZero] using hInnerNeg

/-- Helper for sun_yuan_otm_ch04_theorem_4_3_6_0212: every Dai-Yuan iterate stays in the
anchored lower level set `LevelSet`. -/
lemma iterates_memLevelSet
    (hDaiYuan : DaiYuan f method)
    (hStationary : method.HasStationaryContinuation) :
    ∀ k : ℕ, method.x k ∈ LevelSet := by
  intro k
  induction k with
  | zero =>
      -- The run starts at the base point of the lower level set.
      simpa [lowerLevelSetOn, method.x_zero]
  | succ k ih =>
      by_cases hkZero : method.g k = 0
      · -- Stationary continuation keeps the iterate fixed after a zero gradient.
        have hEq : method.x (k + 1) = method.x k :=
          hStationary k hkZero
        simpa [hEq] using ih
      · have hPrevLevel :
            f (method.x k) ≤ f method.x0 :=
          ((mem_lowerLevelSetOn Set.univ f method.x0 (method.x k)).1 ih).2
        have hInnerNeg :
            inner ℝ (method.g k) (method.d k) < 0 :=
          innerGradient_direction_neg hDaiYuan hStationary k hkZero
        have hArmijo :
            f (method.x (k + 1)) ≤
              f (method.x k) + hDaiYuan.ρ * method.α k *
                inner ℝ (method.g k) (method.d k) := by
          simpa [hDaiYuan.update k hkZero] using hDaiYuan.armijo k hkZero
        have hRhoAlphaPos : 0 < hDaiYuan.ρ * method.α k := by
          exact mul_pos hDaiYuan.wolfeParameters.rho_pos (hDaiYuan.alpha_pos k hkZero)
        have hProdNeg :
            hDaiYuan.ρ * method.α k * inner ℝ (method.g k) (method.d k) < 0 :=
          mul_neg_of_pos_of_neg hRhoAlphaPos hInnerNeg
        have hStepMonotone : f (method.x (k + 1)) ≤ f (method.x k) := by
          linarith
        exact (mem_lowerLevelSetOn Set.univ f method.x0 (method.x (k + 1))).2
          ⟨by simp, le_trans hStepMonotone hPrevLevel⟩

/-- Helper for sun_yuan_otm_ch04_theorem_4_3_6_0212: finite sums of consecutive objective
drops telescope to the endpoint objective gap. -/
lemma sumRangeAdjacentSub (a : ℕ → ℝ) (N : ℕ) :
    Finset.sum (Finset.range N) (fun i ↦ a i - a (i + 1)) = a 0 - a N := by
  induction N with
  | zero =>
      simp
  | succ N ih =>
      -- Peel off the last summand and close the remaining prefix by induction.
      rw [Finset.sum_range_succ, ih]
      ring

/-- Helper for sun_yuan_otm_ch04_theorem_4_3_6_0212: a nonnegative real sequence with no
positive eventual lower bound has `liminf = 0`. -/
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

/-- Helper for sun_yuan_otm_ch04_theorem_4_3_6_0212: the Wolfe curvature inequality and the
level-set Lipschitz bound force a quantitative one-step objective decrease proportional to the
squared normalized directional derivative. -/
lemma objectiveDrop_lowerBound
    (hDaiYuan : DaiYuan f method)
    (hStationary : method.HasStationaryContinuation)
    {L : NNReal}
    (hLip : LipschitzOnWith L (gradient f) LevelSet)
    (k : ℕ)
    (hk : method.g k ≠ 0) :
    (hDaiYuan.ρ * (1 - hDaiYuan.σ) / ((L : ℝ) + 1)) *
        ((-inner ℝ (method.g k) (method.d k)) ^ (2 : ℕ) / ‖method.d k‖ ^ (2 : ℕ)) ≤
      f (method.x k) - f (method.x (k + 1)) := by
  have hInnerNeg :
      inner ℝ (method.g k) (method.d k) < 0 :=
    innerGradient_direction_neg hDaiYuan hStationary k hk
  have hDirectionNe : method.d k ≠ 0 :=
    direction_ne_of_gradient_ne hDaiYuan hStationary hk
  have hDenNe : ‖method.d k‖ ^ (2 : ℕ) ≠ 0 := by
    exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hDirectionNe)
  have hLPos : 0 < (L : ℝ) + 1 := by
    positivity
  have hLevel_k : method.x k ∈ LevelSet :=
    iterates_memLevelSet hDaiYuan hStationary k
  have hLevel_succ :
      method.x (k + 1) ∈ LevelSet :=
    iterates_memLevelSet hDaiYuan hStationary (k + 1)
  have hLevel_step :
      method.x k + method.α k • method.d k ∈ LevelSet := by
    simpa [hDaiYuan.update k hk] using hLevel_succ
  have hAlphaPos : 0 < method.α k :=
    hDaiYuan.alpha_pos k hk
  have hGradNext :
      gradient f (method.x k + method.α k • method.d k) = method.g (k + 1) := by
    simpa [hDaiYuan.update k hk] using method.gradient_eq (k + 1)
  have hGradientNorm :
      ‖method.g (k + 1) - method.g k‖ ≤
        ((L : ℝ) + 1) * (method.α k * ‖method.d k‖) := by
    have hBase :
        dist (gradient f (method.x (k + 1))) (gradient f (method.x k)) ≤
          (L : ℝ) * dist (method.x (k + 1)) (method.x k) :=
      hLip.dist_le_mul (method.x (k + 1)) hLevel_succ (method.x k) hLevel_k
    have hStepDist :
        dist (method.x (k + 1)) (method.x k) = method.α k * ‖method.d k‖ := by
      simpa [hDaiYuan.update k hk, dist_eq_norm, sub_eq_add_neg, add_assoc, add_left_comm,
        add_comm, norm_smul, Real.norm_eq_abs, abs_of_pos hAlphaPos]
    calc
      ‖method.g (k + 1) - method.g k‖ =
          dist (gradient f (method.x (k + 1))) (gradient f (method.x k)) := by
        rw [dist_eq_norm, method.gradient_eq (k + 1), method.gradient_eq k]
      _ ≤ (L : ℝ) * dist (method.x (k + 1)) (method.x k) := hBase
      _ = (L : ℝ) * (method.α k * ‖method.d k‖) := by rw [hStepDist]
      _ ≤ ((L : ℝ) + 1) * (method.α k * ‖method.d k‖) := by
        nlinarith [hAlphaPos.le, norm_nonneg (method.d k)]
  have hGradientChange :
      inner ℝ (method.g (k + 1) - method.g k) (method.d k) ≤
        ((L : ℝ) + 1) * method.α k * ‖method.d k‖ ^ (2 : ℕ) := by
    -- Pair the gradient-difference norm bound with the direction using Cauchy-Schwarz.
    have hInner :
        inner ℝ (method.g (k + 1) - method.g k) (method.d k) ≤
          ‖method.g (k + 1) - method.g k‖ * ‖method.d k‖ :=
      real_inner_le_norm _ _
    nlinarith [hInner, hGradientNorm, norm_nonneg (method.d k)]
  have hCurvatureDiff :
      (1 - hDaiYuan.σ) * (-(inner ℝ (method.g k) (method.d k))) ≤
        inner ℝ (method.g (k + 1) - method.g k) (method.d k) := by
    have hCurv :
        hDaiYuan.σ * inner ℝ (method.g k) (method.d k) ≤
          inner ℝ (method.g (k + 1)) (method.d k) :=
      hDaiYuan.curvature k hk
    calc
      (1 - hDaiYuan.σ) * (-(inner ℝ (method.g k) (method.d k))) =
          (hDaiYuan.σ - 1) * inner ℝ (method.g k) (method.d k) := by
        ring
      _ ≤ inner ℝ (method.g (k + 1)) (method.d k) -
            inner ℝ (method.g k) (method.d k) := by
        linarith
      _ = inner ℝ (method.g (k + 1) - method.g k) (method.d k) := by
        rw [inner_sub_left]
  have hAlphaLower :
      ((1 - hDaiYuan.σ) / ((L : ℝ) + 1)) *
          (-(inner ℝ (gradient f (method.x k)) (method.d k)) / ‖method.d k‖ ^ (2 : ℕ)) ≤
        method.α k := by
    have hNormSqPos : 0 < ‖method.d k‖ ^ (2 : ℕ) := by
      exact pow_pos (norm_pos_iff.mpr hDirectionNe) 2
    have hMain :
        (1 - hDaiYuan.σ) * (-(inner ℝ (method.g k) (method.d k))) ≤
          ((L : ℝ) + 1) * method.α k * ‖method.d k‖ ^ (2 : ℕ) := by
      exact le_trans hCurvatureDiff hGradientChange
    have hDiv :
        ((1 - hDaiYuan.σ) * (-(inner ℝ (method.g k) (method.d k)))) /
            (((L : ℝ) + 1) * ‖method.d k‖ ^ (2 : ℕ)) ≤
          method.α k := by
      refine (div_le_iff₀ (mul_pos hLPos hNormSqPos)).2 ?_
      nlinarith [hMain]
    -- Rewrite the scalar quotient into the factorized step-length lower-bound form.
    rw [method.gradient_eq k]
    calc
      ((1 - hDaiYuan.σ) / ((L : ℝ) + 1)) *
          (-(inner ℝ (method.g k) (method.d k)) / ‖method.d k‖ ^ (2 : ℕ)) =
        ((1 - hDaiYuan.σ) * (-(inner ℝ (method.g k) (method.d k)))) /
          (((L : ℝ) + 1) * ‖method.d k‖ ^ (2 : ℕ)) := by
        field_simp [hDenNe, hLPos.ne']
      _ ≤ method.α k := hDiv
  have hScaleNonneg :
      0 ≤ hDaiYuan.ρ * (-(inner ℝ (method.g k) (method.d k))) := by
    have hNegInnerPos : 0 < -(inner ℝ (method.g k) (method.d k)) := by
      linarith
    exact mul_nonneg hDaiYuan.wolfeParameters.rho_pos.le hNegInnerPos.le
  have hScaled :
      (((1 - hDaiYuan.σ) / ((L : ℝ) + 1)) *
          (-(inner ℝ (gradient f (method.x k)) (method.d k)) / ‖method.d k‖ ^ (2 : ℕ))) *
        (hDaiYuan.ρ * (-(inner ℝ (method.g k) (method.d k)))) ≤
      method.α k * (hDaiYuan.ρ * (-(inner ℝ (method.g k) (method.d k)))) := by
    -- Multiply the step-length lower bound by the positive directional factor.
    exact mul_le_mul_of_nonneg_right hAlphaLower hScaleNonneg
  have hArmijoGap :
      hDaiYuan.ρ * method.α k * (-(inner ℝ (method.g k) (method.d k))) ≤
        f (method.x k) - f (method.x (k + 1)) := by
    have hArmijo :
        f (method.x (k + 1)) ≤
          f (method.x k) + hDaiYuan.ρ * method.α k *
            inner ℝ (method.g k) (method.d k) := by
      simpa [hDaiYuan.update k hk] using hDaiYuan.armijo k hk
    linarith
  have hNormalized :
      (hDaiYuan.ρ * (1 - hDaiYuan.σ) / ((L : ℝ) + 1)) *
          ((-inner ℝ (method.g k) (method.d k)) ^ (2 : ℕ) / ‖method.d k‖ ^ (2 : ℕ)) ≤
        hDaiYuan.ρ * method.α k * (-(inner ℝ (method.g k) (method.d k))) := by
    calc
      (hDaiYuan.ρ * (1 - hDaiYuan.σ) / ((L : ℝ) + 1)) *
          ((-inner ℝ (method.g k) (method.d k)) ^ (2 : ℕ) / ‖method.d k‖ ^ (2 : ℕ)) =
          (((1 - hDaiYuan.σ) / ((L : ℝ) + 1)) *
              (-(inner ℝ (gradient f (method.x k)) (method.d k)) / ‖method.d k‖ ^ (2 : ℕ))) *
            (hDaiYuan.ρ * (-(inner ℝ (method.g k) (method.d k)))) := by
        rw [method.gradient_eq k]
        field_simp [hDenNe, hLPos.ne']
      _ ≤ method.α k * (hDaiYuan.ρ * (-(inner ℝ (method.g k) (method.d k)))) := hScaled
      _ = hDaiYuan.ρ * method.α k * (-(inner ℝ (method.g k) (method.d k))) := by
        ring
  exact le_trans hNormalized hArmijoGap

/-- Helper for sun_yuan_otm_ch04_theorem_4_3_6_0212: the next negative gradient-direction pairing
is exactly the Dai-Yuan coefficient times the previous pairing. -/
lemma negInner_nextDirection_eq_beta_mul_negInner
    (hDaiYuan : DaiYuan f method)
    (k : ℕ)
    (hk : method.g k ≠ 0)
    (hkNext : method.g (k + 1) ≠ 0) :
    -inner ℝ (method.g (k + 1)) (method.d (k + 1)) =
      daiYuanBeta (method.g k) (method.g (k + 1)) (method.d k) *
        (-inner ℝ (method.g k) (method.d k)) := by
  have hDenNe :
      inner ℝ (method.d k) (method.g (k + 1) - method.g k) ≠ 0 :=
    hDaiYuan.betaDenominatorNonzero k hk hkNext
  have hDenEq :
      inner ℝ (method.d k) (method.g (k + 1) - method.g k) =
        inner ℝ (method.g (k + 1)) (method.d k) -
          inner ℝ (method.g k) (method.d k) := by
    rw [inner_sub_right, real_inner_comm (method.d k) (method.g (k + 1)),
      real_inner_comm (method.d k) (method.g k)]
  have hInnerEq :
      inner ℝ (method.g (k + 1)) (method.d (k + 1)) =
        (‖method.g (k + 1)‖ ^ (2 : ℕ) * inner ℝ (method.g k) (method.d k)) /
          inner ℝ (method.d k) (method.g (k + 1) - method.g k) := by
    -- Expand the Dai-Yuan update once and isolate the previous gradient-direction pairing.
    rw [hDaiYuan.direction_update k hk hkNext, daiYuanBeta]
    have hScalar :
        -1 +
            inner ℝ (method.g (k + 1)) (method.d k) *
              (inner ℝ (method.g (k + 1)) (method.d k) -
                inner ℝ (method.g k) (method.d k))⁻¹ =
          inner ℝ (method.g k) (method.d k) *
            (inner ℝ (method.g (k + 1)) (method.d k) -
              inner ℝ (method.g k) (method.d k))⁻¹ := by
      have hDenNe' :
          inner ℝ (method.g (k + 1)) (method.d k) -
              inner ℝ (method.g k) (method.d k) ≠ 0 := by
        simpa [hDenEq] using hDenNe
      calc
        -1 +
            inner ℝ (method.g (k + 1)) (method.d k) *
              (inner ℝ (method.g (k + 1)) (method.d k) -
                inner ℝ (method.g k) (method.d k))⁻¹ =
            -((inner ℝ (method.g (k + 1)) (method.d k) -
                inner ℝ (method.g k) (method.d k)) *
                (inner ℝ (method.g (k + 1)) (method.d k) -
                  inner ℝ (method.g k) (method.d k))⁻¹) +
              inner ℝ (method.g (k + 1)) (method.d k) *
                (inner ℝ (method.g (k + 1)) (method.d k) -
                  inner ℝ (method.g k) (method.d k))⁻¹ := by
          rw [mul_inv_cancel₀ hDenNe']
        _ =
            (-(inner ℝ (method.g (k + 1)) (method.d k) -
                inner ℝ (method.g k) (method.d k)) +
              inner ℝ (method.g (k + 1)) (method.d k)) *
              (inner ℝ (method.g (k + 1)) (method.d k) -
                inner ℝ (method.g k) (method.d k))⁻¹ := by
          ring
        _ =
            inner ℝ (method.g k) (method.d k) *
              (inner ℝ (method.g (k + 1)) (method.d k) -
                inner ℝ (method.g k) (method.d k))⁻¹ := by
          ring
    have hAlg :
        -‖method.g (k + 1)‖ ^ (2 : ℕ) +
            ‖method.g (k + 1)‖ ^ (2 : ℕ) *
              (inner ℝ (method.g (k + 1)) (method.d k) *
                (inner ℝ (method.g (k + 1)) (method.d k) -
                  inner ℝ (method.g k) (method.d k))⁻¹) =
          ‖method.g (k + 1)‖ ^ (2 : ℕ) *
            (inner ℝ (method.g k) (method.d k) *
              (inner ℝ (method.g (k + 1)) (method.d k) -
                inner ℝ (method.g k) (method.d k))⁻¹) := by
      nlinarith [hScalar]
    simpa [div_eq_mul_inv, inner_add_right, inner_neg_right, inner_smul_right,
      mul_assoc, mul_left_comm, mul_comm, hDenEq] using hAlg
  -- Rewrite the closed form of the next pairing into the source-friendly multiplicative identity.
  calc
    -inner ℝ (method.g (k + 1)) (method.d (k + 1)) =
        -((‖method.g (k + 1)‖ ^ (2 : ℕ) * inner ℝ (method.g k) (method.d k)) /
            inner ℝ (method.d k) (method.g (k + 1) - method.g k)) := by
      rw [hInnerEq]
    _ = (‖method.g (k + 1)‖ ^ (2 : ℕ) /
            inner ℝ (method.d k) (method.g (k + 1) - method.g k)) *
          (-inner ℝ (method.g k) (method.d k)) := by
      field_simp [hDenNe]
    _ = daiYuanBeta (method.g k) (method.g (k + 1)) (method.d k) *
          (-inner ℝ (method.g k) (method.d k)) := by
      rw [daiYuanBeta]

/-- Helper for sun_yuan_otm_ch04_theorem_4_3_6_0212: scaling the Dai-Yuan direction update by
the previous pairing removes the explicit coefficient denominator. -/
lemma pairingScaledDirection_update
    (hDaiYuan : DaiYuan f method)
    (k : ℕ)
    (hk : method.g k ≠ 0)
    (hkNext : method.g (k + 1) ≠ 0) :
    (-inner ℝ (method.g k) (method.d k)) • method.d (k + 1) =
      (-inner ℝ (method.g (k + 1)) (method.d (k + 1))) • method.d k -
        (-inner ℝ (method.g k) (method.d k)) • method.g (k + 1) := by
  -- Route correction: normalize the update in multiplication form first, then substitute the
  -- exact pairing identity instead of dividing by the previous pairing immediately.
  calc
    (-inner ℝ (method.g k) (method.d k)) • method.d (k + 1) =
        (-inner ℝ (method.g k) (method.d k)) •
          (-method.g (k + 1) +
            daiYuanBeta (method.g k) (method.g (k + 1)) (method.d k) • method.d k) := by
      rw [hDaiYuan.direction_update k hk hkNext]
    _ =
        (daiYuanBeta (method.g k) (method.g (k + 1)) (method.d k) *
            (-inner ℝ (method.g k) (method.d k))) • method.d k -
          (-inner ℝ (method.g k) (method.d k)) • method.g (k + 1) := by
      simp [sub_eq_add_neg, smul_add, smul_neg, smul_smul, mul_comm, add_comm]
    _ =
        (-inner ℝ (method.g (k + 1)) (method.d (k + 1))) • method.d k -
          (-inner ℝ (method.g k) (method.d k)) • method.g (k + 1) := by
      rw [negInner_nextDirection_eq_beta_mul_negInner hDaiYuan k hk hkNext]

/-- Helper for sun_yuan_otm_ch04_theorem_4_3_6_0212: the mixed term in the scaled norm expansion
rewrites to the scalar correction controlled by the next pairing. -/
lemma mixedInner_mul_nextPairing_eq_prevPairing_correction
    (hDaiYuan : DaiYuan f method)
    (k : ℕ)
    (hk : method.g k ≠ 0)
    (hkNext : method.g (k + 1) ≠ 0) :
    (-inner ℝ (method.g (k + 1)) (method.d (k + 1))) *
        inner ℝ (method.d k) (method.g (k + 1)) =
      (-inner ℝ (method.g k) (method.d k)) *
        (‖method.g (k + 1)‖ ^ (2 : ℕ) -
          (-inner ℝ (method.g (k + 1)) (method.d (k + 1)))) := by
  let a : ℕ → ℝ := fun j => -inner ℝ (method.g j) (method.d j)
  have hDenNe :
      inner ℝ (method.d k) (method.g (k + 1) - method.g k) ≠ 0 :=
    hDaiYuan.betaDenominatorNonzero k hk hkNext
  have hDenEq :
      inner ℝ (method.d k) (method.g (k + 1) - method.g k) =
        inner ℝ (method.d k) (method.g (k + 1)) + a k := by
    dsimp [a]
    rw [inner_sub_right, real_inner_comm (method.d k) (method.g k)]
    ring
  have hPair :
      a (k + 1) = daiYuanBeta (method.g k) (method.g (k + 1)) (method.d k) * a k := by
    simpa [a] using negInner_nextDirection_eq_beta_mul_negInner hDaiYuan k hk hkNext
  rw [daiYuanBeta, hDenEq] at hPair
  have hDenNe' :
      inner ℝ (method.d k) (method.g (k + 1)) + a k ≠ 0 := by
    simpa [hDenEq] using hDenNe
  -- Clear the denominator once and isolate the mixed inner product.
  field_simp [hDenNe'] at hPair
  dsimp [a] at hPair ⊢
  nlinarith

/-- Helper for sun_yuan_otm_ch04_theorem_4_3_6_0212: the last scalar correction in the Dai-Yuan
inverse-quadratic recurrence is `1 / q` minus an explicit square term. -/
lemma scalarCorrection_eq_invNormSq_sub_square
    {aPrev aNext q b : ℝ}
    (haPrev : 0 < aPrev)
    (haNext : 0 < aNext)
    (hq : 0 < q)
    (hrel : aNext * b = aPrev * (q - aNext)) :
    q / aNext ^ (2 : ℕ) - 2 * b / (aPrev * aNext) =
      1 / q - (aNext - q) ^ (2 : ℕ) / (q * aNext ^ (2 : ℕ)) := by
  have haPrevNe : aPrev ≠ 0 := ne_of_gt haPrev
  have haNextNe : aNext ≠ 0 := ne_of_gt haNext
  have hqNe : q ≠ 0 := ne_of_gt hq
  -- Clear all denominators once so the correction reduces to a pure polynomial identity.
  field_simp [haPrevNe, haNextNe, hqNe] at hrel ⊢
  nlinarith

/-- Helper for sun_yuan_otm_ch04_theorem_4_3_6_0212: the Dai-Yuan update yields the standard
inverse-quadratic recurrence for the normalized direction ratio. -/
lemma daiYuanInverseQuadraticRecurrence
    (hDaiYuan : DaiYuan f method)
    (hStationary : method.HasStationaryContinuation)
    (k : ℕ)
    (hk : method.g k ≠ 0)
    (hkNext : method.g (k + 1) ≠ 0) :
    ‖method.d (k + 1)‖ ^ (2 : ℕ) /
        (-inner ℝ (method.g (k + 1)) (method.d (k + 1))) ^ (2 : ℕ) ≤
      1 / ‖method.g (k + 1)‖ ^ (2 : ℕ) +
        ‖method.d k‖ ^ (2 : ℕ) /
          (-inner ℝ (method.g k) (method.d k)) ^ (2 : ℕ) := by
  let a : ℕ → ℝ := fun j ↦ -inner ℝ (method.g j) (method.d j)
  let q : ℝ := ‖method.g (k + 1)‖ ^ (2 : ℕ)
  have haPrev : 0 < a k := by
    -- The proved descent pairing makes the previous normalized denominator positive.
    dsimp [a]
    linarith [innerGradient_direction_neg hDaiYuan hStationary k hk]
  have haNext : 0 < a (k + 1) := by
    -- The same descent pairing at the next step gives the new denominator positivity.
    dsimp [a]
    linarith [innerGradient_direction_neg hDaiYuan hStationary (k + 1) hkNext]
  have hq : 0 < q := by
    dsimp [q]
    exact pow_pos (norm_pos_iff.mpr hkNext) 2
  have hScaledNorm :
      (a k) ^ (2 : ℕ) * ‖method.d (k + 1)‖ ^ (2 : ℕ) =
        (a (k + 1)) ^ (2 : ℕ) * ‖method.d k‖ ^ (2 : ℕ) -
          2 * ((a (k + 1)) * (a k) * inner ℝ (method.d k) (method.g (k + 1))) +
          (a k) ^ (2 : ℕ) * q := by
    have hSq :=
      congrArg (fun v : E ↦ ‖v‖ ^ (2 : ℕ))
        (pairingScaledDirection_update hDaiYuan k hk hkNext)
    have hAbsPrev : ‖-inner ℝ (method.g k) (method.d k)‖ = a k := by
      dsimp [a]
      exact Real.norm_of_nonneg haPrev.le
    have hAbsNext : ‖-inner ℝ (method.g (k + 1)) (method.d (k + 1))‖ = a (k + 1) := by
      dsimp [a]
      exact Real.norm_of_nonneg haNext.le
    -- Expand the scaled vector identity into the norm-square recurrence.
    rw [norm_sub_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right,
      norm_smul, hAbsPrev, hAbsNext] at hSq
    rw [show -inner ℝ (method.g k) (method.d k) = a k by rfl,
      show -inner ℝ (method.g (k + 1)) (method.d (k + 1)) = a (k + 1) by rfl] at hSq
    have hqDef : q = ‖method.g (k + 1)‖ ^ (2 : ℕ) := by
      rfl
    nlinarith [hSq, hqDef]
  have hMixed :
      a (k + 1) * inner ℝ (method.d k) (method.g (k + 1)) =
        a k * (q - a (k + 1)) := by
    -- Repackage the mixed inner product into the same scalar spelling used in the recurrence.
    simpa [a, q, mul_assoc, mul_left_comm, mul_comm] using
      mixedInner_mul_nextPairing_eq_prevPairing_correction hDaiYuan k hk hkNext
  have hRatioEq :
      ‖method.d (k + 1)‖ ^ (2 : ℕ) / (a (k + 1)) ^ (2 : ℕ) =
        ‖method.d k‖ ^ (2 : ℕ) / (a k) ^ (2 : ℕ) +
          q / (a (k + 1)) ^ (2 : ℕ) -
            2 * inner ℝ (method.d k) (method.g (k + 1)) / (a k * a (k + 1)) := by
    have haPrevSqNe : (a k) ^ (2 : ℕ) ≠ 0 := pow_ne_zero 2 (ne_of_gt haPrev)
    have haNextSqNe : (a (k + 1)) ^ (2 : ℕ) ≠ 0 := pow_ne_zero 2 (ne_of_gt haNext)
    -- Divide the scaled norm identity by the positive product `a_k² * a_(k+1)²`.
    field_simp [haPrevSqNe, haNextSqNe] at hScaledNorm ⊢
    nlinarith
  have hCorrectionLe :
      q / (a (k + 1)) ^ (2 : ℕ) -
        2 * inner ℝ (method.d k) (method.g (k + 1)) / (a k * a (k + 1)) ≤
      1 / q := by
    -- The scalar correction is bounded by `1 / q` because the residual square is nonnegative.
    rw [scalarCorrection_eq_invNormSq_sub_square haPrev haNext hq hMixed]
    have hSquareNonneg :
        0 ≤ (a (k + 1) - q) ^ (2 : ℕ) / (q * (a (k + 1)) ^ (2 : ℕ)) := by
      positivity
    linarith
  have hFinal :
      ‖method.d (k + 1)‖ ^ (2 : ℕ) / (a (k + 1)) ^ (2 : ℕ) ≤
        1 / q + ‖method.d k‖ ^ (2 : ℕ) / (a k) ^ (2 : ℕ) := by
    nlinarith [hRatioEq, hCorrectionLe]
  simpa [a, q, add_comm, add_left_comm, add_assoc] using hFinal

/-- Helper for sun_yuan_otm_ch04_theorem_4_3_6_0212: on a tail where the recorded gradient norm
stays above `δ`, the inverse-quadratic ratio grows at most affinely. -/
lemma tailInverseQuadraticBound
    (hDaiYuan : DaiYuan f method)
    (hStationary : method.HasStationaryContinuation)
    {δ : ℝ}
    (hδ : 0 < δ)
    {N : ℕ}
    (hTail : ∀ n : ℕ, δ ≤ ‖method.g (N + n)‖) :
    ∀ n : ℕ,
      ‖method.d (N + n)‖ ^ (2 : ℕ) /
          (-inner ℝ (method.g (N + n)) (method.d (N + n))) ^ (2 : ℕ) ≤
        ‖method.d N‖ ^ (2 : ℕ) /
            (-inner ℝ (method.g N) (method.d N)) ^ (2 : ℕ) +
          n / δ ^ (2 : ℕ) := by
  let R : ℕ → ℝ := fun j ↦
    ‖method.d j‖ ^ (2 : ℕ) / (-inner ℝ (method.g j) (method.d j)) ^ (2 : ℕ)
  have hδSqPos : 0 < δ ^ (2 : ℕ) := by positivity
  intro n
  induction n with
  | zero =>
      -- The affine bound starts exactly at the base tail index.
      simp
  | succ n ih =>
      have hk : method.g (N + n) ≠ 0 := by
        have hNormPos : 0 < ‖method.g (N + n)‖ := lt_of_lt_of_le hδ (hTail n)
        exact norm_ne_zero_iff.mp (ne_of_gt hNormPos)
      have hkNext : method.g (N + n + 1) ≠ 0 := by
        have hNormPos : 0 < ‖method.g (N + n + 1)‖ := by
          have := hTail (n + 1)
          simpa [Nat.add_assoc] using lt_of_lt_of_le hδ this
        exact norm_ne_zero_iff.mp (ne_of_gt hNormPos)
      have hRec :
          R (N + n + 1) ≤
            1 / ‖method.g (N + n + 1)‖ ^ (2 : ℕ) + R (N + n) := by
        simpa [R, Nat.add_assoc] using
          daiYuanInverseQuadraticRecurrence
            hDaiYuan hStationary (N + n) hk hkNext
      have hGradTermLe :
          1 / ‖method.g (N + n + 1)‖ ^ (2 : ℕ) ≤ 1 / δ ^ (2 : ℕ) := by
        have hNormLe : δ ≤ ‖method.g (N + n + 1)‖ := by
          simpa [Nat.add_assoc] using hTail (n + 1)
        have hSqLe : δ ^ (2 : ℕ) ≤ ‖method.g (N + n + 1)‖ ^ (2 : ℕ) := by
          nlinarith [norm_nonneg (method.g (N + n + 1)), hNormLe]
        simpa using one_div_le_one_div_of_le hδSqPos hSqLe
      calc
        R (N + n + 1) ≤ 1 / ‖method.g (N + n + 1)‖ ^ (2 : ℕ) + R (N + n) := hRec
        _ ≤ 1 / δ ^ (2 : ℕ) + (R N + n / δ ^ (2 : ℕ)) := by
          nlinarith [hGradTermLe, ih]
        _ = R N + (n + 1) / δ ^ (2 : ℕ) := by
          have hδSqNe : δ ^ (2 : ℕ) ≠ 0 := ne_of_gt hδSqPos
          field_simp [hδSqNe]
          ring
        _ = ‖method.d N‖ ^ (2 : ℕ) / (-inner ℝ (method.g N) (method.d N)) ^ (2 : ℕ) +
              (↑(n + 1) : ℝ) / δ ^ (2 : ℕ) := by
          norm_num [R, Nat.cast_add]

/-- Helper for sun_yuan_otm_ch04_theorem_4_3_6_0212: a positive affine denominator dominates the
harmonic denominator up to the factor `max A 1`. -/
lemma oneDivAffineNat_lowerBoundHarmonic
    {A : ℝ}
    (hA : 0 < A)
    (n : ℕ) :
    (1 / max A 1) * (1 / (n + 1 : ℝ)) ≤ 1 / (A + n) := by
  have hDenPos : 0 < A + n := by positivity
  have hDenLe : A + n ≤ max A 1 * (n + 1 : ℝ) := by
    by_cases hA1 : A ≤ 1
    · rw [max_eq_right hA1]
      have hn : (0 : ℝ) ≤ n := by exact_mod_cast Nat.zero_le n
      nlinarith
    · have hOneLeA : 1 ≤ A := le_of_not_ge hA1
      rw [max_eq_left hOneLeA]
      have hn : (0 : ℝ) ≤ n := by exact_mod_cast Nat.zero_le n
      nlinarith
  -- Reverse the denominator comparison through reciprocals on positive reals.
  have hInv := one_div_le_one_div_of_le hDenPos hDenLe
  simpa [one_div, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hInv

/-- Helper for sun_yuan_otm_ch04_theorem_4_3_6_0212: the Dai-Yuan objective-drop estimate and
inverse-quadratic recurrence rule out every positive eventual lower bound on the gradient norm. -/
lemma noPositiveEventualLowerBound_gradientNorm
    (hDaiYuan : DaiYuan f method)
    (hStationary : method.HasStationaryContinuation)
    (hBddBelow : BddBelow (f '' LevelSet))
    (hGradLipschitz : ∃ L : NNReal, LipschitzOnWith L (gradient f) LevelSet) :
    ¬ ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ k : ℕ in atTop, δ ≤ ‖gradient f (method.x k)‖ := by
  by_cases hZero : ∃ k : ℕ, method.g k = 0
  · rintro ⟨δ, hδ, hEventually⟩
    rcases hZero with ⟨k, hk⟩
    have hEventuallyZero :
        ∀ᶠ t : ℕ in atTop, ‖gradient f (method.x t)‖ = 0 := by
      refine Filter.eventually_atTop.2 ⟨k, ?_⟩
      intro t ht
      -- After a zero recorded gradient, stationary continuation makes every later gradient zero.
      have hgt : method.g t = 0 :=
        method.g_eq_zero_of_gradient_eq_zero hStationary hk ht
      simp [method.gradient_eq t, hgt]
    have hImpossible : ∀ᶠ t : ℕ in atTop, False := by
      filter_upwards [hEventually, hEventuallyZero] with t ht hzeroNorm
      linarith
    rcases Filter.eventually_atTop.1 hImpossible with ⟨M, hM⟩
    exact hM M le_rfl
  · rintro ⟨δ, hδ, hEventually⟩
    rcases hGradLipschitz with ⟨L, hLip⟩
    rcases Filter.eventually_atTop.1 hEventually with ⟨N, hN⟩
    have hNoZero : ∀ k : ℕ, method.g k ≠ 0 := by
      intro k hk
      exact hZero ⟨k, hk⟩
    have hTail : ∀ n : ℕ, δ ≤ ‖method.g (N + n)‖ := by
      intro n
      -- Move the eventual lower bound from the canonical gradient to the recorded gradient field.
      simpa [method.gradient_eq (N + n)] using hN (N + n) (Nat.le_add_right N n)
    let a : ℕ → ℝ := fun j ↦ -inner ℝ (method.g j) (method.d j)
    let R : ℕ → ℝ := fun j ↦ ‖method.d j‖ ^ (2 : ℕ) / (a j) ^ (2 : ℕ)
    let c : ℝ := hDaiYuan.ρ * (1 - hDaiYuan.σ) / ((L : ℝ) + 1)
    let A : ℝ := δ ^ (2 : ℕ) * R N
    let cTail : ℝ := c * δ ^ (2 : ℕ) / max A 1
    have hcPos : 0 < c := by
      -- The objective-drop constant is strictly positive on the Wolfe-Powell parameter range.
      dsimp [c]
      have hOneSubPos : 0 < 1 - hDaiYuan.σ := by
        linarith [hDaiYuan.wolfeParameters.sigma_lt_one]
      exact div_pos
        (mul_pos hDaiYuan.wolfeParameters.rho_pos hOneSubPos)
        (by positivity)
    have hRNPos : 0 < R N := by
      have hInnerNeg :
          inner ℝ (method.g N) (method.d N) < 0 :=
        innerGradient_direction_neg hDaiYuan hStationary N (hNoZero N)
      have haN : 0 < a N := by
        dsimp [a]
        linarith
      have hdN : method.d N ≠ 0 :=
        direction_ne_of_gradient_ne hDaiYuan hStationary (hNoZero N)
      dsimp [R]
      exact div_pos
        (pow_pos (norm_pos_iff.mpr hdN) 2)
        (pow_pos haN 2)
    have hAPos : 0 < A := by
      dsimp [A]
      exact mul_pos (pow_pos hδ 2) hRNPos
    have hCTailPos : 0 < cTail := by
      dsimp [cTail]
      exact div_pos
        (mul_pos hcPos (pow_pos hδ 2))
        (lt_of_lt_of_le zero_lt_one (le_max_right A 1))
    have hTailBound :
        ∀ n : ℕ, R (N + n) ≤ R N + n / δ ^ (2 : ℕ) := by
      simpa [R, a] using
        tailInverseQuadraticBound hDaiYuan hStationary (δ := δ) hδ (N := N) hTail
    rcases hBddBelow with ⟨b, hb⟩
    have hGapLower :
        ∀ n : ℕ,
          cTail * (1 / (n + 1 : ℝ)) ≤
            f (method.x (N + n)) - f (method.x (N + n + 1)) := by
      intro n
      have hk : method.g (N + n) ≠ 0 := hNoZero (N + n)
      have hObjectiveDrop :=
        objectiveDrop_lowerBound hDaiYuan hStationary hLip (N + n) hk
      have hInnerNeg :
          inner ℝ (method.g (N + n)) (method.d (N + n)) < 0 :=
        innerGradient_direction_neg hDaiYuan hStationary (N + n) hk
      have haPos : 0 < a (N + n) := by
        dsimp [a]
        linarith
      have hdNe : method.d (N + n) ≠ 0 :=
        direction_ne_of_gradient_ne hDaiYuan hStationary hk
      have hRPos : 0 < R (N + n) := by
        dsimp [R]
        exact div_pos
          (pow_pos (norm_pos_iff.mpr hdNe) 2)
          (pow_pos haPos 2)
      have hReciprocal :
          1 / R (N + n) =
            (a (N + n)) ^ (2 : ℕ) / ‖method.d (N + n)‖ ^ (2 : ℕ) := by
        have haSqNe : (a (N + n)) ^ (2 : ℕ) ≠ 0 := pow_ne_zero 2 (ne_of_gt haPos)
        have hdSqNe : ‖method.d (N + n)‖ ^ (2 : ℕ) ≠ 0 := by
          exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hdNe)
        -- The normalized drop factor is the reciprocal of the recurrence quantity `R`.
        dsimp [R]
        field_simp [haSqNe, hdSqNe]
      have hInvTail :
          1 / (R N + n / δ ^ (2 : ℕ)) ≤ 1 / R (N + n) := by
        exact one_div_le_one_div_of_le hRPos (hTailBound n)
      have hAffineRewrite :
          c / (R N + n / δ ^ (2 : ℕ)) = (c * δ ^ (2 : ℕ)) / (A + n) := by
        have hδSqNe : δ ^ (2 : ℕ) ≠ 0 := ne_of_gt (pow_pos hδ 2)
        dsimp [A]
        field_simp [hδSqNe]
      have hAffineHarmonic :
          cTail * (1 / (n + 1 : ℝ)) ≤ (c * δ ^ (2 : ℕ)) / (A + n) := by
        have hAffineCompare :
            (1 / max A 1) * (1 / (n + 1 : ℝ)) ≤ 1 / (A + n) :=
          oneDivAffineNat_lowerBoundHarmonic hAPos n
        have hScaled :=
          mul_le_mul_of_nonneg_left hAffineCompare (show 0 ≤ c * δ ^ (2 : ℕ) by positivity)
        dsimp [cTail]
        simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hScaled
      have hDropFromR :
          c / (R N + n / δ ^ (2 : ℕ)) ≤
            c * ((a (N + n)) ^ (2 : ℕ) / ‖method.d (N + n)‖ ^ (2 : ℕ)) := by
        calc
          c / (R N + n / δ ^ (2 : ℕ)) =
              c * (1 / (R N + n / δ ^ (2 : ℕ))) := by ring
          _ ≤ c * (1 / R (N + n)) := by
            exact mul_le_mul_of_nonneg_left hInvTail hcPos.le
          _ = c * ((a (N + n)) ^ (2 : ℕ) / ‖method.d (N + n)‖ ^ (2 : ℕ)) := by
            rw [hReciprocal]
      -- Combine the affine recurrence bound with the quantitative one-step objective drop.
      calc
        cTail * (1 / (n + 1 : ℝ)) ≤ (c * δ ^ (2 : ℕ)) / (A + n) := hAffineHarmonic
        _ = c / (R N + n / δ ^ (2 : ℕ)) := by rw [hAffineRewrite]
        _ ≤ c * ((a (N + n)) ^ (2 : ℕ) / ‖method.d (N + n)‖ ^ (2 : ℕ)) := hDropFromR
        _ ≤ f (method.x (N + n)) - f (method.x (N + n + 1)) := by
          simpa [c, a] using hObjectiveDrop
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
            gcongr with i hi
            exact hGapLower i
      have hTelescoped :
          Finset.sum (Finset.range m)
              (fun i ↦ f (method.x (N + i)) - f (method.x (N + i + 1))) =
            f (method.x N) - f (method.x (N + m)) := by
        simpa [Nat.add_assoc] using
          (sumRangeAdjacentSub (fun i : ℕ ↦ f (method.x (N + i))) m)
      have hLowerAtTail :
          b ≤ f (method.x (N + m)) := by
        exact hb ⟨method.x (N + m), iterates_memLevelSet hDaiYuan hStationary (N + m), rfl⟩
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

/-- Chapter04 Theorem 4.3.6 (2): under `C¹` regularity on the canonical lower level set
`LevelSet`, the lower-level-set lower-bound and gradient-Lipschitz hypotheses there, together
with the Dai-Yuan Wolfe-Powell and post-termination stationary-continuation bridges recorded
here, allowing finite termination at a stationary point, the source conclusion holds in its
direct filter form on the canonical gradient along the iterate sequence:
`liminf (fun k : ℕ ↦ ‖gradient f (method.x k)‖) atTop = 0`. -/
theorem gradientNorm_liminf_zero
    (hDaiYuan : DaiYuan f method)
    (hStationary : method.HasStationaryContinuation)
    (hC1 : ContDiffOn ℝ 1 f LevelSet)
    (hBddBelow : BddBelow (f '' LevelSet))
    (hGradLipschitz : ∃ L : NNReal, LipschitzOnWith L (gradient f) LevelSet) :
    liminf (fun k : ℕ ↦ ‖gradient f (method.x k)‖) atTop = 0 := by
  -- Route correction: once the one-step drop estimate is in place, the main theorem reduces to
  -- ruling out positive eventual tail lower bounds and then invoking the generic liminf lemma.
  have hNoLower :
      ¬ ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ k : ℕ in atTop, δ ≤ ‖gradient f (method.x k)‖ :=
    noPositiveEventualLowerBound_gradientNorm hDaiYuan hStationary hBddBelow hGradLipschitz
  exact
    liminf_eq_zero_of_noPositiveEventualLowerBound
      (fun k : ℕ ↦ ‖gradient f (method.x k)‖)
      (fun k ↦ norm_nonneg _)
      hNoLower

end ConjugateGradientRun.DaiYuan

end
