/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import SunYuanOptimizationTheoryMethods.Chapter01.Definition_1_4_3
import SunYuanOptimizationTheoryMethods.Chapter04.Algorithm_4_2_extra_1
import SunYuanOptimizationTheoryMethods.Chapter04.Theorem_4_3_4.DirectionRatio
import SunYuanOptimizationTheoryMethods.Chapter04.Theorem_4_3_4.Wolfe

open scoped BigOperators

noncomputable section

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {f : E → ℝ}

open ConjugateGradientRun

/-- Helper for Chapter04 Theorem 4.3.4: a geometric partial sum with ratio `σ ∈ [0, 1 / 2)`
is strictly smaller than `2`. -/
lemma geometricPartialSum_lt_two_of_nonneg_lt_half
    {σ : ℝ} (hσ_nonneg : 0 ≤ σ) (hσ_lt_half : σ < 1 / 2) (k : ℕ) :
    Finset.sum (Finset.range (k + 1)) (fun j ↦ σ ^ j) < 2 := by
  have hσ_lt_one : σ < 1 := by
    linarith
  have hSummable : Summable (fun j : ℕ ↦ σ ^ j) :=
    summable_geometric_of_lt_one hσ_nonneg hσ_lt_one
  -- Bound the finite partial sum by the infinite geometric series.
  have hPartialLe :
      Finset.sum (Finset.range (k + 1)) (fun j ↦ σ ^ j) ≤ ∑' j : ℕ, σ ^ j :=
    hSummable.sum_le_tsum _ (fun _ _ ↦ pow_nonneg hσ_nonneg _)
  have hOneMinusPos : 0 < 1 - σ := by
    linarith
  have hHalfLtOneMinus : (1 / 2 : ℝ) < 1 - σ := by
    linarith
  have hGeomLtTwo : (1 - σ)⁻¹ < 2 := by
    -- Compare inverses using `1 / 2 < 1 - σ`.
    have hInvLt :
        (1 - σ)⁻¹ < ((1 / 2 : ℝ))⁻¹ :=
      (inv_lt_inv₀ hOneMinusPos (by norm_num : (0 : ℝ) < 1 / 2)).2 hHalfLtOneMinus
    norm_num at hInvLt ⊢
    exact hInvLt
  exact lt_of_le_of_lt hPartialLe <|
    by simpa [tsum_geometric_of_lt_one hσ_nonneg hσ_lt_one] using hGeomLtTwo

/-- Helper for Chapter04 Theorem 4.3.4: the Fletcher-Reeves ratio at step `k + 1` rewrites to
`-1` plus the normalized cross term with the previous direction. -/
lemma fletcherReeves_directionRatioStepEq
    (method : FletcherReevesMethod E f)
    (k : ℕ)
    (hk : method.g k ≠ 0)
    (hkNext : method.g (k + 1) ≠ 0) :
    method.toConjugateGradientRun.directionRatio (k + 1) =
      -1 + inner ℝ (method.g (k + 1)) (method.d k) / ‖method.g k‖ ^ (2 : ℕ) := by
  have hPrevDenNe : ‖method.g k‖ ^ (2 : ℕ) ≠ 0 := by
    exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hk)
  have hNextDenNe : ‖method.g (k + 1)‖ ^ (2 : ℕ) ≠ 0 := by
    exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hkNext)
  -- Expand the Fletcher-Reeves direction recurrence and isolate the cross term.
  calc
    method.toConjugateGradientRun.directionRatio (k + 1) =
        (-(‖method.g (k + 1)‖ ^ (2 : ℕ)) +
            (‖method.g (k + 1)‖ ^ (2 : ℕ) / ‖method.g k‖ ^ (2 : ℕ)) *
              inner ℝ (method.g (k + 1)) (method.d k)) /
          ‖method.g (k + 1)‖ ^ (2 : ℕ) := by
      simp [ConjugateGradientRun.directionRatio, method.direction_eq k hk hkNext,
        method.beta_eq k hk hkNext, fletcherReevesCoefficient,
        inner_add_right, inner_smul_right]
    _ = -1 + inner ℝ (method.g (k + 1)) (method.d k) / ‖method.g k‖ ^ (2 : ℕ) := by
      field_simp [hPrevDenNe, hNextDenNe]

/-- Helper for Chapter04 Theorem 4.3.4: the strong Wolfe curvature condition gives the
two-sided one-step estimate for the Fletcher-Reeves direction ratio. -/
lemma fletcherReeves_directionRatioStepBounds
    (method : FletcherReevesMethod E f)
    (hWolfe : StrongWolfePowell f method.toConjugateGradientRun)
    (k : ℕ)
    (hk : method.g k ≠ 0)
    (hkNext : method.g (k + 1) ≠ 0) :
    -1 + hWolfe.σ * method.toConjugateGradientRun.directionRatio k ≤
      method.toConjugateGradientRun.directionRatio (k + 1) ∧
      method.toConjugateGradientRun.directionRatio (k + 1) ≤
        -1 - hWolfe.σ * method.toConjugateGradientRun.directionRatio k := by
  have hPrevDenPos : 0 < ‖method.g k‖ ^ (2 : ℕ) := by
    exact pow_pos (norm_pos_iff.mpr hk) 2
  have hCurvDiv :=
    div_le_div_of_nonneg_right (hWolfe.strongCurvature k hk) hPrevDenPos.le
  have hRatioAbs :
      |inner ℝ (method.g (k + 1)) (method.d k) / ‖method.g k‖ ^ (2 : ℕ)| ≤
        -hWolfe.σ * method.toConjugateGradientRun.directionRatio k := by
    -- Divide the strong-curvature bound by the positive previous norm square.
    simpa [ConjugateGradientRun.directionRatio, abs_div, abs_of_nonneg hPrevDenPos.le,
      div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hCurvDiv
  rcases abs_le.mp hRatioAbs with ⟨hLowerCross, hUpperCross⟩
  have hStepEq := fletcherReeves_directionRatioStepEq method k hk hkNext
  constructor
  · -- Insert the lower cross-term bound into the ratio recurrence.
    nlinarith [hLowerCross, hStepEq]
  · -- Insert the upper cross-term bound into the ratio recurrence.
    nlinarith [hUpperCross, hStepEq]

/-- sun_yuan_otm_ch04_theorem_4_3_4_0210
Chapter04 Theorem 4.3.4 (1): for a Fletcher-Reeves conjugate-gradient method whose step sizes
satisfy the strong Wolfe-Powell rule, the estimate
`-∑ j in Finset.range (k + 1), hWolfe.σ ^ j ≤ method.directionRatio k ≤
  -2 + ∑ j in Finset.range (k + 1), hWolfe.σ ^ j`
holds at each nonterminated stage `k`; the nontermination side condition is made explicit
because `method.directionRatio k` uses `‖method.g k‖²` in the denominator. -/
theorem fletcherReeves_directionRatio_bounds
    (method : FletcherReevesMethod E f)
    (hWolfe : StrongWolfePowell f method.toConjugateGradientRun)
    (k : ℕ)
    (hk : ¬ method.terminatedAt k) :
    -(Finset.sum (Finset.range (k + 1)) fun j ↦ hWolfe.σ ^ j) ≤
      method.toConjugateGradientRun.directionRatio k ∧
      method.toConjugateGradientRun.directionRatio k ≤
        -2 + Finset.sum (Finset.range (k + 1)) (fun j ↦ hWolfe.σ ^ j) := by
  -- Induct on the stage while keeping the nontermination hypothesis explicit.
  induction k with
  | zero =>
      have hg0 : method.g 0 ≠ 0 := by
        simpa [ConjugateGradientIterativeScheme.terminatedAt] using hk
      have hDenPos : 0 < ‖method.g 0‖ ^ (2 : ℕ) := by
        exact pow_pos (norm_pos_iff.mpr hg0) 2
      have hDenNe : ‖method.g 0‖ ^ (2 : ℕ) ≠ 0 := ne_of_gt hDenPos
      have hRatioZero : method.toConjugateGradientRun.directionRatio 0 = -1 := by
        -- At the initial stage the search direction is exactly `-g₀`.
        calc
          method.toConjugateGradientRun.directionRatio 0 =
              (-(‖method.g 0‖ ^ (2 : ℕ))) / ‖method.g 0‖ ^ (2 : ℕ) := by
            simp [ConjugateGradientRun.directionRatio, method.direction_zero]
          _ = -1 := by
            field_simp [hDenNe]
      constructor
      · -- The lower bound reduces to the identity `-1 ≤ -1`.
        norm_num [hRatioZero]
      · -- The upper bound reduces to the identity `-1 ≤ -1`.
        norm_num [hRatioZero]
  | succ k ih =>
      have hkPrev : ¬ method.terminatedAt k := by
        intro hkTerm
        exact hk <|
          method.toConjugateGradientIterativeScheme.terminatedAt_mono
            method.hasStationaryContinuation hkTerm (Nat.le_succ k)
      have hgk : method.g k ≠ 0 := by
        simpa [ConjugateGradientIterativeScheme.terminatedAt] using hkPrev
      have hgkNext : method.g (k + 1) ≠ 0 := by
        simpa [ConjugateGradientIterativeScheme.terminatedAt] using hk
      have hσ_pos : 0 < hWolfe.σ := by
        exact lt_trans hWolfe.wolfeParameters.rho_pos hWolfe.wolfeParameters.rho_lt_sigma
      rcases ih hkPrev with ⟨hLowerPrev, _⟩
      rcases fletcherReeves_directionRatioStepBounds method hWolfe k hgk hgkNext with
        ⟨hLowerStep, hUpperStep⟩
      have hGeomSucc :
          Finset.sum (Finset.range (k + 2)) (fun j ↦ hWolfe.σ ^ j) =
            hWolfe.σ * Finset.sum (Finset.range (k + 1)) (fun j ↦ hWolfe.σ ^ j) + 1 := by
        simpa using (geom_sum_succ (x := hWolfe.σ) (n := k + 1))
      constructor
      · -- Combine the previous lower bound with the one-step lower recurrence.
        have hAux :
            -1 - hWolfe.σ * Finset.sum (Finset.range (k + 1)) (fun j ↦ hWolfe.σ ^ j) ≤
              method.toConjugateGradientRun.directionRatio (k + 1) := by
          nlinarith [hLowerPrev, hLowerStep, hσ_pos]
        rw [hGeomSucc]
        nlinarith [hAux]
      · -- Combine the previous lower bound with the one-step upper recurrence.
        have hAux :
            method.toConjugateGradientRun.directionRatio (k + 1) ≤
              -1 + hWolfe.σ *
                Finset.sum (Finset.range (k + 1)) (fun j ↦ hWolfe.σ ^ j) := by
          nlinarith [hLowerPrev, hUpperStep, hσ_pos]
        rw [hGeomSucc]
        nlinarith [hAux]

/-- The lower bound from `fletcherReeves_directionRatio_bounds`, exposed separately for later
rewriting and monotonicity arguments. -/
theorem fletcherReeves_directionRatio_lowerBound
    (method : FletcherReevesMethod E f)
    (hWolfe : StrongWolfePowell f method.toConjugateGradientRun)
    (k : ℕ)
    (hk : ¬ method.terminatedAt k) :
    -(Finset.sum (Finset.range (k + 1)) fun j ↦ hWolfe.σ ^ j) ≤
      method.toConjugateGradientRun.directionRatio k :=
  (fletcherReeves_directionRatio_bounds method hWolfe k hk).1

/-- The upper bound from `fletcherReeves_directionRatio_bounds`, exposed separately for later
rewriting and comparison arguments. -/
theorem fletcherReeves_directionRatio_upperBound
    (method : FletcherReevesMethod E f)
    (hWolfe : StrongWolfePowell f method.toConjugateGradientRun)
    (k : ℕ)
    (hk : ¬ method.terminatedAt k) :
    method.toConjugateGradientRun.directionRatio k ≤
      -2 + Finset.sum (Finset.range (k + 1)) (fun j ↦ hWolfe.σ ^ j) :=
  (fletcherReeves_directionRatio_bounds method hWolfe k hk).2

/-- Chapter04 Theorem 4.3.4 (2): under the same strong Wolfe-Powell hypotheses, every
nonterminated Fletcher-Reeves search direction is a descent direction, expressed through the
canonical owner `IsDescentDirectionAt f (method.x k) (method.d k)`. -/
theorem fletcherReeves_descentDirection
    (method : FletcherReevesMethod E f)
    (hWolfe : StrongWolfePowell f method.toConjugateGradientRun)
    (k : ℕ)
    (hk : ¬ method.terminatedAt k) :
    IsDescentDirectionAt f (method.x k) (method.d k) := by
  have hgk : method.g k ≠ 0 := by
    simpa [ConjugateGradientIterativeScheme.terminatedAt] using hk
  have hσ_pos : 0 < hWolfe.σ := by
    exact lt_trans hWolfe.wolfeParameters.rho_pos hWolfe.wolfeParameters.rho_lt_sigma
  have hσ_nonneg : 0 ≤ hWolfe.σ := le_of_lt hσ_pos
  have hUpper :=
    fletcherReeves_directionRatio_upperBound method hWolfe k hk
  have hGeomLtTwo :
      Finset.sum (Finset.range (k + 1)) (fun j ↦ hWolfe.σ ^ j) < 2 :=
    geometricPartialSum_lt_two_of_nonneg_lt_half hσ_nonneg hWolfe.sigma_lt_half k
  have hRatioNeg : method.toConjugateGradientRun.directionRatio k < 0 := by
    -- The Chapter 4 upper bound is negative because the geometric sum is `< 2`.
    nlinarith [hUpper, hGeomLtTwo]
  have hDenPos : 0 < ‖method.g k‖ ^ (2 : ℕ) := by
    exact pow_pos (norm_pos_iff.mpr hgk) 2
  have hInnerNeg : inner ℝ (method.g k) (method.d k) < 0 := by
    have hRatioExpr :
        inner ℝ (method.g k) (method.d k) / ‖method.g k‖ ^ (2 : ℕ) < 0 := by
      simpa [ConjugateGradientRun.directionRatio] using hRatioNeg
    -- A negative normalized ratio forces the numerator itself to be negative.
    by_contra hInnerNonneg
    have hInnerNonneg' : 0 ≤ inner ℝ (method.g k) (method.d k) :=
      le_of_not_gt hInnerNonneg
    have hDivNonneg :
        0 ≤ inner ℝ (method.g k) (method.d k) / ‖method.g k‖ ^ (2 : ℕ) :=
      div_nonneg hInnerNonneg' hDenPos.le
    linarith
  -- Rewrite the negative gradient pairing as the descent-direction predicate.
  simpa [IsDescentDirectionAt, method.gradient_eq k] using hInnerNeg

/-- Under the strong Wolfe-Powell hypotheses, every nonterminated Fletcher-Reeves search
direction has negative gradient pairing with the current gradient data. -/
theorem fletcherReeves_descentDirection_inner_neg
    (method : FletcherReevesMethod E f)
    (hWolfe : StrongWolfePowell f method.toConjugateGradientRun)
    (k : ℕ)
    (hk : ¬ method.terminatedAt k) :
    inner ℝ (method.g k) (method.d k) < 0 := by
  have hDescent : IsDescentDirectionAt f (method.x k) (method.d k) :=
    fletcherReeves_descentDirection method hWolfe k hk
  simpa [IsDescentDirectionAt, method.gradient_eq k] using hDescent

end
