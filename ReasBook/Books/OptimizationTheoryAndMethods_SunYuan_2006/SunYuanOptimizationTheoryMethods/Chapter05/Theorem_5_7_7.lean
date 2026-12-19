/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter05.Algorithm_5_7_2
import SunYuanOptimizationTheoryMethods.Chapter01.Definition_1_5_extra_2
import SunYuanOptimizationTheoryMethods.Chapter05.Lemma_5_3_2
import SunYuanOptimizationTheoryMethods.Chapter05.Lemma_5_7_6
import SunYuanOptimizationTheoryMethods.Chapter05.Theorem_5_7_4
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Convex.Extrema
import Mathlib.Analysis.Convex.Strong
import Mathlib.Topology.MetricSpace.Bounded

noncomputable section

open Filter

section

variable {n : ℕ}

local notation "Point" => EuclideanSpace ℝ (Fin n)

-- Domain sampling for this refine pass:
-- * project owner `LBFGSMethod` from `Algorithm_5_7_2.lean`
-- * project owner `LBFGSMethod.terminatedAt` from `Algorithm_5_7_2.lean`
-- * project owner `rAtLeastLinearConvergenceTo` from Chapter 1
-- * mathlib owner `StrongConvexOn`
-- The L-BFGS method data are canonical upstream; this file only owns the geometric
-- error-bound conclusion through the canonical Chapter 1 at-least-`R`-linear convergence
-- owner.

/-- Helper for Chapter05 Theorem 5.7.7: a positive multiple of a geometric sequence with ratio
`β ∈ (0, 1)` converges `Q`-linearly to `0`. -/
private lemma scaledGeometric_hasQLinearConvergenceTo_zero
    {C β : ℝ} (hC : 0 < C) (hβ0 : 0 < β) (hβ1 : β < 1) :
    HasQLinearConvergenceTo (fun k : ℕ ↦ C * β ^ k) 0 := by
  -- Use the constant ratio `β` as the canonical `Q`-linear witness.
  refine ⟨β, hβ1, ?_⟩
  refine
    { one_le := by norm_num
      beta_pos := hβ0
      tendsto := ?_
      ratio_tendsto := ?_ }
  · -- The geometric factor tends to zero, so any positive scalar multiple does too.
    simpa [pow_succ', mul_assoc, mul_left_comm, mul_comm] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hβ0.le hβ1).const_mul C
  · -- The first-order `Q`-ratio is identically `β`.
    have hratio :
        qErrorRatio (fun k : ℕ ↦ C * β ^ k) 0 1 = fun _ : ℕ ↦ β := by
      funext k
      have hkpow : C * β ^ k ≠ 0 := by positivity
      calc
        qErrorRatio (fun k : ℕ ↦ C * β ^ k) 0 1 k
            = (C * β ^ (k + 1)) / (C * β ^ k) := by
                rw [qErrorRatio_apply]
                simp [abs_of_nonneg, hC.le, hβ0.le]
        _ = β := by
          rw [pow_succ']
          field_simp [hkpow]
    rw [hratio]
    simp

/-- Helper for Chapter05 Theorem 5.7.7: once the L-BFGS stopping test holds at stage `N`, it
holds at every later stage. -/
private lemma lbfgs_terminatedAt_mono
    {f : Point → ℝ} (A : LBFGSMethod n f) {N k : ℕ}
    (hN : A.terminatedAt N) (hNk : N ≤ k) :
    A.terminatedAt k := by
  -- Propagate termination using the post-termination gradient constancy.
  induction hNk with
  | refl =>
      exact hN
  | @step k hNk ih =>
      simpa [LBFGSMethod.terminatedAt, A.g_eq_succ_of_terminatedAt ih] using ih

/-- Helper for Chapter05 Theorem 5.7.7: after the stopping test is triggered, the iterate tail
is constant. -/
private lemma lbfgs_iterate_eq_of_terminatedAt_ge
    {f : Point → ℝ} (A : LBFGSMethod n f) {N k : ℕ}
    (hN : A.terminatedAt N) (hNk : N ≤ k) :
    A k = A N := by
  -- Propagate iterate constancy one step at a time along the terminated tail.
  induction hNk with
  | refl =>
      rfl
  | @step k hNk ih =>
      have hk : A.terminatedAt k :=
        lbfgs_terminatedAt_mono A hN hNk
      calc
        A (k + 1) = A k := A.x_eq_succ_of_terminatedAt hk
        _ = A N := ih

/-- Helper for Chapter05 Theorem 5.7.7: an eventually constant tail at `xStar` already gives the
canonical Chapter 1 at-least-`R`-linear rate. -/
private lemma rAtLeastLinear_of_eventuallyConstantAt
    (x : ℕ → Point) (xStar : Point)
    (hConst : ∃ N, ∀ k ≥ N, x k = xStar) :
    rAtLeastLinearConvergenceTo x xStar := by
  rcases hConst with ⟨N, hN⟩
  let C0 : ℝ := (Finset.range (N + 1)).sup' (by simp) fun j ↦ ‖x j - xStar‖ / ((2 : ℝ)⁻¹) ^ j
  let C : ℝ := max 1 C0
  let q : ℕ → ℝ := fun k ↦ C * ((2 : ℝ)⁻¹) ^ k
  have hC : 0 < C := by
    exact lt_of_lt_of_le zero_lt_one (le_max_left 1 C0)
  have hMajorant : IsNonnegErrorMajorant x xStar q := by
    refine ⟨?_, ?_⟩
    · intro k
      positivity
    · intro k
      by_cases hk : k ≤ N
      · -- A single prefix constant controls every iterate before the tail becomes constant.
        have hk_mem : k ∈ Finset.range (N + 1) := by
          exact Finset.mem_range.mpr (Nat.lt_succ_of_le hk)
        have hk_sup :
            ‖x k - xStar‖ / ((2 : ℝ)⁻¹) ^ k ≤ C0 := by
          exact Finset.le_sup' (f := fun j ↦ ‖x j - xStar‖ / ((2 : ℝ)⁻¹) ^ j) hk_mem
        have hpow_pos : 0 < ((2 : ℝ)⁻¹) ^ k := by positivity
        have hdiv :
            ‖x k - xStar‖ ≤ C0 * ((2 : ℝ)⁻¹) ^ k := by
          exact (div_le_iff₀ hpow_pos).mp hk_sup
        calc
          ‖x k - xStar‖ ≤ C0 * ((2 : ℝ)⁻¹) ^ k := hdiv
          _ ≤ C * ((2 : ℝ)⁻¹) ^ k := by
                gcongr
                exact le_max_right 1 C0
      · -- Beyond the trigger index, the sequence is exactly constant at `xStar`.
        have hEq : x k = xStar := hN k (le_of_not_ge hk)
        simp [q, hEq, hC.le]
  refine
    (rAtLeastLinearConvergenceTo_iff_exists_nonneg_qLinearMajorant x xStar).2
      ⟨q, hMajorant, ?_⟩
  exact
    scaledGeometric_hasQLinearConvergenceTo_zero
      hC (by norm_num) (by norm_num)

/-- Helper for Chapter05 Theorem 5.7.7: on `Set.univ`, the gradient inherits `C¹` regularity
from the ambient `C²` objective. -/
private lemma bfgs_gradient_contDiffOnUniv
    (f : Point → ℝ) (hC2 : ContDiff ℝ 2 f) :
    ContDiffOn ℝ 1 (gradient f) Set.univ := by
  -- Rewrite `gradient f` through the Riesz map so the `C²` regularity of `f` differentiates once.
  have hC1fderiv : ContDiffOn ℝ 1 (fderiv ℝ f) Set.univ := by
    simpa using hC2.contDiffOn.fderiv_of_isOpen isOpen_univ (by norm_num)
  change ContDiffOn ℝ 1 (fun z ↦ (InnerProductSpace.toDual ℝ Point).symm (fderiv ℝ f z)) Set.univ
  exact (InnerProductSpace.toDual ℝ Point).symm.contDiff.comp_contDiffOn hC1fderiv

/-- Helper for Chapter05 Theorem 5.7.7: on `Set.univ`, the derivative field
`z ↦ fderiv ℝ (gradient f) z` is continuous. -/
private lemma bfgs_fderivGradient_continuousOnUniv
    (f : Point → ℝ) (hC2 : ContDiff ℝ 2 f) :
    ContinuousOn (fun z ↦ fderiv ℝ (gradient f) z) Set.univ := by
  -- Once `gradient f` is `C¹`, its Fréchet derivative is continuous.
  exact
    (bfgs_gradient_contDiffOnUniv f hC2).continuousOn_fderiv_of_isOpen
      isOpen_univ le_rfl

/-- Helper for Chapter05 Theorem 5.7.7: the initial lower level set is compact for a globally
`C²` strongly convex objective. -/
private lemma bfgs_initialSublevelSet_isCompact
    (f : Point → ℝ) (x0 : Point) (m : ℝ)
    (hC2 : ContDiff ℝ 2 f)
    (hm : 0 < m)
    (hStrong : StrongConvexOn Set.univ m f) :
    IsCompact (initialSublevelSet f x0) := by
  have hBounded : Bornology.IsBounded (initialSublevelSet f x0) := by
    -- Strong convexity makes the anchored initial lower level set bounded.
    simpa [initialSublevelSet, lowerLevelSetOn] using
      boundedSublevelSet_of_strongConvex f x0 m hC2 hm hStrong
  have hClosed : IsClosed (initialSublevelSet f x0) := by
    -- The initial lower level set is a closed sublevel set of the continuous objective.
    simpa [initialSublevelSet] using isClosed_le hC2.continuous continuous_const
  exact (Metric.isCompact_iff_isClosed_bounded).2 ⟨hClosed, hBounded⟩

/-- Helper for Chapter05 Theorem 5.7.7: the Hessian quadratic form is uniformly bounded above on
the compact initial lower level set. -/
private lemma initialSublevelSet_hessianUpperBound
    (f : Point → ℝ) (x0 : Point) (m : ℝ)
    (hC2 : ContDiff ℝ 2 f)
    (hm : 0 < m)
    (hStrong : StrongConvexOn Set.univ m f) :
    ∃ M > 0, HasHessianUpperBoundOn (initialSublevelSet f x0) f M := by
  have hCompact : IsCompact (initialSublevelSet f x0) :=
    bfgs_initialSublevelSet_isCompact f x0 m hC2 hm hStrong
  have hDerivNormCont :
      ContinuousOn (fun z : Point ↦ ‖fderiv ℝ (gradient f) z‖) (initialSublevelSet f x0) := by
    -- The derivative of the gradient is continuous on the compact initial lower level set.
    exact ((bfgs_fderivGradient_continuousOnUniv f hC2).norm).mono (by intro z hz; simp)
  have hDerivImageCompact :
      IsCompact ((fun z : Point ↦ ‖fderiv ℝ (gradient f) z‖) '' initialSublevelSet f x0) := by
    exact hCompact.image_of_continuousOn hDerivNormCont
  have hDerivImageNonempty :
      ((fun z : Point ↦ ‖fderiv ℝ (gradient f) z‖) '' initialSublevelSet f x0).Nonempty := by
    refine ⟨‖fderiv ℝ (gradient f) x0‖, ?_⟩
    refine ⟨x0, ?_, rfl⟩
    simp [initialSublevelSet]
  obtain ⟨M0, hM0Greatest⟩ := hDerivImageCompact.exists_isGreatest hDerivImageNonempty
  let M : ℝ := max 1 M0
  have hM_pos : 0 < M := by
    dsimp [M]
    exact lt_of_lt_of_le zero_lt_one (le_max_left 1 M0)
  have hM0_bound :
      ∀ z ∈ initialSublevelSet f x0, ‖fderiv ℝ (gradient f) z‖ ≤ M0 := by
    intro z hz
    exact hM0Greatest.2 ⟨z, hz, rfl⟩
  refine ⟨M, hM_pos, ?_⟩
  intro z hz u
  have hNormBound : ‖fderiv ℝ (gradient f) z‖ ≤ M := by
    exact le_trans (hM0_bound z hz) (le_max_right 1 M0)
  have hQuad :
      inner ℝ u ((fderiv ℝ (gradient f) z) u) ≤ M * ‖u‖ ^ (2 : ℕ) := by
    let T : Point →L[ℝ] Point := fderiv ℝ (gradient f) z
    have hTu : ‖T u‖ ≤ ‖T‖ * ‖u‖ := T.le_opNorm u
    calc
      inner ℝ u (T u) ≤ ‖u‖ * ‖T u‖ := real_inner_le_norm _ _
      _ ≤ ‖u‖ * (‖T‖ * ‖u‖) := by
            gcongr
      _ = ‖T‖ * ‖u‖ ^ (2 : ℕ) := by
            rw [pow_two]
            ring
      _ ≤ M * ‖u‖ ^ (2 : ℕ) := by
            gcongr
  rw [iteratedFDerivDiag_eq_inner_fderivGradient (f := f) (x := z) (u := u) hC2.contDiffAt]
  exact hQuad

/-- Helper for Chapter05 Theorem 5.7.7: strong convexity at a global minimizer gives the source
lower gap bound `(m / 2) * ‖x - xStar‖² ≤ f x - f xStar`. -/
private lemma halfMulModulus_normSq_le_sub_globalMin_of_strongConvex
    (f : Point → ℝ) (m : ℝ) (xStar : Point)
    (hC2 : ContDiff ℝ 2 f)
    (hStrong : StrongConvexOn Set.univ m f)
    (hMin : IsMinOn f Set.univ xStar) :
    ∀ x : Point, (m / 2) * ‖x - xStar‖ ^ (2 : ℕ) ≤ f x - f xStar := by
  have hGradZero : gradient f xStar = 0 :=
    gradient_eq_zero_of_isMinOn_univ f xStar hC2 hMin
  intro x
  -- Specialize the strong-convexity support inequality at the minimizing point `xStar`.
  have hSupport :
      f x ≥
        f xStar + inner ℝ (gradient f xStar) (x - xStar) +
          (m / 2) * ‖x - xStar‖ ^ (2 : ℕ) := by
    simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using
      strongConvex_support_lower_at_step
        (f := f) (m := m) (xk := xStar) (xkp1 := x) hC2 hStrong
  rw [hGradZero] at hSupport
  simp at hSupport
  linarith

/-- Helper for Chapter05 Theorem 5.7.7: the anchored initial sublevel set of a strongly convex
objective is convex. -/
private lemma bfgs_initialSublevelSet_convex_of_strongConvex
    (f : Point → ℝ) (x0 : Point) (m : ℝ)
    (hm : 0 < m)
    (hStrong : StrongConvexOn Set.univ m f) :
    Convex ℝ (initialSublevelSet f x0) := by
  -- Strong convexity specializes to ordinary convexity, and convex sublevel sets are convex.
  have hConvexOn : ConvexOn ℝ Set.univ f := by
    have hStrongZero : StrongConvexOn Set.univ 0 f :=
      hStrong.mono hm.le
    simpa using (strongConvexOn_zero (s := Set.univ) (f := f)).1 hStrongZero
  simpa [initialSublevelSet] using hConvexOn.convex_le (f x0)

/-- Helper for Chapter05 Theorem 5.7.7: along a step whose endpoints stay in a convex set with a
local Hessian upper bound, the secant pairing is bounded by `M * ‖xkp1 - xk‖²`. -/
private lemma secantInner_le_hessianUpper_mul_stepNormSq_onConvexSet
    (f : Point → ℝ) {S : Set Point} (hConvex : Convex ℝ S)
    (hC2 : ContDiff ℝ 2 f) {M : ℝ}
    (hUpperHessian : HasHessianUpperBoundOn S f M)
    {xk xkp1 : Point} (hxk : xk ∈ S) (hxkp1 : xkp1 ∈ S) :
    inner ℝ (gradient f xkp1 - gradient f xk) (xkp1 - xk) ≤
      M * ‖xkp1 - xk‖ ^ (2 : ℕ) := by
  -- Trace `f` along the realized step and apply the one-dimensional mean value theorem on `[0,1]`.
  let s : Point := xkp1 - xk
  let ψ : ℝ → ℝ := LineSearch.profile f xk s
  let I : Set ℝ := Set.Icc (0 : ℝ) 1
  let g : ℝ → ℝ := derivWithin ψ I
  have hs : UniqueDiffOn ℝ I := by
    simpa [I] using uniqueDiffOn_Icc (show (0 : ℝ) < 1 by norm_num)
  have h_segment_univ : segment ℝ xk (xk + (1 : ℝ) • s) ⊆ Set.univ := by
    intro y hy
    simp
  have hψC2 : ContDiffOn ℝ 2 ψ I := by
    -- Global `C²` regularity already controls the traced profile on `[0,1]`.
    simpa [ψ, I, Set.uIcc_of_le zero_le_one, one_smul] using
      unitIntervalTraceContDiffOn f xk s 1 h_segment_univ hC2.contDiffOn
  have hDiff0_f : DifferentiableAt ℝ f xk :=
    ((hC2.of_le (by norm_num)).contDiffAt : ContDiffAt ℝ 1 f xk).differentiableAt (by norm_num)
  have hDiff1_f : DifferentiableAt ℝ f xkp1 :=
    ((hC2.of_le (by norm_num)).contDiffAt : ContDiffAt ℝ 1 f xkp1).differentiableAt (by norm_num)
  have hψDiff0 : DifferentiableAt ℝ ψ 0 := by
    -- The left endpoint of the trace is the current point `xk`.
    have hDiff0_trace : DifferentiableAt ℝ f (xk + (0 : ℝ) • ((1 : ℝ) • s)) := by
      simpa [zero_smul] using hDiff0_f
    change DifferentiableAt ℝ (f ∘ fun t : ℝ ↦ xk + t • s) 0
    simpa [ψ, s, zero_smul] using
      hDiff0_trace.comp 0 (unitIntervalTraceHasDerivAt xk s 1 0).differentiableAt
  have hψDiff1 : DifferentiableAt ℝ ψ 1 := by
    -- The right endpoint of the trace is the next point `xkp1`.
    have hDiff1_trace : DifferentiableAt ℝ f (xk + (1 : ℝ) • ((1 : ℝ) • s)) := by
      simpa [s, one_smul, add_sub_cancel] using hDiff1_f
    change DifferentiableAt ℝ (f ∘ fun t : ℝ ↦ xk + t • s) 1
    simpa [ψ, s, one_smul, add_sub_cancel] using
      hDiff1_trace.comp 1 (unitIntervalTraceHasDerivAt xk s 1 1).differentiableAt
  have hg_diff' : DifferentiableOn ℝ (iteratedDerivWithin 1 ψ I) I :=
    hψC2.differentiableOn_iteratedDerivWithin (by norm_num) hs
  have hg_diff : DifferentiableOn ℝ g I := by
    simpa [g, I, iteratedDerivWithin_one] using hg_diff'
  have hg_cont' : ContinuousOn (iteratedDerivWithin 1 ψ I) I :=
    hψC2.continuousOn_iteratedDerivWithin (by norm_num) hs
  have hg_cont : ContinuousOn g I := by
    simpa [g, I, iteratedDerivWithin_one] using hg_cont'
  have h0mem : (0 : ℝ) ∈ I := by simp [I]
  have h1mem : (1 : ℝ) ∈ I := by simp [I]
  have hDerivWithin0 : g 0 = deriv ψ 0 := by
    simpa [g] using hψDiff0.derivWithin (hs 0 h0mem)
  have hDerivWithin1 : g 1 = deriv ψ 1 := by
    simpa [g] using hψDiff1.derivWithin (hs 1 h1mem)
  obtain ⟨ξ, hξ, hMVT⟩ :=
    exists_deriv_eq_slope' g zero_lt_one hg_cont
      (hg_diff.mono (by
        intro t ht
        exact ⟨ht.1.le, ht.2.le⟩))
  have hξI : ξ ∈ I := by
    exact ⟨hξ.1.le, hξ.2.le⟩
  have hξu : ξ ∈ Set.uIcc (0 : ℝ) 1 := Set.mem_uIcc_of_le hξ.1.le hξ.2.le
  have hContDiffAtξ : ContDiffAt ℝ 2 ψ ξ :=
    hψC2.contDiffAt (Icc_mem_nhds hξ.1 hξ.2)
  have hDerivg : deriv g ξ = iteratedDeriv 2 ψ ξ := by
    calc
      deriv g ξ = derivWithin g I ξ := (derivWithin_of_mem_nhds (Icc_mem_nhds hξ.1 hξ.2)).symm
      _ = iteratedDerivWithin 2 ψ I ξ := by
        simp [g, I, iteratedDerivWithin_succ]
      _ = iteratedDeriv 2 ψ ξ := iteratedDerivWithin_eq_iteratedDeriv hs hContDiffAtξ hξI
  have hDeriv0 :
      deriv ψ 0 = inner ℝ (gradient f xk) s := by
    -- Differentiate the trace at the base point.
    have hDiff0_trace : DifferentiableAt ℝ f (xk + (0 : ℝ) • s) := by
      simpa [zero_smul] using hDiff0_f
    simpa [ψ, s, zero_smul, LineSearch.profile_apply] using
      deriv_lineSearchObjective_apply f xk s 0 hDiff0_trace
  have hDeriv1 :
      deriv ψ 1 = inner ℝ (gradient f xkp1) s := by
    -- Differentiate the trace at the realized endpoint.
    have hDiff1_trace : DifferentiableAt ℝ f (xk + (1 : ℝ) • s) := by
      simpa [s, one_smul, add_sub_cancel] using hDiff1_f
    simpa [ψ, s, one_smul, add_sub_cancel, LineSearch.profile_apply] using
      deriv_lineSearchObjective_apply f xk s 1 hDiff1_trace
  have hSecondWithin :
      iteratedDerivWithin 2 ψ (Set.uIcc (0 : ℝ) 1) ξ =
        inner ℝ s ((fderiv ℝ (gradient f) (xk + ξ • s)) s) := by
    have hTraceSecond :=
      unitIntervalTraceSecondIteratedDeriv
        f xk s 1 ξ isOpen_univ h_segment_univ hC2.contDiffOn hξu
    calc
      iteratedDerivWithin 2 ψ (Set.uIcc (0 : ℝ) 1) ξ =
          iteratedDerivWithin 2
            (LineSearch.profile f xk ((1 : ℝ) • s))
            (Set.uIcc (0 : ℝ) 1) ξ := by
            simp [ψ]
      _ =
          1 ^ (2 : ℕ) *
            inner ℝ s
              ((fderiv ℝ
                  (fun z ↦ (InnerProductSpace.toDual ℝ Point).symm (fderiv ℝ f z))
                  (xk + ξ • ((1 : ℝ) • s))) s) := hTraceSecond
      _ =
          1 ^ (2 : ℕ) * inner ℝ s ((fderiv ℝ (gradient f) (xk + ξ • ((1 : ℝ) • s))) s) := by
            rw [show
              fderiv ℝ (fun z ↦ (InnerProductSpace.toDual ℝ Point).symm (fderiv ℝ f z))
                (xk + ξ • ((1 : ℝ) • s)) =
                fderiv ℝ (gradient f) (xk + ξ • ((1 : ℝ) • s)) by
                  rfl]
      _ = inner ℝ s ((fderiv ℝ (gradient f) (xk + ξ • s)) s) := by
        simp
  have hSecondEq :
      iteratedDeriv 2 ψ ξ = inner ℝ s ((fderiv ℝ (gradient f) (xk + ξ • s)) s) := by
    -- Identify the sampled second derivative with the local Hessian quadratic form on the trace.
    calc
      iteratedDeriv 2 ψ ξ = iteratedDerivWithin 2 ψ (Set.uIcc (0 : ℝ) 1) ξ := by
        symm
        simpa [I, Set.uIcc_of_le zero_le_one] using
          (iteratedDerivWithin_eq_iteratedDeriv hs hContDiffAtξ hξI)
      _ = inner ℝ s ((fderiv ℝ (gradient f) (xk + ξ • s)) s) := hSecondWithin
  have hξ_mem_combo :
      (1 - ξ) • xk + ξ • xkp1 ∈ S := by
    simpa [AffineMap.lineMap_apply_module, add_comm, add_left_comm, add_assoc] using
      hConvex.lineMap_mem hxk hxkp1 hξI
  have hξ_eq :
      xk + ξ • s = (1 - ξ) • xk + ξ • xkp1 := by
    calc
      xk + ξ • s = xk + (ξ • xkp1 + -(ξ • xk)) := by
        simp [s, sub_eq_add_neg, smul_add, smul_neg]
      _ = (xk - ξ • xk) + ξ • xkp1 := by
        abel
      _ = (1 - ξ) • xk + ξ • xkp1 := by
        congr 1
        simpa [sub_eq_add_neg] using (sub_smul (1 : ℝ) ξ xk).symm
  have hξ_mem : xk + ξ • s ∈ S := by
    -- Rewrite the traced point as the standard convex combination of the endpoints.
    rw [hξ_eq]
    exact hξ_mem_combo
  have hSecondBound : iteratedDeriv 2 ψ ξ ≤ M * ‖s‖ ^ (2 : ℕ) := by
    -- Apply the localized Hessian bound at the sampled intermediate point.
    rw [hSecondEq, ← iteratedFDeriv_diag_eq_inner_fderiv_gradient (f := f) (hC2 := hC2)]
    exact hUpperHessian (xk + ξ • s) hξ_mem s
  have hSecantEq :
      inner ℝ (gradient f xkp1 - gradient f xk) s = deriv ψ 1 - deriv ψ 0 := by
    rw [hDeriv1, hDeriv0, inner_sub_left]
  calc
    inner ℝ (gradient f xkp1 - gradient f xk) (xkp1 - xk)
        = deriv ψ 1 - deriv ψ 0 := by
          simpa [s] using hSecantEq
    _ = slope g 0 1 := by
          rw [← hDerivWithin1, ← hDerivWithin0]
          simp [g, slope_def_field]
    _ = deriv g ξ := hMVT.symm
    _ = iteratedDeriv 2 ψ ξ := hDerivg
    _ ≤ M * ‖s‖ ^ (2 : ℕ) := hSecondBound
    _ = M * ‖xkp1 - xk‖ ^ (2 : ℕ) := by
          simp [s]

/-- Helper for Chapter05 Theorem 5.7.7: on a convex set with a local Hessian upper bound, the
Wolfe step decrease is controlled by the same `-ρ * c₁ * ‖∇ f xk‖² * cos² θk` estimate as in
Lemma 5.7.6. -/
private lemma wolfeDecrease_le_negRhoMulGradientNormSqMulCosSq_onConvexSet
    (f : Point → ℝ) {S : Set Point} (hConvex : Convex ℝ S)
    (hC2 : ContDiff ℝ 2 f) {m M : ℝ} (_hm : 0 < m) (hM : 0 < M)
    (_hStrong : StrongConvexOn Set.univ m f)
    (hUpperHessian : HasHessianUpperBoundOn S f M)
    {xk xkp1 dk : Point} {αk ρ σ : ℝ}
    (hxk : xk ∈ S) (hxkp1 : xkp1 ∈ S)
    (hStep : xkp1 = xk + αk • dk)
    (hDescent : IsDescentDirectionAt f xk dk)
    (hWolfe :
      WolfePowellCondition
        (LineSearch.profile f xk dk)
        (deriv (LineSearch.profile f xk dk))
        ρ σ αk) :
    f xkp1 - f xk ≤
      -ρ * ((1 - σ) / M) * ‖gradient f xk‖ ^ (2 : ℕ) *
        Real.cos (InnerProductGeometry.angle dk (-gradient f xk)) ^ (2 : ℕ) := by
  -- Repeat the Lemma 5.7.6 decrease proof using the localized secant/Hessian estimate.
  rcases wolfePowellCondition_iff.mp hWolfe with ⟨hParams, _, hDec, _⟩
  rcases wolfePowellParameters_iff.mp hParams with ⟨hρ_pos, _, hσ_lt_one⟩
  let s : Point := xkp1 - xk
  let cosθk : ℝ := Real.cos (InnerProductGeometry.angle dk (-gradient f xk))
  have hDiff0_f : DifferentiableAt ℝ f xk := hDescent.differentiableAt
  have hDeriv0 :
      deriv (LineSearch.profile f xk dk) 0 = inner ℝ (gradient f xk) dk := by
    have hDiff0_line : DifferentiableAt ℝ f (xk + (0 : ℝ) • dk) := by
      simpa [zero_smul] using hDiff0_f
    simpa [LineSearch.profile_zero] using
      deriv_lineSearchObjective_apply f xk dk 0 hDiff0_line
  rcases wolfePowellCondition_iff.mp hWolfe with ⟨_, hαk_pos, _, hCurv⟩
  have hstep_ne : s ≠ 0 := by
    rw [show s = xkp1 - xk by rfl,
      step_displacement_eq_smul_direction (xk := xk) (xkp1 := xkp1) (dk := dk) (αk := αk) hStep]
    exact smul_ne_zero hαk_pos.ne' hDescent.direction_ne
  have hstep_norm_pos : 0 < ‖s‖ := norm_pos_iff.mpr hstep_ne
  have hDiffStep_f : DifferentiableAt ℝ f xkp1 :=
    ((hC2.of_le (by norm_num)).contDiffAt : ContDiffAt ℝ 1 f xkp1).differentiableAt (by norm_num)
  have hDerivα :
      deriv (LineSearch.profile f xk dk) αk = inner ℝ (gradient f xkp1) dk := by
    have hDiffα_line : DifferentiableAt ℝ f (xk + αk • dk) := by
      simpa [hStep] using hDiffStep_f
    simpa [hStep] using
      deriv_lineSearchObjective_apply f xk dk αk hDiffα_line
  have hCurvScaled :
      σ * inner ℝ (gradient f xk) s ≤ inner ℝ (gradient f xkp1) s := by
    have hCurv' : σ * inner ℝ (gradient f xk) dk ≤ inner ℝ (gradient f xkp1) dk := by
      simpa [hDeriv0, hDerivα] using hCurv
    have hMul := mul_le_mul_of_nonneg_left hCurv' hαk_pos.le
    simpa [s,
      step_displacement_eq_smul_direction (xk := xk) (xkp1 := xkp1) (dk := dk) (αk := αk) hStep,
      inner_smul_right, mul_assoc, mul_left_comm, mul_comm] using hMul
  have hCurvatureDiff :
      (1 - σ) * (-(inner ℝ (gradient f xk) s)) ≤
        inner ℝ (gradient f xkp1 - gradient f xk) s := by
    calc
      (1 - σ) * (-(inner ℝ (gradient f xk) s)) = (σ - 1) * inner ℝ (gradient f xk) s := by
        ring
      _ ≤ inner ℝ (gradient f xkp1) s - inner ℝ (gradient f xk) s := by
        linarith
      _ = inner ℝ (gradient f xkp1 - gradient f xk) s := by
        rw [inner_sub_left]
  have hSecant :
      inner ℝ (gradient f xkp1 - gradient f xk) s ≤ M * ‖s‖ ^ (2 : ℕ) :=
    secantInner_le_hessianUpper_mul_stepNormSq_onConvexSet
      f hConvex hC2 hUpperHessian hxk hxkp1
  have hLowerCore :
      (1 - σ) * (-(inner ℝ (gradient f xk) s)) ≤ M * ‖s‖ ^ (2 : ℕ) := by
    exact le_trans hCurvatureDiff hSecant
  have hLowerDiv :
      ((1 - σ) * (-(inner ℝ (gradient f xk) s))) / (M * ‖s‖) ≤ ‖s‖ := by
    refine (div_le_iff₀ (mul_pos hM hstep_norm_pos)).2 ?_
    nlinarith [hLowerCore]
  have hLowerRatio :
      ((1 - σ) / M) * (-(inner ℝ (gradient f xk) s) / ‖s‖) ≤ ‖s‖ := by
    calc
      ((1 - σ) / M) * (-(inner ℝ (gradient f xk) s) / ‖s‖) =
          ((1 - σ) * (-(inner ℝ (gradient f xk) s))) / (M * ‖s‖) := by
            field_simp [hM.ne', hstep_norm_pos.ne']
      _ ≤ ‖s‖ := hLowerDiv
  have hLower :
      ((1 - σ) / M) * ‖gradient f xk‖ * cosθk ≤ ‖s‖ := by
    calc
      ((1 - σ) / M) * ‖gradient f xk‖ * cosθk =
          ((1 - σ) / M) * (-(inner ℝ (gradient f xk) s) / ‖s‖) := by
            simpa [s, cosθk, mul_assoc, mul_left_comm, mul_comm] using
              congrArg (fun t : ℝ ↦ ((1 - σ) / M) * t)
                (neg_gradientInner_div_stepNorm_eq_gradientNorm_mul_cos
                  (f := f) (xk := xk) (xkp1 := xkp1) (dk := dk) (αk := αk) (ρ := ρ)
                  (σ := σ) hStep hDescent hWolfe).symm
      _ ≤ ‖s‖ := hLowerRatio
  have hDecStep :
      f xkp1 - f xk ≤ ρ * inner ℝ (gradient f xk) s := by
    have hDec' :
        f xkp1 ≤ f xk + ρ * αk * inner ℝ (gradient f xk) dk := by
      simpa [LineSearch.profile_apply, LineSearch.profile_zero, hStep, hDeriv0] using hDec
    have hStepInner :
        ρ * αk * inner ℝ (gradient f xk) dk = ρ * inner ℝ (gradient f xk) s := by
      rw [show s = xkp1 - xk by rfl,
        step_displacement_eq_smul_direction (xk := xk) (xkp1 := xkp1) (dk := dk) (αk := αk) hStep,
        inner_smul_right]
      ring
    linarith
  have hDecCos :
      f xkp1 - f xk ≤ -ρ * (‖gradient f xk‖ * ‖s‖ * cosθk) := by
    have hPair :
        inner ℝ (gradient f xk) (xkp1 - xk) =
          -(‖gradient f xk‖ * ‖xkp1 - xk‖ * cosθk) := by
      linarith
        [neg_gradientInner_step_eq_gradientNorm_mul_stepNorm_mul_cos
          (f := f) (xk := xk) (xkp1 := xkp1) (dk := dk) (αk := αk) (ρ := ρ) (σ := σ)
          hStep hDescent hWolfe]
    have hDecStep' :
        f xkp1 - f xk ≤ ρ * inner ℝ (gradient f xk) (xkp1 - xk) := by
      simpa [s] using hDecStep
    have hDecStep'' :
        f xkp1 - f xk ≤ -(ρ * (‖gradient f xk‖ * ‖xkp1 - xk‖ * cosθk)) := by
      rwa [hPair, mul_neg] at hDecStep'
    simpa [s, mul_assoc, mul_left_comm, mul_comm] using hDecStep''
  have hCosNonneg : 0 ≤ ‖gradient f xk‖ * cosθk := by
    have hRatio :=
      neg_gradientInner_div_stepNorm_eq_gradientNorm_mul_cos
        (f := f) (xk := xk) (xkp1 := xkp1) (dk := dk) (αk := αk) (ρ := ρ) (σ := σ)
        hStep hDescent hWolfe
    have hInnerNeg :
        inner ℝ (gradient f xk) s < 0 := by
      rw [show s = xkp1 - xk by rfl,
        step_displacement_eq_smul_direction (xk := xk) (xkp1 := xkp1) (dk := dk) (αk := αk) hStep,
        inner_smul_right]
      nlinarith [hDescent.inner_gradient_neg, hαk_pos]
    have hPos :
        0 < -(inner ℝ (gradient f xk) s) / ‖s‖ := by
      exact div_pos (by linarith) (norm_pos_iff.mpr hstep_ne)
    rw [← hRatio]
    linarith
  have hProduct :
      -ρ * (‖gradient f xk‖ * ‖s‖ * cosθk) ≤
        -ρ * (((1 - σ) / M) * ‖gradient f xk‖ ^ (2 : ℕ) * cosθk ^ (2 : ℕ)) := by
    have hCoeff_nonpos : -ρ * (‖gradient f xk‖ * cosθk) ≤ 0 := by
      nlinarith [hCosNonneg, hρ_pos]
    have hMul :
        (-ρ * (‖gradient f xk‖ * cosθk)) * ‖s‖ ≤
          (-ρ * (‖gradient f xk‖ * cosθk)) *
            (((1 - σ) / M) * ‖gradient f xk‖ * cosθk) := by
      exact mul_le_mul_of_nonpos_left hLower hCoeff_nonpos
    simpa [pow_two, cosθk, mul_assoc, mul_left_comm, mul_comm] using hMul
  calc
    f xkp1 - f xk ≤ -ρ * (‖gradient f xk‖ * ‖s‖ * cosθk) := hDecCos
    _ ≤ -ρ * (((1 - σ) / M) * ‖gradient f xk‖ ^ (2 : ℕ) * cosθk ^ (2 : ℕ)) := hProduct
    _ = -ρ * ((1 - σ) / M) * ‖gradient f xk‖ ^ (2 : ℕ) * cosθk ^ (2 : ℕ) := by
          ring

/-- Helper for Chapter05 Theorem 5.7.7: the Wolfe-Powell suboptimality contraction from
Lemma 5.7.6 remains valid when the Hessian upper bound is only available on a convex set
containing the realized step. -/
private lemma suboptimalityContraction_of_wolfePowell_of_strongConvex_onConvexSet
    (f : Point → ℝ) {S : Set Point} (hConvex : Convex ℝ S)
    (xStar : Point) (hC2 : ContDiff ℝ 2 f) {m M : ℝ}
    (hm : 0 < m) (hM : 0 < M)
    (hStrong : StrongConvexOn Set.univ m f)
    (hUpperHessian : HasHessianUpperBoundOn S f M)
    {xk xkp1 dk : Point} {αk ρ σ : ℝ}
    (hxk : xk ∈ S) (hxkp1 : xkp1 ∈ S)
    (hStep : xkp1 = xk + αk • dk)
    (hDescent : IsDescentDirectionAt f xk dk)
    (hWolfe :
      WolfePowellCondition
        (LineSearch.profile f xk dk)
        (deriv (LineSearch.profile f xk dk))
        ρ σ αk)
    (hMin : IsMinOn f Set.univ xStar) :
    f xkp1 - f xStar ≤
      (1 - ρ * m * ((1 - σ) / M) *
        Real.cos (InnerProductGeometry.angle dk (-gradient f xk)) ^ (2 : ℕ)) *
        (f xk - f xStar) := by
  -- Combine the localized decrease estimate with the strong-convexity gap bound.
  rcases wolfePowellCondition_iff.mp hWolfe with ⟨hParams, _, _, _⟩
  rcases wolfePowellParameters_iff.mp hParams with ⟨hρ_pos, _, hσ_lt_one⟩
  have hDiffk : DifferentiableAt ℝ f xk :=
    ((hC2.of_le (by norm_num)).contDiffAt : ContDiffAt ℝ 1 f xk).differentiableAt (by norm_num)
  have hDecrease :=
    wolfeDecrease_le_negRhoMulGradientNormSqMulCosSq_onConvexSet
      f hConvex hC2 hm hM hStrong hUpperHessian hxk hxkp1 hStep hDescent hWolfe
  have hGap :=
    sub_globalMin_le_inv_mul_norm_gradient_sq_of_strongConvex
      f m xk xStar hm hStrong hDiffk hMin
  have hGapMul :
      m * (f xk - f xStar) ≤ ‖gradient f xk‖ ^ (2 : ℕ) := by
    have hMul := mul_le_mul_of_nonneg_left hGap hm.le
    simpa [div_eq_mul_inv, hm.ne', mul_assoc, mul_left_comm, mul_comm] using hMul
  have hDecreaseGap :
      f xkp1 - f xk ≤
        -ρ * ((1 - σ) / M) * (m * (f xk - f xStar)) *
          Real.cos (InnerProductGeometry.angle dk (-gradient f xk)) ^ (2 : ℕ) := by
    have hCoeff_nonpos :
        -ρ * ((1 - σ) / M) *
            Real.cos (InnerProductGeometry.angle dk (-gradient f xk)) ^ (2 : ℕ) ≤ 0 := by
      have hσ_pos : 0 < 1 - σ := by linarith
      have hCoeff_nonneg :
          0 ≤ ρ * ((1 - σ) / M) *
            Real.cos (InnerProductGeometry.angle dk (-gradient f xk)) ^ (2 : ℕ) := by
        positivity
      nlinarith
    have hScaled :
        (-ρ * ((1 - σ) / M) *
            Real.cos (InnerProductGeometry.angle dk (-gradient f xk)) ^ (2 : ℕ)) *
            ‖gradient f xk‖ ^ (2 : ℕ) ≤
          (-ρ * ((1 - σ) / M) *
              Real.cos (InnerProductGeometry.angle dk (-gradient f xk)) ^ (2 : ℕ)) *
            (m * (f xk - f xStar)) := by
      exact mul_le_mul_of_nonpos_left hGapMul hCoeff_nonpos
    have hScaled' :
        -ρ * ((1 - σ) / M) * ‖gradient f xk‖ ^ (2 : ℕ) *
            Real.cos (InnerProductGeometry.angle dk (-gradient f xk)) ^ (2 : ℕ) ≤
          -ρ * ((1 - σ) / M) * (m * (f xk - f xStar)) *
            Real.cos (InnerProductGeometry.angle dk (-gradient f xk)) ^ (2 : ℕ) := by
      simpa [mul_assoc, mul_left_comm, mul_comm] using hScaled
    exact le_trans hDecrease hScaled'
  have hFinal :
      f xkp1 - f xk ≤
        -(ρ * m * ((1 - σ) / M) *
          Real.cos (InnerProductGeometry.angle dk (-gradient f xk)) ^ (2 : ℕ)) *
          (f xk - f xStar) := by
    simpa [mul_assoc, mul_left_comm, mul_comm] using hDecreaseGap
  linarith

/-- Helper for Chapter05 Theorem 5.7.7: a uniform one-step suboptimality contraction exists on
the always-active branch of the L-BFGS run. -/
theorem ExactLBFGSMethod.suboptimalityContraction
    (f : Point → ℝ) (A : ExactLBFGSMethod f) (m : ℝ) (xStar : Point)
    (hC2 : ContDiff ℝ 2 f)
    (hm : 0 < m)
    (hStrong : StrongConvexOn Set.univ m f)
    (hMin : IsMinOn f Set.univ xStar) :
    ∃ δ : ℝ, 0 ≤ δ ∧ δ < 1 ∧
      ∀ k : ℕ, f (A (k + 1)) - f xStar ≤ δ * (f (A k) - f xStar) := by
  have hConvex :
      Convex ℝ (initialSublevelSet f (A 0)) :=
    bfgs_initialSublevelSet_convex_of_strongConvex f (A 0) m hm hStrong
  have hIterates :
      ∀ k : ℕ, A k ∈ initialSublevelSet f (A 0) := by
    intro k
    exact exactLbfgs_iterates_mem_initialSublevelSet f A k
  obtain ⟨M, hM, hUpperHessian⟩ :=
    initialSublevelSet_hessianUpperBound f (A 0) m hC2 hm hStrong
  obtain ⟨cAngle, hcAngle_pos, hCosExact⟩ :=
    lbfgsCosAngleLowerBound_exactRun f A m hC2 hm hStrong
  have hCos :
      ∀ k : ℕ,
        inner ℝ (gradient f (A k)) (A.d k) < 0 ∧
          cAngle ≤ Real.cos (InnerProductGeometry.angle (A.d k) (-gradient f (A k))) := by
    intro k
    exact hCosExact k
  let raw : ℝ := 1 - A.rho * m * ((1 - A.sigma) / M) * cAngle ^ (2 : ℕ)
  let δ : ℝ := max 0 raw
  have hδ_nonneg : 0 ≤ δ := by
    dsimp [δ]
    exact le_max_left 0 raw
  have hCoeff_pos :
      0 < A.rho * m * ((1 - A.sigma) / M) * cAngle ^ (2 : ℕ) := by
    have hσ_pos : 0 < 1 - A.sigma := by
      linarith [A.wolfeParameters.sigma_lt_one]
    have hDiv_pos : 0 < (1 - A.sigma) / M := by positivity
    have hAngleSq_pos : 0 < cAngle ^ (2 : ℕ) := by
      exact pow_pos hcAngle_pos 2
    exact mul_pos (mul_pos (mul_pos A.wolfeParameters.rho_pos hm) hDiv_pos) hAngleSq_pos
  have hRaw_lt_one : raw < 1 := by
    dsimp [raw]
    linarith
  have hδ_lt_one : δ < 1 := by
    dsimp [δ]
    exact max_lt_iff.mpr ⟨zero_lt_one, hRaw_lt_one⟩
  have hGapNonneg : ∀ k : ℕ, 0 ≤ f (A k) - f xStar := by
    intro k
    exact sub_nonneg.mpr ((isMinOn_univ_iff.mp hMin) (A k))
  refine ⟨δ, hδ_nonneg, hδ_lt_one, ?_⟩
  intro k
  have hWolfeStep :
      WolfePowellCondition
        (LineSearch.profile f (A k) (A.d k))
        (deriv (LineSearch.profile f (A k) (A.d k)))
        A.rho A.sigma (A.α k) := by
    -- Reuse the exact run packaging from Theorem 5.7.4 on the current stage.
    have hDerivZero :
        deriv (LineSearch.profile f (A k) (A.d k)) 0 =
          inner ℝ (gradient f (A k)) (A.d k) := by
      have hDiff0 : DifferentiableAt ℝ f (A k + (0 : ℝ) • A.d k) := by
        simpa [zero_smul] using (A.hasGradientAt k).differentiableAt
      simpa [LineSearch.profile_zero, (A.hasGradientAt k).gradient] using
        deriv_lineSearchObjective_apply f (A k) (A.d k) 0 hDiff0
    have hDerivStep :
        deriv (LineSearch.profile f (A k) (A.d k)) (A.α k) =
          inner ℝ (gradient f (A (k + 1))) (A.d k) := by
      have hDiffStep : DifferentiableAt ℝ f (A k + A.α k • A.d k) := by
        simpa [A.update k] using (A.hasGradientAt (k + 1)).differentiableAt
      simpa [A.update k] using
        deriv_lineSearchObjective_apply f (A k) (A.d k) (A.α k) hDiffStep
    refine (wolfePowellCondition_iff).2 ?_
    refine ⟨A.wolfeParameters, A.stepSize_pos k, ?_, ?_⟩
    · -- Rewrite the sufficient-decrease field on the canonical line-search profile.
      simpa [LineSearch.profile_apply, LineSearch.profile_zero, hDerivZero,
        (A.hasGradientAt k).gradient] using A.armijo k
    · -- Rewrite the curvature inequality on the same one-dimensional profile.
      simpa [hDerivZero, hDerivStep, (A.hasGradientAt k).gradient,
        (A.hasGradientAt (k + 1)).gradient] using A.curvature k
  have hDescent : IsDescentDirectionAt f (A k) (A.d k) := by
    simpa [isDescentDirectionAt_iff] using (hCos k).1
  have hStepContraction :
      f (A (k + 1)) - f xStar ≤
        (1 - A.rho * m * ((1 - A.sigma) / M) *
          Real.cos (InnerProductGeometry.angle (A.d k) (-gradient f (A k))) ^ (2 : ℕ)) *
          (f (A k) - f xStar) := by
    exact
      suboptimalityContraction_of_wolfePowell_of_strongConvex_onConvexSet
        f hConvex xStar hC2 hm hM hStrong hUpperHessian
        (hIterates k) (hIterates (k + 1))
        (A.update k) hDescent hWolfeStep hMin
  have hFactor_le_raw :
      1 - A.rho * m * ((1 - A.sigma) / M) *
            Real.cos (InnerProductGeometry.angle (A.d k) (-gradient f (A k))) ^ (2 : ℕ) ≤ raw := by
    have hσ_pos : 0 < 1 - A.sigma := by
      linarith [A.wolfeParameters.sigma_lt_one]
    have hCoeff_nonneg : 0 ≤ A.rho * m * ((1 - A.sigma) / M) := by
      have hDiv_nonneg : 0 ≤ (1 - A.sigma) / M := by positivity
      exact mul_nonneg (mul_nonneg A.wolfeParameters.rho_pos.le hm.le) hDiv_nonneg
    have hCosSq :
        cAngle ^ (2 : ℕ) ≤
          Real.cos (InnerProductGeometry.angle (A.d k) (-gradient f (A k))) ^ (2 : ℕ) := by
      gcongr
      exact (hCos k).2
    have hScaled :
        A.rho * m * ((1 - A.sigma) / M) * cAngle ^ (2 : ℕ) ≤
          A.rho * m * ((1 - A.sigma) / M) *
            Real.cos (InnerProductGeometry.angle (A.d k) (-gradient f (A k))) ^ (2 : ℕ) := by
      exact mul_le_mul_of_nonneg_left hCosSq hCoeff_nonneg
    dsimp [raw]
    linarith
  have hFactor_le_delta :
      1 - A.rho * m * ((1 - A.sigma) / M) *
            Real.cos (InnerProductGeometry.angle (A.d k) (-gradient f (A k))) ^ (2 : ℕ) ≤ δ := by
    exact le_trans hFactor_le_raw (le_max_right 0 raw)
  have hScaled :
      (1 - A.rho * m * ((1 - A.sigma) / M) *
            Real.cos (InnerProductGeometry.angle (A.d k) (-gradient f (A k))) ^ (2 : ℕ)) *
          (f (A k) - f xStar) ≤
        δ * (f (A k) - f xStar) := by
    exact mul_le_mul_of_nonneg_right hFactor_le_delta (hGapNonneg k)
  exact le_trans hStepContraction hScaled

/-- Helper for Chapter05 Theorem 5.7.7: a stepwise contraction `gap (k+1) ≤ δ * gap k`
propagates to the geometric bound `gap k ≤ δ^k * gap 0`. -/
private lemma le_mul_pow_of_stepwise_mul_le
    {gap : ℕ → ℝ} {δ : ℝ} (hδ : 0 ≤ δ)
    (hstep : ∀ k : ℕ, gap (k + 1) ≤ δ * gap k) :
    ∀ k : ℕ, gap k ≤ δ ^ k * gap 0 := by
  intro k
  induction k with
  | zero =>
      simp
  | succ k ih =>
      calc
        gap (k + 1) ≤ δ * gap k := hstep k
        _ ≤ δ * (δ ^ k * gap 0) := by
              gcongr
        _ = δ ^ (k + 1) * gap 0 := by
              rw [pow_succ']
              ring

/-- Helper for Chapter05 Theorem 5.7.7: geometric decay of the function-value gap, together
with the strong-convexity lower gap bound, yields Chapter 1 at-least-`R`-linear convergence. -/
private lemma rAtLeastLinear_of_geometricSuboptimality
    (f : Point → ℝ) (x : ℕ → Point) (m : ℝ) (xStar : Point)
    (hm : 0 < m)
    (hGapLower :
      ∀ z : Point, (m / 2) * ‖z - xStar‖ ^ (2 : ℕ) ≤ f z - f xStar)
    (hGapContraction :
      ∃ δ : ℝ, 0 ≤ δ ∧ δ < 1 ∧
        ∀ k : ℕ, f (x (k + 1)) - f xStar ≤ δ * (f (x k) - f xStar)) :
    rAtLeastLinearConvergenceTo x xStar := by
  rcases hGapContraction with ⟨δ, hδ_nonneg, hδ_lt_one, hStep⟩
  let gap : ℕ → ℝ := fun k ↦ f (x k) - f xStar
  have hGapNonneg : ∀ k : ℕ, 0 ≤ gap k := by
    intro k
    have hLower := hGapLower (x k)
    dsimp [gap] at hLower ⊢
    have hLeft_nonneg : 0 ≤ (m / 2) * ‖x k - xStar‖ ^ (2 : ℕ) := by positivity
    linarith
  have hGeom : ∀ k : ℕ, gap k ≤ δ ^ k * gap 0 := by
    exact le_mul_pow_of_stepwise_mul_le (gap := fun k ↦ f (x k) - f xStar) hδ_nonneg hStep
  let β : ℝ := max (Real.sqrt δ) ((1 : ℝ) / 2)
  let C0 : ℝ := Real.sqrt ((2 / m) * gap 0)
  let C : ℝ := max 1 C0
  let q : ℕ → ℝ := fun k ↦ C * β ^ k
  have hβ_pos : 0 < β := by
    dsimp [β]
    exact lt_of_lt_of_le (by norm_num : 0 < (1 : ℝ) / 2) (le_max_right _ _)
  have hβ_lt_one : β < 1 := by
    have hsqrt_lt_one : Real.sqrt δ < 1 := by
      simpa using Real.sqrt_lt_sqrt hδ_nonneg hδ_lt_one
    dsimp [β]
    exact max_lt_iff.mpr ⟨hsqrt_lt_one, by norm_num⟩
  have hC_pos : 0 < C := by
    dsimp [C]
    exact lt_of_lt_of_le zero_lt_one (le_max_left 1 C0)
  have hC_nonneg : 0 ≤ C := hC_pos.le
  have hFactor0_nonneg : 0 ≤ (2 / m) * gap 0 := by
    exact mul_nonneg (by positivity) (hGapNonneg 0)
  have hC0_sq : C0 ^ (2 : ℕ) = (2 / m) * gap 0 := by
    dsimp [C0]
    simpa [pow_two] using (Real.sq_sqrt hFactor0_nonneg)
  have hFactor0_le_Csq : (2 / m) * gap 0 ≤ C ^ (2 : ℕ) := by
    have hC0_le_C : C0 ≤ C := by
      dsimp [C]
      exact le_max_right 1 C0
    have hsq : C0 ^ (2 : ℕ) ≤ C ^ (2 : ℕ) := by
      exact (sq_le_sq₀ (Real.sqrt_nonneg _) hC_nonneg).2 hC0_le_C
    rw [← hC0_sq]
    exact hsq
  have hSqrtLeBeta : Real.sqrt δ ≤ β := by
    dsimp [β]
    exact le_max_left _ _
  have hBetaPow : ∀ k : ℕ, δ ^ k ≤ β ^ (2 * k) := by
    intro k
    have hDelta_le_beta_sq : δ ≤ β ^ (2 : ℕ) := by
      calc
        δ = (Real.sqrt δ) ^ (2 : ℕ) := by
          symm
          simpa [pow_two] using (Real.sq_sqrt hδ_nonneg)
        _ ≤ β ^ (2 : ℕ) := by
          exact pow_le_pow_left₀ (Real.sqrt_nonneg δ) hSqrtLeBeta 2
    calc
      δ ^ k ≤ (β ^ (2 : ℕ)) ^ k := by
        exact pow_le_pow_left₀ hδ_nonneg hDelta_le_beta_sq k
      _ ≤ β ^ (2 * k) := by
        rw [pow_mul]
  have hMajorant : IsNonnegErrorMajorant x xStar q := by
    refine ⟨?_, ?_⟩
    · -- The geometric scalar majorant is pointwise nonnegative.
      intro k
      positivity
    · intro k
      -- Compare squared norms first, then take the nonnegative square root bound.
      have hNormSq_le_gap :
          ‖x k - xStar‖ ^ (2 : ℕ) ≤ (2 / m) * gap k := by
        have hm_half_pos : 0 < m / 2 := by positivity
        have hDiv :
            ‖x k - xStar‖ ^ (2 : ℕ) ≤ gap k / (m / 2) := by
          exact (le_div_iff₀ hm_half_pos).2 (by
            simpa [gap, mul_comm] using hGapLower (x k))
        simpa [gap, div_eq_mul_inv, hm.ne', mul_assoc, mul_left_comm, mul_comm] using hDiv
      have hNormSq_le_geom :
          ‖x k - xStar‖ ^ (2 : ℕ) ≤ ((2 / m) * gap 0) * δ ^ k := by
        have hScaled :
            (2 / m) * gap k ≤ (2 / m) * (δ ^ k * gap 0) := by
          gcongr
          exact hGeom k
        exact le_trans hNormSq_le_gap (by
          simpa [mul_assoc, mul_left_comm, mul_comm] using hScaled)
      have hNormSq_le_qsq :
          ‖x k - xStar‖ ^ (2 : ℕ) ≤ (q k) ^ (2 : ℕ) := by
        have hBoundRhs :
            ((2 / m) * gap 0) * δ ^ k ≤ C ^ (2 : ℕ) * β ^ (2 * k) := by
          have hPowScaled :
              ((2 / m) * gap 0) * δ ^ k ≤ ((2 / m) * gap 0) * β ^ (2 * k) := by
            exact mul_le_mul_of_nonneg_left (hBetaPow k) hFactor0_nonneg
          have hCoeffScaled :
              ((2 / m) * gap 0) * β ^ (2 * k) ≤ C ^ (2 : ℕ) * β ^ (2 * k) := by
            exact mul_le_mul_of_nonneg_right hFactor0_le_Csq (by positivity)
          exact le_trans hPowScaled hCoeffScaled
        have hCalc :
            ‖x k - xStar‖ ^ (2 : ℕ) ≤ C ^ (2 : ℕ) * β ^ (2 * k) := by
          exact le_trans hNormSq_le_geom hBoundRhs
        have hq_sq :
            C ^ (2 : ℕ) * β ^ (2 * k) = (q k) ^ (2 : ℕ) := by
          dsimp [q]
          rw [Nat.mul_comm, pow_mul, pow_two, pow_two]
          ring
        simpa [hq_sq] using hCalc
      have hq_nonneg : 0 ≤ q k := by
        dsimp [q]
        positivity
      exact le_of_sq_le_sq hNormSq_le_qsq hq_nonneg
  refine
    (rAtLeastLinearConvergenceTo_iff_exists_nonneg_qLinearMajorant x xStar).2
      ⟨q, hMajorant, ?_⟩
  exact scaledGeometric_hasQLinearConvergenceTo_zero hC_pos hβ_pos hβ_lt_one

/-- Theorems 5.7.4 and 5.7.7 for the full infinite iteration. The model
uses the same Wolfe conditions as Algorithm 5.7.2, without a positive
stopping threshold. The convergence hypothesis of 5.7.7 is redundant. -/
theorem ExactLBFGSMethod.convergence_of_strongConvex
    (f : Point → ℝ) (A : ExactLBFGSMethod f) (m : ℝ)
    (hC2 : ContDiff ℝ 2 f) (hm : 0 < m) (hStrong : StrongConvexOn Set.univ m f) :
    ∃ z, IsMinOn f Set.univ z ∧ (∀ y, IsMinOn f Set.univ y → y = z) ∧
      rAtLeastLinearConvergenceTo A z := by
  obtain ⟨z,hz,hu⟩ :=
    existsUniqueGlobalMinimizer_of_strongConvex f A.x0 m hC2 hm hStrong
  exact ⟨z,hz,hu,rAtLeastLinear_of_geometricSuboptimality f A m z hm
    (halfMulModulus_normSq_le_sub_globalMin_of_strongConvex f m z hC2 hStrong hz)
    (A.suboptimalityContraction f m z hC2 hm hStrong hz)⟩

/-- With Algorithm 5.7.2's positive stopping threshold the run stops in
finite time. Its final point has distance at most ε/m from the minimizer. -/
theorem LBFGSMethod.finite_stop_of_strongConvex
    (f : Point → ℝ) (A : LBFGSMethod n f) (m : ℝ)
    (hC2 : ContDiff ℝ 2 f) (hm : 0 < m) (hStrong : StrongConvexOn Set.univ m f) :
    ∃ z, IsMinOn f Set.univ z ∧ (∀ y, IsMinOn f Set.univ y → y = z) ∧
      ∃ k, A.terminatedAt k ∧ (∀ i ≥ k, A i = A k) ∧ ‖A k - z‖ ≤ A.ε / m := by
  obtain ⟨z,hz,hu⟩ :=
    existsUniqueGlobalMinimizer_of_strongConvex f A.x0 m hC2 hm hStrong
  refine ⟨z,hz,hu,?_⟩
  have hex : ∃ k, A.terminatedAt k := by
    by_contra hn
    have ha (k : ℕ) : A.ε < ‖A.g k‖ := lt_of_not_ge fun hk => hn ⟨k,hk⟩
    let R := A.toExactLBFGSMethod ha
    have hb : Bornology.IsBounded (initialSublevelSet f (R 0)) := by
      simpa [initialSublevelSet, lowerLevelSetOn] using
        boundedSublevelSet_of_strongConvex f (R 0) m hC2 hm hStrong
    have ht := exactLbfgs_gradientNorm_tendsto_zero_of_cosineLowerBound f R z
      hC2 hb hz (lbfgsCosAngleLowerBound_exactRun f R m hC2 hm hStrong)
    obtain ⟨k,hk⟩ := (ht.eventually (gt_mem_nhds A.epsilon_pos)).exists
    change ‖gradient f (A.x k)‖ < A.ε at hk
    rw [(A.hasGradientAt k).gradient] at hk
    exact (ha k).not_ge hk.le
  obtain ⟨k,hk⟩ := hex
  refine ⟨k,hk,fun i hi => lbfgs_iterate_eq_of_terminatedAt_ge A hk hi,?_⟩
  have hd := norm_sub_minimizer_le_invMul_gradientNorm_of_strongConvex f z m hC2 hm hStrong hz
  apply (hd (A.x k)).trans
  rw [(A.hasGradientAt k).gradient, one_div, div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left hk (by positivity)

/-- Chapter05 Theorem 5.7.7: let `f : ℝ^n → ℝ` be twice continuously differentiable, with
uniform strong convexity modulus `m > 0`. Assume `A` is the sequence generated by
Chapter05 Algorithm 5.7.2; `A` converges to the unique global minimizer `xStar` of `f`;
`xStar` is characterized by `IsMinOn f Set.univ xStar`, and uniqueness is the canonical
consequence of strong convexity already exposed in Chapter 5. Then the convergence rate is
at least `R`-linear, expressed by the canonical Chapter 1 owner
`rAtLeastLinearConvergenceTo A xStar`. -/
theorem lbfgs_atLeastRLinear_of_tendsto_uniqueGlobalMinimizer_of_strongConvex
    (f : Point → ℝ) (A : LBFGSMethod n f) (m : ℝ) (xStar : Point)
    (hC2 : ContDiff ℝ 2 f)
    (hm : 0 < m)
    (hStrong : StrongConvexOn Set.univ m f)
    (_hMin : IsMinOn f Set.univ xStar)
    (hTendsto : Tendsto A atTop (nhds xStar)) :
    rAtLeastLinearConvergenceTo A xStar := by
  obtain ⟨z,_,_,N,hN,hTail,_⟩ := A.finite_stop_of_strongConvex f m hC2 hm hStrong
  have he := tendsto_nhds_unique (tendsto_atTop_of_eventually_const hTail) hTendsto
  exact rAtLeastLinear_of_eventuallyConstantAt A xStar ⟨N,fun k hk => (hTail k hk).trans he⟩

end
