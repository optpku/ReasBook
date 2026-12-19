/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter03.Algorithm_3_5_extra_1
import SunYuanOptimizationTheoryMethods.Chapter03.Theorem_3_4_3
import SunYuanOptimizationTheoryMethods.Chapter03.Theorem_3_5_7
import SunYuanOptimizationTheoryMethods.Chapter03.Theorem_3_5_9.StationarySet
import SunYuanOptimizationTheoryMethods.Chapter03.Theorem_3_5_8
import Mathlib.Topology.MetricSpace.Infsep

noncomputable section

open Filter
open scoped Topology

section FiniteDimensionalNegativeCurvatureDirectionMethod

variable {n : ℕ}

-- Local declaration justification (source-local notation): source uses repeated `ℝ^n` iterates.
local notation "Point" => EuclideanSpace ℝ (Fin n)

/-- Helper for Chapter03 Theorem 3.5.9: every iterate of the extra Armijo sequence remains in the
current level set `negativeCurvatureLevelSet D f x₀`. -/
lemma extraIterates_memLevelSet
    {D : Set Point} {f : Point → ℝ} {x s d : ℕ → Point}
    {acceptedIndex : ℕ → ℕ} {x₀ : Point} {ρ γ : ℝ}
    (hAlgorithm :
      IsNegativeCurvatureDirectionMethodExtraSequenceOn D f γ ρ x₀ x s d acceptedIndex)
    (hStoppingTail :
      ∀ k,
        negativeCurvatureDirectionMethodExtraStopsAt f x k →
          ∀ t : ℕ, k ≤ t → x t = x k) :
    ∀ k, x k ∈ negativeCurvatureLevelSet D f x₀ := by
  intro k
  induction k with
  | zero =>
      -- The initial iterate is `x₀`, so it lies in its own level set.
      exact ⟨hAlgorithm.iterates_mem 0, by simp [hAlgorithm.x_zero]⟩
  | succ k hk =>
      by_cases hExists : ∃ s' d' : Point, IsDescentPairAt f (x k) s' d'
      · -- In the active branch, the accepted Armijo step does not increase the objective.
        have hContinue := hAlgorithm.continuesAt k hExists
        have hPair : IsDescentPairAt f (x k) (s k) (d k) := hContinue.1
        have hAccept := hAlgorithm.accepts_acceptedIndex k hExists
        have hNext := hAlgorithm.next_eq k hExists
        have hLeft_nonpos :
            inner ℝ (s k) (gradient f (x k)) ≤ 0 :=
          IsDescentPairAt.inner_left_nonpos hPair
        have hCurvature_nonpos :
            hessianQuadraticAt f (x k) (d k) ≤ 0 :=
          IsDescentPairAt.hessianQuadratic_nonpos hPair
        have hInnerTerm_nonpos :
            (γ ^ acceptedIndex k) * inner ℝ (s k) (gradient f (x k)) ≤ 0 := by
          exact mul_nonpos_of_nonneg_of_nonpos
            (pow_nonneg hAlgorithm.gamma_mem.1.le _)
            hLeft_nonpos
        have hCurvatureTerm_nonpos :
            (1 / 2 : ℝ) * (γ ^ (4 * acceptedIndex k)) *
                hessianQuadraticAt f (x k) (d k) ≤
              0 := by
          have hScale_nonneg :
              0 ≤ (1 / 2 : ℝ) * (γ ^ (4 * acceptedIndex k)) := by
            exact mul_nonneg (by positivity) (pow_nonneg hAlgorithm.gamma_mem.1.le _)
          exact mul_nonpos_of_nonneg_of_nonpos
            hScale_nonneg
            hCurvature_nonpos
        have hModel_nonpos :
            ρ *
                ((γ ^ acceptedIndex k) * inner ℝ (s k) (gradient f (x k)) +
                  (1 / 2 : ℝ) * (γ ^ (4 * acceptedIndex k)) *
                    hessianQuadraticAt f (x k) (d k)) ≤
              0 := by
          have hSum_nonpos :
              (γ ^ acceptedIndex k) * inner ℝ (s k) (gradient f (x k)) +
                  (1 / 2 : ℝ) * (γ ^ (4 * acceptedIndex k)) *
                    hessianQuadraticAt f (x k) (d k) ≤
                0 := by
            linarith
          exact mul_nonpos_of_nonneg_of_nonpos hAlgorithm.rho_mem.1.le hSum_nonpos
        have hDrop :
            f (x (k + 1)) ≤ f (x k) := by
          have hAccept' :
              f (x (k + 1)) - f (x k) ≤
                ρ *
                  ((γ ^ acceptedIndex k) * inner ℝ (s k) (gradient f (x k)) +
                    (1 / 2 : ℝ) * (γ ^ (4 * acceptedIndex k)) *
                      hessianQuadraticAt f (x k) (d k)) := by
            simpa [negativeCurvatureArcAccepts, hNext] using hAccept
          linarith
        exact ⟨hAlgorithm.iterates_mem (k + 1), le_trans hDrop hk.2⟩
      · -- In the stopping branch, the tail is constant, so the next iterate stays in the level set.
        have hConst : x (k + 1) = x k :=
          hStoppingTail k hExists (k + 1) (Nat.le_succ k)
        exact ⟨hAlgorithm.iterates_mem (k + 1), by simpa [hConst] using hk.2⟩

/-- Helper for Chapter03 Theorem 3.5.9: a convergent extra Armijo sequence has its limit point in
the current compact level set `negativeCurvatureLevelSet D f x₀`. -/
lemma limit_memLevelSet_of_tendsto
    {D : Set Point} {f : Point → ℝ} {x s d : ℕ → Point}
    {acceptedIndex : ℕ → ℕ} {x₀ xStar : Point} {ρ γ : ℝ}
    (hLevelSetCompact : IsCompact (negativeCurvatureLevelSet D f x₀))
    (hAlgorithm :
      IsNegativeCurvatureDirectionMethodExtraSequenceOn D f γ ρ x₀ x s d acceptedIndex)
    (hStoppingTail :
      ∀ k,
        negativeCurvatureDirectionMethodExtraStopsAt f x k →
          ∀ t : ℕ, k ≤ t → x t = x k)
    (hx : Tendsto x atTop (nhds xStar)) :
    xStar ∈ negativeCurvatureLevelSet D f x₀ := by
  have hLevelEventually :
      ∀ᶠ k in atTop, x k ∈ negativeCurvatureLevelSet D f x₀ :=
    Filter.Eventually.of_forall fun k ↦
      extraIterates_memLevelSet hAlgorithm hStoppingTail k
  -- Closedness of the compact level set keeps the sequence limit inside the level set.
  exact hLevelSetCompact.isClosed.mem_of_tendsto hx hLevelEventually

/-- Helper for Chapter03 Theorem 3.5.9: if a positive multiple of `u k ^ 2` is bounded above by a
null sequence, then `u k → 0`. -/
private theorem tendstoZeroOfMulSqLeOfTendstoZero
    {a : ℝ} (ha : 0 < a) {u v : ℕ → ℝ}
    (hbound : ∀ k, a * u k ^ 2 ≤ v k)
    (hv : Tendsto v atTop (nhds 0)) :
    Tendsto u atTop (nhds 0) := by
  -- Squeeze the squared sequence to zero before taking square roots.
  have hau_sq : Tendsto (fun k ↦ a * u k ^ 2) atTop (nhds 0) := by
    refine squeeze_zero ?_ hbound hv
    intro k
    positivity
  have hu_sq : Tendsto (fun k ↦ u k ^ 2) atTop (nhds 0) := by
    simpa [one_div, ha.ne', mul_assoc] using
      ((tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ 1 / a) atTop (nhds (1 / a))).mul hau_sq)
  have hu_abs : Tendsto (fun k ↦ |u k|) atTop (nhds 0) := by
    simpa [Real.sqrt_sq_eq_abs] using Filter.Tendsto.sqrt hu_sq
  exact (tendsto_zero_iff_abs_tendsto_zero _).2 hu_abs

/-- Helper for Chapter03 Theorem 3.5.9: each extra Armijo step is objective-nondecreasing, with
strict update logic in the active branch and a constant tail in the stopped branch. -/
lemma extraObjective_step_le
    {D : Set Point} {f : Point → ℝ} {x s d : ℕ → Point}
    {acceptedIndex : ℕ → ℕ} {x₀ : Point} {ρ γ : ℝ}
    (hAlgorithm :
      IsNegativeCurvatureDirectionMethodExtraSequenceOn D f γ ρ x₀ x s d acceptedIndex)
    (hStoppingTail :
      ∀ k,
        negativeCurvatureDirectionMethodExtraStopsAt f x k →
          ∀ t : ℕ, k ≤ t → x t = x k)
    (k : ℕ) :
    f (x (k + 1)) ≤ f (x k) := by
  by_cases hExists : ∃ s' d' : Point, IsDescentPairAt f (x k) s' d'
  · -- In the active branch, the accepted model term is nonpositive.
    have hPair : IsDescentPairAt f (x k) (s k) (d k) :=
      (hAlgorithm.continuesAt k hExists).1
    have hAccept := hAlgorithm.accepts_acceptedIndex k hExists
    have hNext := hAlgorithm.next_eq k hExists
    have hLeft_nonpos :
        inner ℝ (s k) (gradient f (x k)) ≤ 0 :=
      IsDescentPairAt.inner_left_nonpos hPair
    have hCurvature_nonpos :
        hessianQuadraticAt f (x k) (d k) ≤ 0 :=
      IsDescentPairAt.hessianQuadratic_nonpos hPair
    have hModel_nonpos :
        ρ *
            ((γ ^ acceptedIndex k) * inner ℝ (s k) (gradient f (x k)) +
              (1 / 2 : ℝ) * (γ ^ (4 * acceptedIndex k)) *
                hessianQuadraticAt f (x k) (d k)) ≤
          0 := by
      have hInnerTerm_nonpos :
          (γ ^ acceptedIndex k) * inner ℝ (s k) (gradient f (x k)) ≤ 0 := by
        exact mul_nonpos_of_nonneg_of_nonpos
          (pow_nonneg hAlgorithm.gamma_mem.1.le _)
          hLeft_nonpos
      have hCurvatureTerm_nonpos :
          (1 / 2 : ℝ) * (γ ^ (4 * acceptedIndex k)) *
              hessianQuadraticAt f (x k) (d k) ≤
            0 := by
        have hScale_nonneg :
            0 ≤ (1 / 2 : ℝ) * (γ ^ (4 * acceptedIndex k)) := by
          exact mul_nonneg (by positivity) (pow_nonneg hAlgorithm.gamma_mem.1.le _)
        exact mul_nonpos_of_nonneg_of_nonpos hScale_nonneg hCurvature_nonpos
      have hSum_nonpos :
          (γ ^ acceptedIndex k) * inner ℝ (s k) (gradient f (x k)) +
              (1 / 2 : ℝ) * (γ ^ (4 * acceptedIndex k)) *
                hessianQuadraticAt f (x k) (d k) ≤
            0 := by
        linarith
      exact mul_nonpos_of_nonneg_of_nonpos hAlgorithm.rho_mem.1.le hSum_nonpos
    have hAccept' :
        f (x (k + 1)) - f (x k) ≤
          ρ *
            ((γ ^ acceptedIndex k) * inner ℝ (s k) (gradient f (x k)) +
              (1 / 2 : ℝ) * (γ ^ (4 * acceptedIndex k)) *
                hessianQuadraticAt f (x k) (d k)) := by
      simpa [negativeCurvatureArcAccepts, hNext] using hAccept
    linarith
  · -- Once the algorithm stops, the supplied tail is constant.
    have hConst : x (k + 1) = x k :=
      hStoppingTail k hExists (k + 1) (Nat.le_succ k)
    simp [hConst]

/-- Helper for Chapter03 Theorem 3.5.9: compactness of the current level set bounds the extra
Armijo objective sequence away from `-∞`. -/
lemma extraObjective_not_tendsto_atBot
    {D : Set Point} {f : Point → ℝ} {x s d : ℕ → Point}
    {acceptedIndex : ℕ → ℕ} {x₀ : Point} {ρ γ : ℝ}
    (hC2 : ContDiffOn ℝ 2 f D)
    (hLevelSetCompact : IsCompact (negativeCurvatureLevelSet D f x₀))
    (hAlgorithm :
      IsNegativeCurvatureDirectionMethodExtraSequenceOn D f γ ρ x₀ x s d acceptedIndex)
    (hStoppingTail :
      ∀ k,
        negativeCurvatureDirectionMethodExtraStopsAt f x k →
          ∀ t : ℕ, k ≤ t → x t = x k) :
    ¬ Tendsto (fun k : ℕ ↦ f (x k)) atTop atBot := by
  have hcont_D : ContinuousOn f D := hC2.continuousOn
  have hcont_level : ContinuousOn f (negativeCurvatureLevelSet D f x₀) := by
    exact ContinuousOn.mono hcont_D fun _ hx ↦ hx.1
  rcases IsCompact.bddBelow_image hLevelSetCompact hcont_level with ⟨m, hm⟩
  intro hbot
  rw [tendsto_atTop_atBot] at hbot
  rcases hbot (m - 1) with ⟨N, hN⟩
  have hmemN :
      x N ∈ negativeCurvatureLevelSet D f x₀ :=
    extraIterates_memLevelSet hAlgorithm hStoppingTail N
  have hmN : m ≤ f (x N) := hm ⟨x N, hmemN, rfl⟩
  have hbotN : f (x N) ≤ m - 1 := hN N le_rfl
  linarith

/-- Helper for Chapter03 Theorem 3.5.9: the monotone extra Armijo objective gaps
`f (x k) - f (x (k + 1))` converge to `0`. -/
lemma objectiveGap_tendsto_zero
    {D : Set Point} {f : Point → ℝ} {x s d : ℕ → Point}
    {acceptedIndex : ℕ → ℕ} {x₀ : Point} {ρ γ : ℝ}
    (hC2 : ContDiffOn ℝ 2 f D)
    (hLevelSetCompact : IsCompact (negativeCurvatureLevelSet D f x₀))
    (hAlgorithm :
      IsNegativeCurvatureDirectionMethodExtraSequenceOn D f γ ρ x₀ x s d acceptedIndex)
    (hStoppingTail :
      ∀ k,
        negativeCurvatureDirectionMethodExtraStopsAt f x k →
          ∀ t : ℕ, k ≤ t → x t = x k) :
    Tendsto (fun k ↦ f (x k) - f (x (k + 1))) atTop (nhds 0) := by
  have hAntitone :
      Antitone (fun k : ℕ ↦ f (x k)) := by
    -- The one-step descent estimate upgrades to an antitone objective sequence.
    refine antitone_nat_of_succ_le fun k ↦ ?_
    exact extraObjective_step_le hAlgorithm hStoppingTail k
  rcases tendsto_atTop_of_antitone hAntitone with hbot | ⟨l, hl⟩
  · exact False.elim (extraObjective_not_tendsto_atBot hC2 hLevelSetCompact hAlgorithm
      hStoppingTail hbot)
  · have hl_shift : Tendsto (fun k : ℕ ↦ f (x (k + 1))) atTop (nhds l) :=
      hl.comp (tendsto_add_atTop_nat 1)
    -- Subtracting the shifted convergent tail yields the vanishing decrease gap.
    simpa using hl.sub hl_shift

/-- Helper for Chapter03 Theorem 3.5.9: the iterate displacement `x (k + 1) - x k`
converges to `0`. -/
lemma extraStep_tendsto_zero
    {D : Set Point} {f : Point → ℝ} {x s d : ℕ → Point}
    {acceptedIndex : ℕ → ℕ} {x₀ : Point} {ρ γ c₁ c₂ : ℝ}
    (hC2 : ContDiffOn ℝ 2 f D)
    (hLevelSetCompact : IsCompact (negativeCurvatureLevelSet D f x₀))
    (hAlgorithm :
      IsNegativeCurvatureDirectionMethodExtraSequenceOn D f γ ρ x₀ x s d acceptedIndex)
    (hc₁ : 0 < c₁)
    (hc₂ : 0 < c₂)
    (hDescentLowerBound :
      ∀ k,
        (∃ s' d' : Point, IsDescentPairAt f (x k) s' d') →
          c₁ * ‖s k‖ ^ 2 ≤ -inner ℝ (s k) (gradient f (x k)))
    (hCurvatureUpperBound :
      ∀ k,
        (∃ s' d' : Point, IsDescentPairAt f (x k) s' d') →
          hessianQuadraticAt f (x k) (d k) ≤ -c₂ * ‖d k‖ ^ 2)
    (hStoppingTail :
      ∀ k,
        negativeCurvatureDirectionMethodExtraStopsAt f x k →
          ∀ t : ℕ, k ≤ t → x t = x k) :
    Tendsto (fun k ↦ x (k + 1) - x k) atTop (nhds 0) := by
  classical
  let gap : ℕ → ℝ := fun k ↦ f (x k) - f (x (k + 1))
  have hGapTendsto : Tendsto gap atTop (nhds 0) :=
    objectiveGap_tendsto_zero hC2 hLevelSetCompact hAlgorithm hStoppingTail
  let α : ℕ → ℝ := fun k ↦ γ ^ acceptedIndex k
  let linearStep : ℕ → Point := fun k ↦
    if hActive : ∃ s' d' : Point, IsDescentPairAt f (x k) s' d'
    then α k • s k
    else 0
  let quadraticStep : ℕ → Point := fun k ↦
    if hActive : ∃ s' d' : Point, IsDescentPairAt f (x k) s' d'
    then (α k) ^ (2 : ℕ) • d k
    else 0
  have hGapNonneg : ∀ k, 0 ≤ gap k := by
    intro k
    exact sub_nonneg.mpr (extraObjective_step_le hAlgorithm hStoppingTail k)
  have hLinearBound :
      ∀ k, (ρ * c₁) * ‖linearStep k‖ ^ 2 ≤ gap k := by
    intro k
    by_cases hActive : ∃ s' d' : Point, IsDescentPairAt f (x k) s' d'
    · -- In the active branch, the accepted decrease controls the linear step.
      have hAccept := hAlgorithm.accepts_acceptedIndex k hActive
      have hNext := hAlgorithm.next_eq k hActive
      have hDescent := hDescentLowerBound k hActive
      have hCurvature := hCurvatureUpperBound k hActive
      have hα_nonneg : 0 ≤ α k := by
        exact pow_nonneg hAlgorithm.gamma_mem.1.le _
      have hα_le_one : α k ≤ 1 := by
        simpa [α] using
          (pow_le_one₀ hAlgorithm.gamma_mem.1.le hAlgorithm.gamma_mem.2.le :
            γ ^ acceptedIndex k ≤ 1)
      have hGapLower :
          ρ * (c₁ * α k * ‖s k‖ ^ 2 + (c₂ / 2) * (α k) ^ 4 * ‖d k‖ ^ 2) ≤ gap k := by
        have hPow4 :
            γ ^ (4 * acceptedIndex k) = (α k) ^ 4 := by
          rw [Nat.mul_comm, pow_mul]
        have hAccept' :
            f (x (k + 1)) - f (x k) ≤
              ρ *
                ((α k) * inner ℝ (s k) (gradient f (x k)) +
                  (1 / 2 : ℝ) * (α k) ^ 4 * hessianQuadraticAt f (x k) (d k)) := by
          simpa [gap, α, negativeCurvatureArcAccepts, hNext, hPow4] using hAccept
        have hInnerScaled :
            c₁ * α k * ‖s k‖ ^ 2 ≤
              -(α k * inner ℝ (s k) (gradient f (x k))) := by
          nlinarith [hDescent, hα_nonneg]
        have hCurvatureScaled :
            (c₂ / 2) * (α k) ^ 4 * ‖d k‖ ^ 2 ≤
              -((1 / 2 : ℝ) * (α k) ^ 4 * hessianQuadraticAt f (x k) (d k)) := by
          nlinarith [hCurvature, hc₂, sq_nonneg ((α k) ^ 2)]
        have hModelLower :
            c₁ * α k * ‖s k‖ ^ 2 + (c₂ / 2) * (α k) ^ 4 * ‖d k‖ ^ 2 ≤
              -((α k) * inner ℝ (s k) (gradient f (x k)) +
                (1 / 2 : ℝ) * (α k) ^ 4 * hessianQuadraticAt f (x k) (d k)) := by
          nlinarith [hInnerScaled, hCurvatureScaled]
        have hModelLowerScaled :
            ρ * (c₁ * α k * ‖s k‖ ^ 2 + (c₂ / 2) * (α k) ^ 4 * ‖d k‖ ^ 2) ≤
              -ρ *
                ((α k) * inner ℝ (s k) (gradient f (x k)) +
                  (1 / 2 : ℝ) * (α k) ^ 4 * hessianQuadraticAt f (x k) (d k)) := by
          nlinarith [hModelLower, hAlgorithm.rho_mem.1]
        nlinarith [hAccept', hModelLowerScaled]
      have hLinearSqLe :
          ρ * c₁ * (α k * ‖s k‖) ^ 2 ≤
            ρ * (c₁ * α k * ‖s k‖ ^ 2 + (c₂ / 2) * (α k) ^ 4 * ‖d k‖ ^ 2) := by
        have hFirst :
            ρ * c₁ * (α k * ‖s k‖) ^ 2 ≤ ρ * (c₁ * α k * ‖s k‖ ^ 2) := by
          have hAlphaSq_le_alpha : (α k) ^ 2 ≤ α k := by
            nlinarith [hα_nonneg, hα_le_one]
          have hNormSq_nonneg : 0 ≤ ‖s k‖ ^ 2 := sq_nonneg ‖s k‖
          have hMul :
              (α k) ^ 2 * ‖s k‖ ^ 2 ≤ α k * ‖s k‖ ^ 2 :=
            mul_le_mul_of_nonneg_right hAlphaSq_le_alpha hNormSq_nonneg
          have hPowEq : (α k * ‖s k‖) ^ 2 = (α k) ^ 2 * ‖s k‖ ^ 2 := by ring
          have hCoeffNonneg : 0 ≤ ρ * c₁ := by
            exact mul_nonneg hAlgorithm.rho_mem.1.le hc₁.le
          rw [hPowEq]
          simpa [mul_assoc, mul_left_comm, mul_comm] using
            mul_le_mul_of_nonneg_left hMul hCoeffNonneg
        have hExtraNonneg :
            0 ≤ ρ * ((c₂ / 2) * (α k) ^ 4 * ‖d k‖ ^ 2) := by
          have hAlphaPow_nonneg : 0 ≤ (α k) ^ 4 := by positivity
          have hNormSq_nonneg : 0 ≤ ‖d k‖ ^ 2 := sq_nonneg ‖d k‖
          have hCoeff_nonneg : 0 ≤ (c₂ / 2) * (α k) ^ 4 := by
            exact mul_nonneg (by positivity) hAlphaPow_nonneg
          have hInner_nonneg : 0 ≤ (c₂ / 2) * (α k) ^ 4 * ‖d k‖ ^ 2 := by
            exact mul_nonneg hCoeff_nonneg hNormSq_nonneg
          exact mul_nonneg hAlgorithm.rho_mem.1.le
            hInner_nonneg
        have hSecond :
            ρ * (c₁ * α k * ‖s k‖ ^ 2) ≤
              ρ * (c₁ * α k * ‖s k‖ ^ 2 + (c₂ / 2) * (α k) ^ 4 * ‖d k‖ ^ 2) := by
          nlinarith
        exact le_trans hFirst hSecond
      have hLinearStepEq : linearStep k = α k • s k := by
        dsimp [linearStep]
        exact if_pos hActive
      rw [hLinearStepEq, norm_smul, Real.norm_of_nonneg hα_nonneg]
      exact le_trans hLinearSqLe hGapLower
    · -- In the stopped branch, the linear part is zero.
      simpa [gap, linearStep, hActive] using
        (sub_nonneg.mpr (extraObjective_step_le hAlgorithm hStoppingTail k))
  have hQuadraticBound :
      ∀ k, (ρ * (c₂ / 2)) * ‖quadraticStep k‖ ^ 2 ≤ gap k := by
    intro k
    by_cases hActive : ∃ s' d' : Point, IsDescentPairAt f (x k) s' d'
    · -- The same accepted decrease controls the quadratic step exactly at fourth order.
      have hAccept := hAlgorithm.accepts_acceptedIndex k hActive
      have hNext := hAlgorithm.next_eq k hActive
      have hDescent := hDescentLowerBound k hActive
      have hCurvature := hCurvatureUpperBound k hActive
      have hα_nonneg : 0 ≤ α k := by
        exact pow_nonneg hAlgorithm.gamma_mem.1.le _
      have hGapLower :
          ρ * (c₁ * α k * ‖s k‖ ^ 2 + (c₂ / 2) * (α k) ^ 4 * ‖d k‖ ^ 2) ≤ gap k := by
        have hPow4 :
            γ ^ (4 * acceptedIndex k) = (α k) ^ 4 := by
          rw [Nat.mul_comm, pow_mul]
        have hAccept' :
            f (x (k + 1)) - f (x k) ≤
              ρ *
                ((α k) * inner ℝ (s k) (gradient f (x k)) +
                  (1 / 2 : ℝ) * (α k) ^ 4 * hessianQuadraticAt f (x k) (d k)) := by
          simpa [gap, α, negativeCurvatureArcAccepts, hNext, hPow4] using hAccept
        have hInnerScaled :
            c₁ * α k * ‖s k‖ ^ 2 ≤
              -(α k * inner ℝ (s k) (gradient f (x k))) := by
          nlinarith [hDescent, hα_nonneg]
        have hCurvatureScaled :
            (c₂ / 2) * (α k) ^ 4 * ‖d k‖ ^ 2 ≤
              -((1 / 2 : ℝ) * (α k) ^ 4 * hessianQuadraticAt f (x k) (d k)) := by
          nlinarith [hCurvature, hc₂, sq_nonneg ((α k) ^ 2)]
        have hModelLower :
            c₁ * α k * ‖s k‖ ^ 2 + (c₂ / 2) * (α k) ^ 4 * ‖d k‖ ^ 2 ≤
              -((α k) * inner ℝ (s k) (gradient f (x k)) +
                (1 / 2 : ℝ) * (α k) ^ 4 * hessianQuadraticAt f (x k) (d k)) := by
          nlinarith [hInnerScaled, hCurvatureScaled]
        have hModelLowerScaled :
            ρ * (c₁ * α k * ‖s k‖ ^ 2 + (c₂ / 2) * (α k) ^ 4 * ‖d k‖ ^ 2) ≤
              -ρ *
                ((α k) * inner ℝ (s k) (gradient f (x k)) +
                  (1 / 2 : ℝ) * (α k) ^ 4 * hessianQuadraticAt f (x k) (d k)) := by
          nlinarith [hModelLower, hAlgorithm.rho_mem.1]
        nlinarith [hAccept', hModelLowerScaled]
      have hα2_nonneg : 0 ≤ α k ^ 2 := sq_nonneg (α k)
      have hQuadraticSqLe :
          ρ * (c₂ / 2) * (α k ^ 2 * ‖d k‖) ^ 2 ≤
            ρ * (c₁ * α k * ‖s k‖ ^ 2 + (c₂ / 2) * (α k) ^ 4 * ‖d k‖ ^ 2) := by
        have hEq :
            ρ * (c₂ / 2) * (α k ^ 2 * ‖d k‖) ^ 2 =
              ρ * ((c₂ / 2) * (α k) ^ 4 * ‖d k‖ ^ 2) := by
          nlinarith
        have hFirstNonneg :
            0 ≤ ρ * (c₁ * α k * ‖s k‖ ^ 2) := by
          have hCoeff_nonneg : 0 ≤ c₁ * α k := by
            exact mul_nonneg hc₁.le hα_nonneg
          have hInner_nonneg : 0 ≤ c₁ * α k * ‖s k‖ ^ 2 := by
            exact mul_nonneg hCoeff_nonneg (sq_nonneg ‖s k‖)
          exact mul_nonneg hAlgorithm.rho_mem.1.le
            hInner_nonneg
        rw [hEq]
        nlinarith
      have hQuadraticStepEq : quadraticStep k = α k ^ (2 : ℕ) • d k := by
        dsimp [quadraticStep]
        exact if_pos hActive
      rw [hQuadraticStepEq, norm_smul, Real.norm_of_nonneg hα2_nonneg]
      exact le_trans hQuadraticSqLe hGapLower
    · -- In the stopped branch, the quadratic part is also zero.
      simpa [gap, quadraticStep, hActive] using
        (sub_nonneg.mpr (extraObjective_step_le hAlgorithm hStoppingTail k))
  have hLinearNorm :
      Tendsto (fun k ↦ ‖linearStep k‖) atTop (nhds 0) :=
    tendstoZeroOfMulSqLeOfTendstoZero
      (a := ρ * c₁)
      (u := fun k ↦ ‖linearStep k‖)
      (v := gap)
      (mul_pos hAlgorithm.rho_mem.1 hc₁)
      hLinearBound
      hGapTendsto
  have hQuadraticNorm :
      Tendsto (fun k ↦ ‖quadraticStep k‖) atTop (nhds 0) :=
    tendstoZeroOfMulSqLeOfTendstoZero
      (a := ρ * (c₂ / 2))
      (u := fun k ↦ ‖quadraticStep k‖)
      (v := gap)
      (mul_pos hAlgorithm.rho_mem.1 (by positivity))
      hQuadraticBound
      hGapTendsto
  have hLinearTendsto : Tendsto linearStep atTop (nhds 0) :=
    tendsto_zero_iff_norm_tendsto_zero.2 hLinearNorm
  have hQuadraticTendsto : Tendsto quadraticStep atTop (nhds 0) :=
    tendsto_zero_iff_norm_tendsto_zero.2 hQuadraticNorm
  have hStepDecomp :
      (fun k ↦ x (k + 1) - x k) = fun k ↦ linearStep k + quadraticStep k := by
    funext k
    by_cases hActive : ∃ s' d' : Point, IsDescentPairAt f (x k) s' d'
    · -- On active steps, expand the accepted trial-point update once.
      have hNext := hAlgorithm.next_eq k hActive
      calc
        x (k + 1) - x k =
            α k • s k + (α k) ^ (2 : ℕ) • d k := by
              rw [hNext, negativeCurvatureArcTrialPoint]
              simp [α]
              abel_nf
        _ = linearStep k + quadraticStep k := by
              simp [linearStep, quadraticStep, hActive]
    · -- On stopped steps, the tail constancy makes the iterate displacement zero.
      have hConst : x (k + 1) = x k :=
        hStoppingTail k hActive (k + 1) (Nat.le_succ k)
      simp [linearStep, quadraticStep, hActive, hConst]
  have hSumTendsto :
      Tendsto (fun k ↦ linearStep k + quadraticStep k) atTop (nhds 0) :=
    by simpa using hLinearTendsto.add hQuadraticTendsto
  simpa [hStepDecomp] using hSumTendsto

/-- Helper for Chapter03 Theorem 3.5.9: at a limit point in `D`, a positive-semidefinite Hessian
predicate on `hessianAt f xStar` yields matrix positive semidefiniteness for `hessianMatrixAt`.
-/
private lemma hessianMatrix_posSemidef_of_hasPositiveSemidefiniteHessianAt
    {D : Set Point} {f : Point → ℝ} {xStar : Point}
    (hD : IsOpen D)
    (hC2 : ContDiffOn ℝ 2 f D)
    (hxStar_mem : xStar ∈ D)
    (hpsd : HasPositiveSemidefiniteHessianAt f xStar) :
    (hessianMatrixAt f xStar).PosSemidef := by
  have hC2xStar : ContDiffAt ℝ 2 f xStar :=
    hC2.contDiffAt (hD.mem_nhds hxStar_mem)
  have hSymm :
      ((hessianAt f xStar).toLinearMap).IsSymmetric :=
    NegativeCurvature.hessianAt_toLinearMap_isSymmetric_of_contDiffAt
      (f := f) (z := xStar) hC2xStar
  have hToLin :
      Matrix.toEuclideanLin (hessianMatrixAt f xStar) =
        (hessianAt f xStar).toLinearMap := by
    ext z
    rw [← Matrix.coe_toEuclideanCLM_eq_toEuclideanLin]
    simp
  have hMatrixSymm :
      (Matrix.toEuclideanLin (hessianMatrixAt f xStar)).IsSymmetric := by
    rw [hToLin]
    exact hSymm
  have hMatrixHermitian : (hessianMatrixAt f xStar).IsHermitian :=
    (Matrix.isSymmetric_toEuclideanLin_iff (A := hessianMatrixAt f xStar)).mp hMatrixSymm
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hMatrixHermitian ?_
  intro u
  let y : Point := WithLp.toLp 2 u
  have hQuadratic_nonneg : 0 ≤ hessianQuadraticAt f xStar y := hpsd.2 y
  have hQuadratic_eq :
      hessianQuadraticAt f xStar y =
        inner ℝ ((Matrix.toEuclideanLin (hessianMatrixAt f xStar)) y) y := by
    -- Move the quadratic form to the matrix-side Euclidean operator and use symmetry once.
    calc
      hessianQuadraticAt f xStar y = inner ℝ y ((hessianAt f xStar) y) := rfl
      _ = inner ℝ (((hessianAt f xStar).toLinearMap) y) y := by
        exact (hSymm y y).symm
      _ = inner ℝ ((Matrix.toEuclideanLin (hessianMatrixAt f xStar)) y) y := by
        rw [hToLin]
  have hInner_nonneg :
      0 ≤ inner ℝ ((Matrix.toEuclideanLin (hessianMatrixAt f xStar)) y) y := by
    simpa [hQuadratic_eq] using hQuadratic_nonneg
  have hInner_eq :
      inner ℝ ((Matrix.toEuclideanLin (hessianMatrixAt f xStar)) y) y =
        star u ⬝ᵥ (hessianMatrixAt f xStar).mulVec u := by
    simpa [y] using
      (toEuclideanLin_inner_eq_dotProduct_mulVec
        (A := hessianMatrixAt f xStar) (x := star u))
  simpa [hInner_eq] using hInner_nonneg

/-- Helper for Chapter03 Theorem 3.5.9: the `C²` hypothesis differentiates `gradient f`
at every iterate produced by the extra Armijo algorithm. -/
private lemma differentiableAt_gradient_iterate
    {D : Set Point} {f : Point → ℝ} {x s d : ℕ → Point}
    {acceptedIndex : ℕ → ℕ} {x₀ : Point} {ρ γ : ℝ}
    (hD : IsOpen D)
    (hC2 : ContDiffOn ℝ 2 f D)
    (hAlgorithm :
      IsNegativeCurvatureDirectionMethodExtraSequenceOn D f γ ρ x₀ x s d acceptedIndex)
    (k : ℕ) :
    DifferentiableAt ℝ (gradient f) (x k) := by
  have hC2At : ContDiffAt ℝ 2 f (x k) :=
    hC2.contDiffAt (hD.mem_nhds (hAlgorithm.iterates_mem k))
  have hGradC1 : ContDiffAt ℝ 1 (gradient f) (x k) := by
    -- Rewrite `gradient` through `fderiv` and differentiate the `C²` map once.
    change ContDiffAt ℝ 1
      (((InnerProductSpace.toDual ℝ Point).symm) ∘ (fderiv ℝ f))
      (x k)
    exact
      (LinearIsometryEquiv.contDiff
        ((InnerProductSpace.toDual ℝ Point).symm)).contDiffAt.comp
        (x k) hC2At.fderiv_right_succ
  exact hGradC1.differentiableAt_one

/-- Helper for Chapter03 Theorem 3.5.9: once the extra Armijo algorithm stops at `k`,
the prescribed tail constancy forces the whole iterate sequence to converge to `x k`. -/
private lemma tendsto_of_stoppingIndex
    {f : Point → ℝ} {x : ℕ → Point}
    (hStoppingTail :
      ∀ k,
        negativeCurvatureDirectionMethodExtraStopsAt f x k →
          ∀ t : ℕ, k ≤ t → x t = x k)
    {k : ℕ}
    (hkStop : negativeCurvatureDirectionMethodExtraStopsAt f x k) :
    Tendsto x atTop (nhds (x k)) := by
  have hEventuallyEq : x =ᶠ[atTop] fun _ : ℕ ↦ x k := by
    exact Filter.eventually_atTop.2 ⟨k, fun t ht ↦ hStoppingTail k hkStop t ht⟩
  -- Replace the tail by the constant sequence at the stopping iterate.
  exact Tendsto.congr' hEventuallyEq.symm tendsto_const_nhds

/-- Helper for Chapter03 Theorem 3.5.9: a stopping iterate is stationary because the stopping
criterion is exactly `gradient f (x k) = 0` together with Hessian positive semidefiniteness. -/
private lemma isStationaryPoint_of_stoppingIndex
    {D : Set Point} {f : Point → ℝ} {x s d : ℕ → Point}
    {acceptedIndex : ℕ → ℕ} {x₀ : Point} {ρ γ : ℝ}
    (hD : IsOpen D)
    (hC2 : ContDiffOn ℝ 2 f D)
    (hAlgorithm :
      IsNegativeCurvatureDirectionMethodExtraSequenceOn D f γ ρ x₀ x s d acceptedIndex)
    {k : ℕ}
    (hkStop : negativeCurvatureDirectionMethodExtraStopsAt f x k) :
    IsStationaryPoint f (x k) := by
  have hDiffGrad :
      DifferentiableAt ℝ (gradient f) (x k) :=
    differentiableAt_gradient_iterate hD hC2 hAlgorithm k
  have hStopChar :
      gradient f (x k) = 0 ∧ HasPositiveSemidefiniteHessianAt f (x k) :=
    (negativeCurvatureDirectionMethodExtraStopsAt_iff f x k hDiffGrad).1 hkStop
  have hDiff :
      DifferentiableAt ℝ f (x k) := by
    -- The iterate lies in the open `C²` domain, so `f` is differentiable there.
    exact
      ((show ContDiffOn ℝ 1 f D from hC2.of_le (by norm_num)).contDiffAt
        (hD.mem_nhds (hAlgorithm.iterates_mem k))).differentiableAt_one
  rw [isStationaryPoint_iff]
  exact ⟨hStopChar.1, hDiff⟩

/-- Helper for Chapter03 Theorem 3.5.9: the stopping criterion also records Hessian positive
semidefiniteness at the stopping iterate. -/
private lemma hasPositiveSemidefiniteHessianAt_of_stoppingIndex
    {D : Set Point} {f : Point → ℝ} {x s d : ℕ → Point}
    {acceptedIndex : ℕ → ℕ} {x₀ : Point} {ρ γ : ℝ}
    (hD : IsOpen D)
    (hC2 : ContDiffOn ℝ 2 f D)
    (hAlgorithm :
      IsNegativeCurvatureDirectionMethodExtraSequenceOn D f γ ρ x₀ x s d acceptedIndex)
    {k : ℕ}
    (hkStop : negativeCurvatureDirectionMethodExtraStopsAt f x k) :
    HasPositiveSemidefiniteHessianAt f (x k) := by
  have hDiffGrad :
      DifferentiableAt ℝ (gradient f) (x k) :=
    differentiableAt_gradient_iterate hD hC2 hAlgorithm k
  exact (negativeCurvatureDirectionMethodExtraStopsAt_iff f x k hDiffGrad).1 hkStop |>.2

/-- Helper for Chapter03 Theorem 3.5.9: if the extra Armijo method never stops, then every
iterate lies on the active branch and therefore admits a descent pair. -/
private lemma activeBranch_of_noStop
    {f : Point → ℝ} {x : ℕ → Point}
    (hNoStop : ¬ ∃ k, negativeCurvatureDirectionMethodExtraStopsAt f x k) :
    ∀ k, ∃ s' d' : Point, IsDescentPairAt f (x k) s' d' := by
  intro k
  -- Excluding every stopping index forces the existential descent-pair branch at each iterate.
  by_contra hk
  exact hNoStop ⟨k, hk⟩

/-- Helper for Chapter03 Theorem 3.5.9: on the genuinely nonterminating extra Armijo branch, the
accepted scales `γ ^ acceptedIndex k` must converge to `0`. -/
private lemma acceptedScale_tendsto_zero_of_noStop
    {D : Set Point} {f : Point → ℝ} {x s d : ℕ → Point}
    {acceptedIndex : ℕ → ℕ} {x₀ : Point} {ρ γ c₂ : ℝ}
    (hC2 : ContDiffOn ℝ 2 f D)
    (hLevelSetCompact : IsCompact (negativeCurvatureLevelSet D f x₀))
    (hAlgorithm :
      IsNegativeCurvatureDirectionMethodExtraSequenceOn D f γ ρ x₀ x s d acceptedIndex)
    (hc₂ : 0 < c₂)
    (hDirectionUnit :
      ∀ k,
        (∃ s' d' : Point, IsDescentPairAt f (x k) s' d') →
          ‖d k‖ = 1)
    (hCurvatureUpperBound :
      ∀ k,
        (∃ s' d' : Point, IsDescentPairAt f (x k) s' d') →
          hessianQuadraticAt f (x k) (d k) ≤ -c₂ * ‖d k‖ ^ 2)
    (hStoppingTail :
      ∀ k,
        negativeCurvatureDirectionMethodExtraStopsAt f x k →
          ∀ t : ℕ, k ≤ t → x t = x k)
    (hNoStop : ¬ ∃ k, negativeCurvatureDirectionMethodExtraStopsAt f x k) :
    Tendsto (fun k ↦ γ ^ acceptedIndex k) atTop (nhds 0) := by
  let gap : ℕ → ℝ := fun k ↦ f (x k) - f (x (k + 1))
  let α : ℕ → ℝ := fun k ↦ γ ^ acceptedIndex k
  have hGapTendsto : Tendsto gap atTop (nhds 0) :=
    objectiveGap_tendsto_zero hC2 hLevelSetCompact hAlgorithm hStoppingTail
  have hActive : ∀ k, ∃ s' d' : Point, IsDescentPairAt f (x k) s' d' :=
    activeBranch_of_noStop hNoStop
  have hBound :
      ∀ k, (ρ * (c₂ / 2)) * ((α k) ^ 2) ^ 2 ≤ gap k := by
    intro k
    have hkActive := hActive k
    have hPair : IsDescentPairAt f (x k) (s k) (d k) :=
      (hAlgorithm.continuesAt k hkActive).1
    have hAccept := hAlgorithm.accepts_acceptedIndex k hkActive
    have hNext := hAlgorithm.next_eq k hkActive
    have hCurvature : hessianQuadraticAt f (x k) (d k) ≤ -c₂ := by
      -- The unit-length least-eigenvalue direction turns the curvature bound into a scalar one.
      simpa [hDirectionUnit k hkActive] using hCurvatureUpperBound k hkActive
    have hInner_nonpos :
        inner ℝ (s k) (gradient f (x k)) ≤ 0 :=
      IsDescentPairAt.inner_left_nonpos hPair
    have hPow4 :
        γ ^ (4 * acceptedIndex k) = (α k) ^ 4 := by
      rw [Nat.mul_comm, pow_mul]
    have hAccept' :
        f (x (k + 1)) - f (x k) ≤
          ρ *
            ((α k) * inner ℝ (s k) (gradient f (x k)) +
              (1 / 2 : ℝ) * (α k) ^ 4 * hessianQuadraticAt f (x k) (d k)) := by
      simpa [α, negativeCurvatureArcAccepts, hNext, hPow4] using hAccept
    have hAlpha_nonneg : 0 ≤ α k := by
      exact pow_nonneg hAlgorithm.gamma_mem.1.le _
    have hGapLower :
        ρ * (c₂ / 2) * (α k) ^ 4 ≤ gap k := by
      have hInnerScaled :
          0 ≤ -(α k * inner ℝ (s k) (gradient f (x k))) := by
        nlinarith [hInner_nonpos, hAlpha_nonneg]
      have hCurvatureScaled :
          (c₂ / 2) * (α k) ^ 4 ≤
            -((1 / 2 : ℝ) * (α k) ^ 4 * hessianQuadraticAt f (x k) (d k)) := by
        nlinarith [hCurvature, hc₂, sq_nonneg ((α k) ^ 2)]
      have hModelLower :
          (c₂ / 2) * (α k) ^ 4 ≤
            -((α k) * inner ℝ (s k) (gradient f (x k)) +
              (1 / 2 : ℝ) * (α k) ^ 4 * hessianQuadraticAt f (x k) (d k)) := by
        nlinarith [hInnerScaled, hCurvatureScaled]
      have hModelLowerScaled :
          ρ * ((c₂ / 2) * (α k) ^ 4) ≤
            -ρ *
              ((α k) * inner ℝ (s k) (gradient f (x k)) +
                (1 / 2 : ℝ) * (α k) ^ 4 * hessianQuadraticAt f (x k) (d k)) := by
        nlinarith [hModelLower, hAlgorithm.rho_mem.1]
      -- The accepted objective drop dominates the fourth-order negative-curvature contribution.
      nlinarith [hAccept', hModelLowerScaled]
    have hPowEq : ((α k) ^ 2) ^ 2 = (α k) ^ 4 := by
      ring
    simpa [gap, hPowEq] using hGapLower
  have hAlphaSq :
      Tendsto (fun k ↦ (α k) ^ 2) atTop (nhds 0) :=
    tendstoZeroOfMulSqLeOfTendstoZero
      (a := ρ * (c₂ / 2))
      (u := fun k ↦ (α k) ^ 2)
      (v := gap)
      (mul_pos hAlgorithm.rho_mem.1 (by positivity))
      hBound
      hGapTendsto
  have hAlphaAbs :
      Tendsto (fun k ↦ |α k|) atTop (nhds 0) := by
    -- Taking square roots converts convergence of the squared scales to convergence of the scales.
    simpa [Real.sqrt_sq_eq_abs] using Filter.Tendsto.sqrt hAlphaSq
  exact (tendsto_zero_iff_abs_tendsto_zero _).2 hAlphaAbs

/-- Helper for Chapter03 Theorem 3.5.9: once a subsequence of accepted scales tends to `0`, the
corresponding accepted exponents are eventually positive, so the previous rejected scale is
defined on a tail. -/
private lemma acceptedIndexSubseq_eventually_pos_of_scale_tendsto_zero
    {acceptedIndex : ℕ → ℕ} {γ : ℝ}
    {φ : ℕ → ℕ}
    (hScale :
      Tendsto (fun k ↦ γ ^ acceptedIndex (φ k)) atTop (nhds 0)) :
    ∀ᶠ k in atTop, 0 < acceptedIndex (φ k) := by
  have hEventuallyLtOne :
      ∀ᶠ k in atTop, γ ^ acceptedIndex (φ k) < 1 := by
    exact hScale.eventually (Iio_mem_nhds zero_lt_one)
  -- If an accepted exponent were `0`, the corresponding scale would still be `1`.
  refine hEventuallyLtOne.mono ?_
  intro k hk
  by_contra hkPos
  have hkZero : acceptedIndex (φ k) = 0 := Nat.eq_zero_of_not_pos hkPos
  have hScaleEqOne : γ ^ acceptedIndex (φ k) = 1 := by
    simp [hkZero]
  exact not_lt_of_ge (by simp [hScaleEqOne]) hk

/-- Helper for Chapter03 Theorem 3.5.9: along a tail where the accepted exponent is positive, the
previous rejected scale `γ^(m_k - 1)` is just `γ⁻¹` times the accepted scale `γ^m_k`, so it also
tends to `0`. -/
private lemma previousRejectedScale_tendsto_zero_of_scale_tendsto_zero
    {acceptedIndex : ℕ → ℕ} {γ : ℝ}
    {φ : ℕ → ℕ}
    (hγ : γ ∈ Set.Ioo (0 : ℝ) 1)
    (hScale :
      Tendsto (fun k ↦ γ ^ acceptedIndex (φ k)) atTop (nhds 0))
    (hPos :
      ∀ᶠ k in atTop, 0 < acceptedIndex (φ k)) :
    Tendsto (fun k ↦ γ ^ (acceptedIndex (φ k) - 1)) atTop (nhds 0) := by
  have hEventuallyEq :
      (fun k ↦ γ ^ (acceptedIndex (φ k) - 1)) =ᶠ[atTop]
        fun k ↦ γ⁻¹ * γ ^ acceptedIndex (φ k) := by
    filter_upwards [hPos] with k hk
    have hk_le : 1 ≤ acceptedIndex (φ k) :=
      Nat.succ_le_iff.mpr hk
    -- Re-express the predecessor power using one explicit factor of `γ⁻¹`.
    calc
      γ ^ (acceptedIndex (φ k) - 1)
          = γ ^ acceptedIndex (φ k) * γ⁻¹ := by
              rw [pow_sub₀ _ hγ.1.ne' hk_le]
              ring
      _ = γ⁻¹ * γ ^ acceptedIndex (φ k) := by
              ring
  have hScaled :
      Tendsto (fun k ↦ γ⁻¹ * γ ^ acceptedIndex (φ k)) atTop (nhds 0) := by
    -- Multiplying by the fixed scalar `γ⁻¹` preserves convergence to `0`.
    simpa using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ γ⁻¹) atTop (nhds γ⁻¹)).mul hScale
  exact Tendsto.congr' hEventuallyEq.symm hScaled

/-- Helper for Chapter03 Theorem 3.5.9: the previous rejected scale is eventually positive and
arbitrarily small once the accepted scales tend to `0`. -/
private lemma previousRejectedScale_eventually_pos_le_of_scale_tendsto_zero
    {acceptedIndex : ℕ → ℕ} {γ δ : ℝ}
    {φ : ℕ → ℕ}
    (hγ : γ ∈ Set.Ioo (0 : ℝ) 1)
    (hScale :
      Tendsto (fun k ↦ γ ^ acceptedIndex (φ k)) atTop (nhds 0))
    (hPos :
      ∀ᶠ k in atTop, 0 < acceptedIndex (φ k))
    (hδ : 0 < δ) :
    ∀ᶠ k in atTop,
      0 < γ ^ (acceptedIndex (φ k) - 1) ∧
        γ ^ (acceptedIndex (φ k) - 1) ≤ δ := by
  have hPrev :
      Tendsto (fun k ↦ γ ^ (acceptedIndex (φ k) - 1)) atTop (nhds 0) :=
    previousRejectedScale_tendsto_zero_of_scale_tendsto_zero hγ hScale hPos
  have hEventuallyLt :
      ∀ᶠ k in atTop, γ ^ (acceptedIndex (φ k) - 1) < δ := by
    exact hPrev.eventually (Iio_mem_nhds hδ)
  -- Positivity is automatic because every geometric scale uses the positive base `γ`.
  refine hEventuallyLt.mono ?_
  intro k hk
  exact ⟨pow_pos hγ.1 _, hk.le⟩

/-- Helper for Chapter03 Theorem 3.5.9: compactness of the current level set uniformly bounds the
gradient norm. -/
private lemma negativeCurvature_gradient_bound_on_levelSet
    {D : Set Point} {f : Point → ℝ} {x₀ : Point}
    (hD : IsOpen D)
    (hC2 : ContDiffOn ℝ 2 f D)
    (hLevelSetCompact : IsCompact (negativeCurvatureLevelSet D f x₀)) :
    ∃ G ≥ 0, ∀ {x'}, x' ∈ negativeCurvatureLevelSet D f x₀ → ‖gradient f x'‖ ≤ G := by
  have hGradContinuousOnD : ContinuousOn (gradient f) D := by
    intro x hx
    -- `C²` regularity on the open domain gives continuity of the gradient field.
    have hfContDiffAt : ContDiffAt ℝ 1 f x :=
      (hC2.of_le (by norm_num)).contDiffAt (hD.mem_nhds hx)
    have hfderivContDiffAt : ContDiffAt ℝ 0 (fderiv ℝ f) x :=
      hfContDiffAt.fderiv_right (by norm_num)
    have hGradContDiffAt :
        ContDiffAt ℝ 0 (((InnerProductSpace.toDual ℝ Point).symm) ∘ (fderiv ℝ f)) x := by
      exact
        (LinearIsometryEquiv.contDiff
          ((InnerProductSpace.toDual ℝ Point).symm)).contDiffAt.comp x
          hfderivContDiffAt
    change ContinuousWithinAt (((InnerProductSpace.toDual ℝ Point).symm) ∘ (fderiv ℝ f)) D x
    exact hGradContDiffAt.continuousAt.continuousWithinAt
  have hGradNormContinuousOnLevel :
      ContinuousOn (fun z ↦ ‖gradient f z‖) (negativeCurvatureLevelSet D f x₀) := by
    exact (hGradContinuousOnD.mono fun _ hx ↦ hx.1).norm
  rcases hLevelSetCompact.exists_bound_of_continuousOn hGradNormContinuousOnLevel with
    ⟨G, hG⟩
  refine ⟨max G 0, le_max_right _ _, ?_⟩
  intro x hx
  exact le_trans (by simpa using hG x hx) (le_max_left _ _)

/-- Helper for Chapter03 Theorem 3.5.9: the extra trial arc is the affine ray
`x + a • (s + a • d)`. -/
private lemma negativeCurvatureArcTrialPoint_eq_add_smul_perturbedDirection
    (x s d : Point) (a : ℝ) :
    negativeCurvatureArcTrialPoint x s d a = x + a • (s + a • d) := by
  simp [negativeCurvatureArcTrialPoint, smul_add, smul_smul, pow_two, add_assoc]

/-- Helper for Chapter03 Theorem 3.5.9: points on the normalized extra-arc ray belong to the
corresponding segment from `x` to the trial point. -/
private lemma negativeCurvatureArc_segmentPoint_mem
    (x s d : ℕ → Point) (k : ℕ) (a t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    x k + (t * a) • (s k + a • d k) ∈
      segment ℝ (x k) (negativeCurvatureArcTrialPoint (x k) (s k) (d k) a) := by
  have hmem :
      AffineMap.lineMap (x k) (negativeCurvatureArcTrialPoint (x k) (s k) (d k) a) t ∈
        segment ℝ (x k) (negativeCurvatureArcTrialPoint (x k) (s k) (d k) a) :=
    lineMap_mem_segment ℝ (x k) (negativeCurvatureArcTrialPoint (x k) (s k) (d k) a) ht
  simpa [negativeCurvatureArcTrialPoint_eq_add_smul_perturbedDirection,
    AffineMap.lineMap_apply_module', smul_smul, pow_two, mul_comm, mul_left_comm, mul_assoc,
    add_assoc, add_left_comm, add_comm] using hmem

/-- Helper for Chapter03 Theorem 3.5.9: sufficiently small extra-arc trial steps stay inside `D`,
and the perturbed direction `s k + a • d k` is uniformly bounded on that small-step range. -/
private lemma extraArc_smallStepControl
    {D : Set Point} {f : Point → ℝ} {x s d : ℕ → Point}
    {acceptedIndex : ℕ → ℕ} {x₀ : Point} {ρ γ : ℝ}
    (hD : IsOpen D)
    (hLevelSetCompact : IsCompact (negativeCurvatureLevelSet D f x₀))
    (hs_bounded : Bornology.IsBounded (Set.range s))
    (hd_bounded : Bornology.IsBounded (Set.range d))
    (hAlgorithm :
      IsNegativeCurvatureDirectionMethodExtraSequenceOn D f γ ρ x₀ x s d acceptedIndex)
    (hStoppingTail :
      ∀ k,
        negativeCurvatureDirectionMethodExtraStopsAt f x k →
          ∀ t : ℕ, k ≤ t → x t = x k) :
    ∃ δ > 0, ∃ R ≥ 0, ∀ k {a : ℝ}, 0 ≤ a → a ≤ δ →
      segment ℝ (x k) (negativeCurvatureArcTrialPoint (x k) (s k) (d k) a) ⊆ D ∧
        ‖s k + a • d k‖ ≤ R := by
  have hlevel_subset : negativeCurvatureLevelSet D f x₀ ⊆ D := fun _ hx ↦ hx.1
  obtain ⟨δ₀, hδ₀_pos, hδ₀_subset⟩ :=
    hLevelSetCompact.exists_cthickening_subset_open hD hlevel_subset
  obtain ⟨Rs, hRs_ball⟩ := hs_bounded.subset_closedBall (0 : Point)
  obtain ⟨Rd, hRd_ball⟩ := hd_bounded.subset_closedBall (0 : Point)
  have hRs_nonneg : 0 ≤ Rs := by
    have hs0 : s 0 ∈ Metric.closedBall (0 : Point) Rs := hRs_ball ⟨0, rfl⟩
    have hs0' : ‖s 0‖ ≤ Rs := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using hs0
    exact le_trans (norm_nonneg _) hs0'
  have hRd_nonneg : 0 ≤ Rd := by
    have hd0 : d 0 ∈ Metric.closedBall (0 : Point) Rd := hRd_ball ⟨0, rfl⟩
    have hd0' : ‖d 0‖ ≤ Rd := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using hd0
    exact le_trans (norm_nonneg _) hd0'
  let R : ℝ := max 1 (Rs + Rd)
  let δ : ℝ := min 1 (δ₀ / R)
  have hR_pos : 0 < R := by
    dsimp [R]
    exact lt_of_lt_of_le zero_lt_one (le_max_left 1 (Rs + Rd))
  have hR_nonneg : 0 ≤ R := hR_pos.le
  have hδ_pos : 0 < δ := by
    dsimp [δ]
    exact lt_min zero_lt_one (div_pos hδ₀_pos hR_pos)
  have hδ_le_one : δ ≤ 1 := by
    dsimp [δ]
    exact min_le_left _ _
  have hδ_mul_R_le : δ * R ≤ δ₀ := by
    have hδ_le : δ ≤ δ₀ / R := by
      dsimp [δ]
      exact min_le_right _ _
    exact (le_div_iff₀ hR_pos).1 hδ_le
  refine ⟨δ, hδ_pos, R, hR_nonneg, ?_⟩
  intro k a ha_nonneg ha_le
  have hk_level :
      x k ∈ negativeCurvatureLevelSet D f x₀ :=
    extraIterates_memLevelSet hAlgorithm hStoppingTail k
  have hs_norm : ‖s k‖ ≤ Rs := by
    have hs_mem : s k ∈ Metric.closedBall (0 : Point) Rs := hRs_ball ⟨k, rfl⟩
    simpa [Metric.mem_closedBall, dist_eq_norm] using hs_mem
  have hd_norm : ‖d k‖ ≤ Rd := by
    have hd_mem : d k ∈ Metric.closedBall (0 : Point) Rd := hRd_ball ⟨k, rfl⟩
    simpa [Metric.mem_closedBall, dist_eq_norm] using hd_mem
  have hvec_bound : ‖s k + a • d k‖ ≤ R := by
    have has_le_one : a ≤ 1 := le_trans ha_le hδ_le_one
    calc
      ‖s k + a • d k‖ ≤ ‖s k‖ + ‖a • d k‖ := norm_add_le _ _
      _ = ‖s k‖ + a * ‖d k‖ := by rw [norm_smul, Real.norm_of_nonneg ha_nonneg]
      _ ≤ Rs + a * Rd := by
            exact add_le_add hs_norm (mul_le_mul_of_nonneg_left hd_norm ha_nonneg)
      _ ≤ Rs + 1 * Rd := by
            have hm : a * Rd ≤ 1 * Rd :=
              mul_le_mul_of_nonneg_right has_le_one hRd_nonneg
            linarith
      _ ≤ R := by
            dsimp [R]
            have hsum : Rs + Rd ≤ max 1 (Rs + Rd) := le_max_right 1 (Rs + Rd)
            linarith
  have hstep_norm :
      ‖negativeCurvatureArcTrialPoint (x k) (s k) (d k) a - x k‖ ≤ δ₀ := by
    calc
      ‖negativeCurvatureArcTrialPoint (x k) (s k) (d k) a - x k‖
          = ‖a • (s k + a • d k)‖ := by
              rw [negativeCurvatureArcTrialPoint_eq_add_smul_perturbedDirection]
              simp
      _ = a * ‖s k + a • d k‖ := by rw [norm_smul, Real.norm_of_nonneg ha_nonneg]
      _ ≤ a * R := mul_le_mul_of_nonneg_left hvec_bound ha_nonneg
      _ ≤ δ * R := mul_le_mul_of_nonneg_right ha_le hR_nonneg
      _ ≤ δ₀ := hδ_mul_R_le
  constructor
  · -- The whole extra-arc segment stays inside the compact thickening around the level set.
    intro y hy
    have hy_ball : y ∈ Metric.closedBall (x k) δ₀ := by
      rw [Metric.mem_closedBall]
      simpa [dist_eq_norm] using (norm_sub_le_of_mem_segment hy).trans hstep_norm
    exact hδ₀_subset <| Metric.closedBall_subset_cthickening hk_level δ₀ hy_ball
  · -- The perturbed direction is uniformly bounded on the same small-step range.
    exact hvec_bound

/-- Helper for Chapter03 Theorem 3.5.9: the extra-arc first-order Taylor quotient is uniformly
small for sufficiently small positive step sizes. -/
private lemma extraArc_firstOrderQuotient_small
    {D : Set Point} {f : Point → ℝ} {x s d : ℕ → Point}
    {acceptedIndex : ℕ → ℕ} {x₀ : Point} {ρ γ : ℝ}
    (hD : IsOpen D)
    (hC2 : ContDiffOn ℝ 2 f D)
    (hLevelSetCompact : IsCompact (negativeCurvatureLevelSet D f x₀))
    (hs_bounded : Bornology.IsBounded (Set.range s))
    (hd_bounded : Bornology.IsBounded (Set.range d))
    (hAlgorithm :
      IsNegativeCurvatureDirectionMethodExtraSequenceOn D f γ ρ x₀ x s d acceptedIndex)
    (hStoppingTail :
      ∀ k,
        negativeCurvatureDirectionMethodExtraStopsAt f x k →
          ∀ t : ℕ, k ≤ t → x t = x k) :
    ∀ ε > 0, ∃ δ > 0, ∀ k {a : ℝ}, 0 < a → a ≤ δ →
      |(f (negativeCurvatureArcTrialPoint (x k) (s k) (d k) a) - f (x k) -
          a * inner ℝ (s k) (gradient f (x k))) / a| ≤ ε := by
  intro ε hε
  obtain ⟨G, hG_nonneg, hGrad_bound⟩ :=
    negativeCurvature_gradient_bound_on_levelSet hD hC2 hLevelSetCompact
  obtain ⟨M, hM_nonneg, hHess_bound⟩ :=
    negativeCurvature_hessian_bound_on_levelSet
      (D := D) (f := f) (x₀ := x₀) hD hC2 hLevelSetCompact
  obtain ⟨δ₀, hδ₀_pos, R, hR_nonneg, hstep⟩ :=
    extraArc_smallStepControl hD hLevelSetCompact hs_bounded hd_bounded hAlgorithm hStoppingTail
  obtain ⟨Rd, hRd_ball⟩ := hd_bounded.subset_closedBall (0 : Point)
  have hRd_nonneg : 0 ≤ Rd := by
    have hd0 : d 0 ∈ Metric.closedBall (0 : Point) Rd := hRd_ball ⟨0, rfl⟩
    have hd0' : ‖d 0‖ ≤ Rd := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using hd0
    exact le_trans (norm_nonneg _) hd0'
  let η : ℝ := 1
  obtain ⟨δ₁, hδ₁_pos, hnear⟩ :=
    negativeCurvature_hessianField_near_levelSet
      (D := D) (f := f) (x₀ := x₀) hD hC2 hLevelSetCompact η zero_lt_one
  let C : ℝ := Rd * G + ((M + 1) * R ^ (2 : ℕ)) / 2
  have hC_nonneg : 0 ≤ C := by
    dsimp [C]
    positivity
  let δ : ℝ := min δ₀ (min (δ₁ / (R + 1)) (ε / (C + 1)))
  have hR_add_pos : 0 < R + 1 := by linarith
  have hδ_le_δ₁_div : δ ≤ δ₁ / (R + 1) := by
    dsimp [δ]
    exact le_trans (min_le_right _ _) (min_le_left _ _)
  have hδ_pos : 0 < δ := by
    dsimp [δ]
    refine lt_min hδ₀_pos ?_
    exact lt_min (div_pos hδ₁_pos hR_add_pos) (div_pos hε (by linarith))
  refine ⟨δ, hδ_pos, ?_⟩
  intro k a ha ha_le
  let v : Point := s k + a • d k
  let Hx : Point →L[ℝ] Point := fderiv ℝ (gradient f) (x k)
  let Ht : ℝ → Point →L[ℝ] Point := fun t ↦
    fderiv ℝ (gradient f) (x k + (t * a) • v)
  have ha_nonneg : 0 ≤ a := ha.le
  have ha_le_δ₀ : a ≤ δ₀ := by
    exact le_trans ha_le (min_le_left _ _)
  have ha_le_δ₁ : a ≤ δ₁ / (R + 1) := by
    exact le_trans ha_le (le_trans (min_le_right _ _) (min_le_left _ _))
  have ha_le_ε : a ≤ ε / (C + 1) := by
    exact le_trans ha_le (le_trans (min_le_right _ _) (min_le_right _ _))
  rcases hstep k ha_nonneg ha_le_δ₀ with ⟨hsegment, hv_bound⟩
  have hk_level :
      x k ∈ negativeCurvatureLevelSet D f x₀ :=
    extraIterates_memLevelSet hAlgorithm hStoppingTail k
  have hd_norm : ‖d k‖ ≤ Rd := by
    have hd_mem : d k ∈ Metric.closedBall (0 : Point) Rd := hRd_ball ⟨k, rfl⟩
    simpa [Metric.mem_closedBall, dist_eq_norm] using hd_mem
  have hpointDist :
      ∀ t ∈ Set.Icc (0 : ℝ) 1, dist (x k + (t * a) • v) (x k) ≤ δ₁ := by
    intro t ht
    have hmem :
        x k + (t * a) • v ∈
          segment ℝ (x k) (negativeCurvatureArcTrialPoint (x k) (s k) (d k) a) :=
      negativeCurvatureArc_segmentPoint_mem x s d k a t ht
    calc
      dist (x k + (t * a) • v) (x k)
          = ‖(x k + (t * a) • v) - x k‖ := by rw [dist_eq_norm]
      _ ≤ ‖negativeCurvatureArcTrialPoint (x k) (s k) (d k) a - x k‖ := by
            simpa [sub_eq_add_neg] using norm_sub_le_of_mem_segment hmem
      _ ≤ a * R := by
            calc
              ‖negativeCurvatureArcTrialPoint (x k) (s k) (d k) a - x k‖
                  = ‖a • v‖ := by
                      rw [negativeCurvatureArcTrialPoint_eq_add_smul_perturbedDirection]
                      simp [v]
              _ = a * ‖v‖ := by rw [norm_smul, Real.norm_of_nonneg ha_nonneg]
              _ ≤ a * R := by gcongr
      _ ≤ a * (R + 1) := by
            gcongr
            linarith
      _ ≤ δ * (R + 1) := by
            gcongr
      _ ≤ (δ₁ / (R + 1)) * (R + 1) := by
            exact mul_le_mul_of_nonneg_right hδ_le_δ₁_div hR_add_pos.le
      _ = δ₁ := by field_simp [hR_add_pos.ne']
  have hHt_cont : ContinuousOn (fun t : ℝ ↦ Ht t) (Set.Icc (0 : ℝ) 1) := by
    have hHess_cont :
        ContinuousOn (fun z ↦ fderiv ℝ (gradient f) z) D :=
      negativeCurvature_hessianField_continuousOn
        (D := D) (f := f) hD hC2
    refine hHess_cont.comp ?_ ?_
    · fun_prop
    · intro t ht
      exact hsegment <| negativeCurvatureArc_segmentPoint_mem x s d k a t ht
  have hIntegrand_cont :
      ContinuousOn
        (fun t : ℝ ↦ (1 - t) * inner ℝ v ((Ht t) v))
        (Set.Icc (0 : ℝ) 1) := by
    have hEval : ContinuousOn (fun t : ℝ ↦ (Ht t) v) (Set.Icc (0 : ℝ) 1) := by
      exact ContinuousOn.clm_apply hHt_cont continuousOn_const
    exact (continuousOn_const.sub continuousOn_id).mul (continuousOn_const.inner hEval)
  have hAbsInt :
      IntervalIntegrable
        (fun t : ℝ ↦ |(1 - t) * inner ℝ v ((Ht t) v)|)
        MeasureTheory.volume 0 1 := by
    apply ContinuousOn.intervalIntegrable_of_Icc zero_le_one
    exact hIntegrand_cont.abs
  have hBoundInt :
      IntervalIntegrable
        (fun t : ℝ ↦ (1 - t) * ((M + 1) * R ^ (2 : ℕ)))
        MeasureTheory.volume 0 1 := by
    exact Continuous.intervalIntegrable (by fun_prop) 0 1
  have hpointBound :
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        |(1 - t) * inner ℝ v ((Ht t) v)| ≤
          (1 - t) * ((M + 1) * R ^ (2 : ℕ)) := by
    intro t ht
    have ht_weight_nonneg : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
    have hHt_diff : ‖Ht t - Hx‖ ≤ 1 := by
      exact hnear hk_level (hpointDist t ht)
    have hHt_norm : ‖Ht t‖ ≤ M + 1 := by
      calc
        ‖Ht t‖ ≤ ‖Ht t - Hx‖ + ‖Hx‖ := by
              simpa [Hx] using norm_add_le (Ht t - Hx) Hx
        _ ≤ 1 + M := by
              gcongr
              exact hHess_bound hk_level
        _ = M + 1 := by ring
    have hinner :
        |inner ℝ v ((Ht t) v)| ≤ (M + 1) * R ^ (2 : ℕ) := by
      calc
        |inner ℝ v ((Ht t) v)| ≤ ‖v‖ * ‖(Ht t) v‖ := by
              simpa [Real.norm_eq_abs] using norm_inner_le_norm (𝕜 := ℝ) v ((Ht t) v)
        _ ≤ ‖v‖ * (‖Ht t‖ * ‖v‖) := by
              gcongr
              exact (Ht t).le_opNorm v
        _ ≤ R * ((M + 1) * R) := by
              gcongr
        _ = (M + 1) * R ^ (2 : ℕ) := by ring
    calc
      |(1 - t) * inner ℝ v ((Ht t) v)|
          = |1 - t| * |inner ℝ v ((Ht t) v)| := by rw [abs_mul]
      _ = (1 - t) * |inner ℝ v ((Ht t) v)| := by rw [abs_of_nonneg ht_weight_nonneg]
      _ ≤ (1 - t) * ((M + 1) * R ^ (2 : ℕ)) := by
            exact mul_le_mul_of_nonneg_left hinner ht_weight_nonneg
  have hmono :
      ∫ t in 0..1, |(1 - t) * inner ℝ v ((Ht t) v)|
        ≤ ∫ t in 0..1, (1 - t) * ((M + 1) * R ^ (2 : ℕ)) := by
    exact intervalIntegral.integral_mono_on zero_le_one hAbsInt hBoundInt hpointBound
  have hweight :
      ∫ t in 0..1, (1 - t) * ((M + 1) * R ^ (2 : ℕ))
        = ((M + 1) * R ^ (2 : ℕ)) * (1 / 2 : ℝ) := by
    calc
      ∫ t in 0..1, (1 - t) * ((M + 1) * R ^ (2 : ℕ))
          = ∫ t in 0..1, ((M + 1) * R ^ (2 : ℕ)) * (1 - t : ℝ) := by
              apply intervalIntegral.integral_congr
              intro t ht
              ring
      _ = ((M + 1) * R ^ (2 : ℕ)) * ∫ t in 0..1, (1 - t : ℝ) := by
            rw [intervalIntegral.integral_const_mul]
      _ = ((M + 1) * R ^ (2 : ℕ)) * (1 / 2 : ℝ) := by
            rw [negativeCurvature_weightIntegral_one_sub]
  have hIntegral_bound :
      |∫ t in 0..1, (1 - t) * inner ℝ v ((Ht t) v)|
        ≤ ((M + 1) * R ^ (2 : ℕ)) * (1 / 2 : ℝ) := by
    calc
      |∫ t in 0..1, (1 - t) * inner ℝ v ((Ht t) v)|
          ≤ ∫ t in 0..1, |(1 - t) * inner ℝ v ((Ht t) v)| := by
              exact intervalIntegral.abs_integral_le_integral_abs zero_le_one
      _ ≤ ∫ t in 0..1, (1 - t) * ((M + 1) * R ^ (2 : ℕ)) := hmono
      _ = ((M + 1) * R ^ (2 : ℕ)) * (1 / 2 : ℝ) := hweight
  have hTaylor :
      f (negativeCurvatureArcTrialPoint (x k) (s k) (d k) a)
        = f (x k) + a * inner ℝ (gradient f (x k)) v
            + a ^ (2 : ℕ) *
              ∫ t in 0..1, (1 - t) * inner ℝ v ((Ht t) v) := by
    have hsegment' : segment ℝ (x k) (x k + a • v) ⊆ D := by
      simpa [negativeCurvatureArcTrialPoint_eq_add_smul_perturbedDirection, v] using hsegment
    have hTaylor' :=
      lineTaylorFormula_withIntegralHessianRemainder
        (D := D) f (x k) v a hD hsegment' hC2
    calc
      f (negativeCurvatureArcTrialPoint (x k) (s k) (d k) a)
          = f (x k + a • v) := by
              simpa [v] using congrArg f
                (negativeCurvatureArcTrialPoint_eq_add_smul_perturbedDirection
                  (x k) (s k) (d k) a)
      _ = f (x k) + a * inner ℝ (gradient f (x k)) v
            + a ^ (2 : ℕ) * ∫ t in 0..1, (1 - t) * inner ℝ v ((Ht t) v) := by
              simpa [LineSearch.profile_apply, Ht] using hTaylor'
  have hpair_expand :
      inner ℝ (gradient f (x k)) v =
        inner ℝ (s k) (gradient f (x k)) + a * inner ℝ (d k) (gradient f (x k)) := by
    calc
      inner ℝ (gradient f (x k)) v = inner ℝ v (gradient f (x k)) := by
        rw [real_inner_comm]
      _ = inner ℝ (s k + a • d k) (gradient f (x k)) := by rfl
      _ = inner ℝ (s k) (gradient f (x k)) + inner ℝ (a • d k) (gradient f (x k)) := by
        rw [inner_add_left]
      _ = inner ℝ (s k) (gradient f (x k)) + a * inner ℝ (d k) (gradient f (x k)) := by
        simp
  have hQuot :
      (f (negativeCurvatureArcTrialPoint (x k) (s k) (d k) a) - f (x k) -
          a * inner ℝ (s k) (gradient f (x k))) / a
        =
      a * inner ℝ (d k) (gradient f (x k)) +
        a * ∫ t in 0..1, (1 - t) * inner ℝ v ((Ht t) v) := by
    have hEq :
        f (negativeCurvatureArcTrialPoint (x k) (s k) (d k) a) - f (x k) -
            a * inner ℝ (s k) (gradient f (x k))
          =
        a ^ (2 : ℕ) *
          (inner ℝ (d k) (gradient f (x k)) +
            ∫ t in 0..1, (1 - t) * inner ℝ v ((Ht t) v)) := by
      rw [hTaylor, hpair_expand]
      ring
    calc
      (f (negativeCurvatureArcTrialPoint (x k) (s k) (d k) a) - f (x k) -
          a * inner ℝ (s k) (gradient f (x k))) / a
          =
        (a ^ (2 : ℕ) *
            (inner ℝ (d k) (gradient f (x k)) +
              ∫ t in 0..1, (1 - t) * inner ℝ v ((Ht t) v))) / a := by
              rw [hEq]
      _ = a * (inner ℝ (d k) (gradient f (x k)) +
            ∫ t in 0..1, (1 - t) * inner ℝ v ((Ht t) v)) := by
              field_simp [ha.ne']
      _ = a * inner ℝ (d k) (gradient f (x k)) +
            a * ∫ t in 0..1, (1 - t) * inner ℝ v ((Ht t) v) := by
              ring
  have hGradTerm :
      |a * inner ℝ (d k) (gradient f (x k))| ≤ a * (Rd * G) := by
    calc
      |a * inner ℝ (d k) (gradient f (x k))|
          = a * |inner ℝ (d k) (gradient f (x k))| := by
              rw [abs_mul, abs_of_nonneg ha_nonneg]
      _ ≤ a * (‖d k‖ * ‖gradient f (x k)‖) := by
            gcongr
            simpa [Real.norm_eq_abs] using
              norm_inner_le_norm (𝕜 := ℝ) (d k) (gradient f (x k))
      _ ≤ a * (Rd * G) := by
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul hd_norm (hGrad_bound hk_level) (norm_nonneg _) hRd_nonneg)
              ha_nonneg
  have hIntegralTerm :
      |a * ∫ t in 0..1, (1 - t) * inner ℝ v ((Ht t) v)| ≤
        a * (((M + 1) * R ^ (2 : ℕ)) * (1 / 2 : ℝ)) := by
    rw [abs_mul, abs_of_nonneg ha_nonneg]
    exact mul_le_mul_of_nonneg_left hIntegral_bound ha_nonneg
  have hC_bound :
      a * (Rd * G) + a * (((M + 1) * R ^ (2 : ℕ)) * (1 / 2 : ℝ))
        ≤ a * C := by
    dsimp [C]
    ring_nf
    exact le_rfl
  calc
    |(f (negativeCurvatureArcTrialPoint (x k) (s k) (d k) a) - f (x k) -
        a * inner ℝ (s k) (gradient f (x k))) / a|
        ≤ |a * inner ℝ (d k) (gradient f (x k))|
            + |a * ∫ t in 0..1, (1 - t) * inner ℝ v ((Ht t) v)| := by
              rw [hQuot]
              simpa [Real.norm_eq_abs] using norm_add_le
                (a * inner ℝ (d k) (gradient f (x k)))
                (a * ∫ t in 0..1, (1 - t) * inner ℝ v ((Ht t) v))
    _ ≤ a * (Rd * G) + a * (((M + 1) * R ^ (2 : ℕ)) * (1 / 2 : ℝ)) := by
          exact add_le_add hGradTerm hIntegralTerm
    _ ≤ a * C := hC_bound
    _ ≤ a * (C + 1) := by
          gcongr
          linarith
    _ ≤ (ε / (C + 1)) * (C + 1) := by
          gcongr
    _ = ε := by
          field_simp [show C + 1 ≠ 0 by linarith]

/-- Helper for Chapter03 Theorem 3.5.9: rejecting an extra-arc trial step forces a lower bound on
the normalized first-order quotient at that same trial scale. -/
private lemma extraArc_rejectedQuotientLowerBound
    {f : Point → ℝ} {x s d : Point} {ρ γ a : ℝ} {i : ℕ}
    (ha_pos : 0 < a)
    (ha : a = γ ^ i)
    (hReject : ¬ negativeCurvatureArcAccepts f x s d γ ρ i) :
    (1 - ρ) * (-inner ℝ s (gradient f x)) +
        (ρ / 2) * a ^ (3 : ℕ) * hessianQuadraticAt f x d <
      (f (negativeCurvatureArcTrialPoint x s d a) - f x - a * inner ℝ s (gradient f x)) / a := by
  have hPow4 : γ ^ (4 * i) = a ^ (4 : ℕ) := by
    rw [ha, Nat.mul_comm, pow_mul]
  have hReject_lt :
      ρ * (a * inner ℝ s (gradient f x) +
          (1 / 2 : ℝ) * a ^ (4 : ℕ) * hessianQuadraticAt f x d) <
        f (negativeCurvatureArcTrialPoint x s d a) - f x := by
    simpa [negativeCurvatureArcAccepts, ha, hPow4] using (lt_of_not_ge hReject)
  have hMul :
      a * ((1 - ρ) * (-inner ℝ s (gradient f x)) +
          (ρ / 2) * a ^ (3 : ℕ) * hessianQuadraticAt f x d) <
        f (negativeCurvatureArcTrialPoint x s d a) - f x -
          a * inner ℝ s (gradient f x) := by
    nlinarith [hReject_lt]
  exact (lt_div_iff₀ ha_pos).2 (by simpa [mul_assoc, mul_left_comm, mul_comm] using hMul)

/-- Helper for Chapter03 Theorem 3.5.9: compactness of the current level set and bounded search
directions give one uniform bound on the Hessian quadratic terms `hessianQuadraticAt f (x k) (d k)`.
-/
private lemma extraArcHessianQuadraticAbsBound
    {D : Set Point} {f : Point → ℝ} {x s d : ℕ → Point}
    {acceptedIndex : ℕ → ℕ} {x₀ : Point} {ρ γ : ℝ}
    (hD : IsOpen D)
    (hC2 : ContDiffOn ℝ 2 f D)
    (hLevelSetCompact : IsCompact (negativeCurvatureLevelSet D f x₀))
    (hd_bounded : Bornology.IsBounded (Set.range d))
    (hAlgorithm :
      IsNegativeCurvatureDirectionMethodExtraSequenceOn D f γ ρ x₀ x s d acceptedIndex)
    (hStoppingTail :
      ∀ k,
        negativeCurvatureDirectionMethodExtraStopsAt f x k →
          ∀ t : ℕ, k ≤ t → x t = x k) :
    ∃ K ≥ 0, ∀ k, |hessianQuadraticAt f (x k) (d k)| ≤ K := by
  obtain ⟨M, hM_nonneg, hHess_bound⟩ :=
    negativeCurvature_hessian_bound_on_levelSet
      (D := D) (f := f) (x₀ := x₀) hD hC2 hLevelSetCompact
  obtain ⟨Rd, hRd_ball⟩ := hd_bounded.subset_closedBall (0 : Point)
  have hRd_nonneg : 0 ≤ Rd := by
    have hd0 : d 0 ∈ Metric.closedBall (0 : Point) Rd := hRd_ball ⟨0, rfl⟩
    have hd0' : ‖d 0‖ ≤ Rd := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using hd0
    exact le_trans (norm_nonneg _) hd0'
  let K : ℝ := M * Rd ^ (2 : ℕ)
  have hK_nonneg : 0 ≤ K := by
    dsimp [K]
    positivity
  refine ⟨K, hK_nonneg, ?_⟩
  intro k
  have hk_level :
      x k ∈ negativeCurvatureLevelSet D f x₀ :=
    extraIterates_memLevelSet hAlgorithm hStoppingTail k
  have hd_norm : ‖d k‖ ≤ Rd := by
    have hd_mem : d k ∈ Metric.closedBall (0 : Point) Rd := hRd_ball ⟨k, rfl⟩
    simpa [Metric.mem_closedBall, dist_eq_norm] using hd_mem
  -- Bound the quadratic form by the operator norm at `x k` and the bounded direction norm.
  calc
    |hessianQuadraticAt f (x k) (d k)|
        ≤ ‖d k‖ * ‖(fderiv ℝ (gradient f) (x k)) (d k)‖ := by
            simpa [hessianQuadraticAt, Real.norm_eq_abs] using
              norm_inner_le_norm (𝕜 := ℝ) (d k) ((fderiv ℝ (gradient f) (x k)) (d k))
    _ ≤ ‖d k‖ * (‖fderiv ℝ (gradient f) (x k)‖ * ‖d k‖) := by
          gcongr
          exact (fderiv ℝ (gradient f) (x k)).le_opNorm (d k)
    _ = ‖fderiv ℝ (gradient f) (x k)‖ * ‖d k‖ ^ (2 : ℕ) := by ring
    _ ≤ M * Rd ^ (2 : ℕ) := by
          gcongr
          exact hHess_bound hk_level
    _ = K := rfl

/-- Helper for Chapter03 Theorem 3.5.9: every convergent no-stop subsequence limit is a
stationary point. -/
private lemma accumulationPoint_stationary_of_noStop
    {D : Set Point} {f : Point → ℝ} {x s d : ℕ → Point}
    {acceptedIndex : ℕ → ℕ} {x₀ y : Point}
    {ρ γ c₁ c₃ : ℝ}
    (hD : IsOpen D)
    (hC2 : ContDiffOn ℝ 2 f D)
    (hLevelSetCompact : IsCompact (negativeCurvatureLevelSet D f x₀))
    (hs_bounded : Bornology.IsBounded (Set.range s))
    (hd_bounded : Bornology.IsBounded (Set.range d))
    (hAlgorithm :
      IsNegativeCurvatureDirectionMethodExtraSequenceOn D f γ ρ x₀ x s d acceptedIndex)
    (hc₁ : 0 < c₁)
    (hc₂ : 0 < c₂)
    (hc₃ : 0 < c₃)
    (hStepNormLowerBound :
      ∀ k,
        (∃ s' d' : Point, IsDescentPairAt f (x k) s' d') →
          c₃ * ‖gradient f (x k)‖ ≤ ‖s k‖)
    (hDirectionUnit :
      ∀ k,
        (∃ s' d' : Point, IsDescentPairAt f (x k) s' d') →
          ‖d k‖ = 1)
    (hDescentLowerBound :
      ∀ k,
        (∃ s' d' : Point, IsDescentPairAt f (x k) s' d') →
          c₁ * ‖s k‖ ^ 2 ≤ -inner ℝ (s k) (gradient f (x k)))
    (hCurvatureUpperBound :
      ∀ k,
        (∃ s' d' : Point, IsDescentPairAt f (x k) s' d') →
          hessianQuadraticAt f (x k) (d k) ≤ -c₂ * ‖d k‖ ^ 2)
    (hStoppingTail :
      ∀ k,
        negativeCurvatureDirectionMethodExtraStopsAt f x k →
          ∀ t : ℕ, k ≤ t → x t = x k)
    (hNoStop : ¬ ∃ k, negativeCurvatureDirectionMethodExtraStopsAt f x k)
    {ψ : ℕ → ℕ}
    (hψ : StrictMono ψ)
    (hψTendsto : Tendsto (x ∘ ψ) atTop (nhds y)) :
    IsStationaryPoint f y := by
  have hActive : ∀ k, ∃ s' d' : Point, IsDescentPairAt f (x k) s' d' :=
    activeBranch_of_noStop hNoStop
  have hyLevel :
      y ∈ negativeCurvatureLevelSet D f x₀ :=
    hLevelSetCompact.isClosed.mem_of_tendsto hψTendsto <|
      Filter.Eventually.of_forall fun k ↦
        extraIterates_memLevelSet hAlgorithm hStoppingTail (ψ k)
  have hy_mem : y ∈ D := hyLevel.1
  have hDifferentiable :
      DifferentiableAt ℝ f y := by
    -- The `C²` hypothesis gives differentiability of `f` at the subsequential limit.
    exact
      ((show ContDiffOn ℝ 1 f D from hC2.of_le (by norm_num)).contDiffAt
        (hD.mem_nhds hy_mem)).differentiableAt_one
  obtain ⟨K, hK_nonneg, hKbound⟩ :=
    extraArcHessianQuadraticAbsBound
      hD hC2 hLevelSetCompact hd_bounded hAlgorithm hStoppingTail
  rw [isStationaryPoint_iff]
  refine ⟨?_, hDifferentiable⟩
  by_contra hGradient_ne
  obtain ⟨ε, hε_pos, Ngrad, hGradLower⟩ :=
    subsequenceGradientNorm_eventually_ge_of_limitGradient_ne_zero
      (f := f) (D := D) hD hC2 hy_mem hψTendsto hGradient_ne
  let μ : ℝ := c₁ * (c₃ * ε) ^ (2 : ℕ)
  have hμ_pos : 0 < μ := by
    dsimp [μ]
    positivity
  let η : ℝ := ((1 - ρ) * μ) / 2
  have hη_pos : 0 < η := by
    dsimp [η]
    have hOneSubRho : 0 < 1 - ρ := sub_pos.mpr hAlgorithm.rho_mem.2
    positivity
  obtain ⟨δ₁, hδ₁_pos, hQuotSmall⟩ :=
    extraArc_firstOrderQuotient_small
      hD hC2 hLevelSetCompact hs_bounded hd_bounded hAlgorithm hStoppingTail η hη_pos
  let δ₂ : ℝ := ((1 - ρ) * μ) / (ρ * (K + 1))
  have hδ₂_pos : 0 < δ₂ := by
    dsimp [δ₂]
    have hOneSubRho : 0 < 1 - ρ := sub_pos.mpr hAlgorithm.rho_mem.2
    have hRho_pos : 0 < ρ := hAlgorithm.rho_mem.1
    have hK1_pos : 0 < K + 1 := by linarith
    exact div_pos (mul_pos hOneSubRho hμ_pos) (mul_pos hRho_pos hK1_pos)
  let δ : ℝ := min 1 (min δ₁ δ₂)
  have hδ_pos : 0 < δ := by
    dsimp [δ]
    refine lt_min zero_lt_one ?_
    exact lt_min hδ₁_pos hδ₂_pos
  have hAcceptedScale :
      Tendsto (fun k ↦ γ ^ acceptedIndex (ψ k)) atTop (nhds 0) := by
    exact
      (acceptedScale_tendsto_zero_of_noStop
        (hC2 := hC2)
        (hLevelSetCompact := hLevelSetCompact)
        (hAlgorithm := hAlgorithm)
        (hc₂ := hc₂)
        (hDirectionUnit := hDirectionUnit)
        (hCurvatureUpperBound := hCurvatureUpperBound)
        (hStoppingTail := hStoppingTail)
        hNoStop).comp hψ.tendsto_atTop
  have hAcceptedPos :
      ∀ᶠ k in atTop, 0 < acceptedIndex (ψ k) :=
    acceptedIndexSubseq_eventually_pos_of_scale_tendsto_zero hAcceptedScale
  have hPrevSmall :
      ∀ᶠ k in atTop,
        0 < γ ^ (acceptedIndex (ψ k) - 1) ∧
          γ ^ (acceptedIndex (ψ k) - 1) ≤ δ :=
    previousRejectedScale_eventually_pos_le_of_scale_tendsto_zero
      hAlgorithm.gamma_mem hAcceptedScale hAcceptedPos hδ_pos
  have hPairingLower :
      ∀ᶠ k in atTop,
        μ ≤ -inner ℝ (s (ψ k)) (gradient f (x (ψ k))) := by
    refine Filter.eventually_atTop.2 ⟨Ngrad, ?_⟩
    intro k hk
    have hkActive := hActive (ψ k)
    have hGradLe : ε ≤ ‖gradient f (x (ψ k))‖ := hGradLower k hk
    have hStepLower :
        c₃ * ‖gradient f (x (ψ k))‖ ≤ ‖s (ψ k)‖ :=
      hStepNormLowerBound (ψ k) hkActive
    have hScaledGrad :
        c₃ * ε ≤ ‖s (ψ k)‖ := by
      exact le_trans
        (mul_le_mul_of_nonneg_left hGradLe hc₃.le)
        hStepLower
    have hDescent :
        c₁ * ‖s (ψ k)‖ ^ (2 : ℕ) ≤
          -inner ℝ (s (ψ k)) (gradient f (x (ψ k))) :=
      hDescentLowerBound (ψ k) hkActive
    have hμ_le_step :
        μ ≤ c₁ * ‖s (ψ k)‖ ^ (2 : ℕ) := by
      have hScaledGrad_nonneg : 0 ≤ c₃ * ε :=
        mul_nonneg hc₃.le hε_pos.le
      have hSq :
          (c₃ * ε) ^ (2 : ℕ) ≤ ‖s (ψ k)‖ ^ (2 : ℕ) := by
        have hNeg : -‖s (ψ k)‖ ≤ c₃ * ε := by
          nlinarith [norm_nonneg (s (ψ k)), hScaledGrad_nonneg]
        exact sq_le_sq' hNeg hScaledGrad
      dsimp [μ]
      exact mul_le_mul_of_nonneg_left hSq hc₁.le
    exact le_trans hμ_le_step hDescent
  obtain ⟨N, hN⟩ :=
    Filter.eventually_atTop.1 (hAcceptedPos.and (hPrevSmall.and hPairingLower))
  have hTail := hN N le_rfl
  rcases hTail with ⟨hIndexPos, hScale, hLower⟩
  set a : ℝ := γ ^ (acceptedIndex (ψ N) - 1) with ha
  have hδ_le_one : δ ≤ 1 := by
    dsimp [δ]
    exact min_le_left _ _
  have ha_pos : 0 < a := by
    simpa [ha] using hScale.1
  have ha_nonneg : 0 ≤ a := ha_pos.le
  have ha_le_δ : a ≤ δ := by
    simpa [ha] using hScale.2
  have ha_le_one : a ≤ 1 := le_trans ha_le_δ hδ_le_one
  have ha_le_δ₁ : a ≤ δ₁ := by
    exact le_trans ha_le_δ (by
      dsimp [δ]
      exact le_trans (min_le_right _ _) (min_le_left _ _))
  have ha_le_δ₂ : a ≤ δ₂ := by
    exact le_trans ha_le_δ (by
      dsimp [δ]
      exact le_trans (min_le_right _ _) (min_le_right _ _))
  have hkActive := hActive (ψ N)
  have hReject :
      ¬ negativeCurvatureArcAccepts
        f (x (ψ N)) (s (ψ N)) (d (ψ N)) γ ρ
          (acceptedIndex (ψ N) - 1) := by
    exact
      (hAlgorithm.acceptedIndex_isSmallest (ψ N) hkActive).2
        (acceptedIndex (ψ N) - 1)
        (Nat.sub_lt hIndexPos (by decide))
  have hRejectLower :
      (1 - ρ) * (-inner ℝ (s (ψ N)) (gradient f (x (ψ N)))) +
          (ρ / 2) * a ^ (3 : ℕ) * hessianQuadraticAt f (x (ψ N)) (d (ψ N)) <
        (f (negativeCurvatureArcTrialPoint (x (ψ N)) (s (ψ N)) (d (ψ N)) a) -
            f (x (ψ N)) -
            a * inner ℝ (s (ψ N)) (gradient f (x (ψ N)))) / a := by
    -- Use the rejected predecessor step exactly at the scale `a = γ^(m_k - 1)`.
    simpa [ha] using
      extraArc_rejectedQuotientLowerBound
        (f := f) (x := x (ψ N)) (s := s (ψ N)) (d := d (ψ N))
        (ρ := ρ) (γ := γ) (i := acceptedIndex (ψ N) - 1)
        ha_pos rfl hReject
  have hQuadAbs :
      |hessianQuadraticAt f (x (ψ N)) (d (ψ N))| ≤ K :=
    hKbound (ψ N)
  have hCubicAbs :
      |(ρ / 2) * a ^ (3 : ℕ) * hessianQuadraticAt f (x (ψ N)) (d (ψ N))| ≤ η := by
    have hK1_nonneg : 0 ≤ K + 1 := by linarith
    have hRhoHalf_nonneg : 0 ≤ ρ / 2 := by
      have hRho_nonneg : 0 ≤ ρ := hAlgorithm.rho_mem.1.le
      positivity
    have hScale_nonneg : 0 ≤ (ρ / 2) * a ^ (3 : ℕ) := by
      exact mul_nonneg hRhoHalf_nonneg (pow_nonneg ha_nonneg _)
    have hQuadAbs' :
        |hessianQuadraticAt f (x (ψ N)) (d (ψ N))| ≤ K + 1 := by
      exact le_trans hQuadAbs (by linarith)
    have hCubeLe :
        (ρ / 2) * a ^ (3 : ℕ) ≤ (ρ / 2) * a := by
      have hA_sq_le_one : a ^ (2 : ℕ) ≤ 1 := by
        nlinarith [ha_nonneg, ha_le_one]
      have hScaleA_nonneg : 0 ≤ (ρ / 2) * a := mul_nonneg hRhoHalf_nonneg ha_nonneg
      calc
        (ρ / 2) * a ^ (3 : ℕ) = ((ρ / 2) * a) * a ^ (2 : ℕ) := by ring
        _ ≤ ((ρ / 2) * a) * 1 := by
              exact mul_le_mul_of_nonneg_left hA_sq_le_one hScaleA_nonneg
        _ = (ρ / 2) * a := by ring
    calc
      |(ρ / 2) * a ^ (3 : ℕ) * hessianQuadraticAt f (x (ψ N)) (d (ψ N))|
          = ((ρ / 2) * a ^ (3 : ℕ)) *
              |hessianQuadraticAt f (x (ψ N)) (d (ψ N))| := by
                rw [abs_mul, abs_of_nonneg hScale_nonneg]
      _ ≤ ((ρ / 2) * a ^ (3 : ℕ)) * (K + 1) := by
            gcongr
      _ ≤ ((ρ / 2) * a) * (K + 1) := by
            exact mul_le_mul_of_nonneg_right hCubeLe hK1_nonneg
      _ ≤ ((ρ / 2) * δ₂) * (K + 1) := by
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left ha_le_δ₂ hRhoHalf_nonneg)
              hK1_nonneg
      _ = η := by
            dsimp [δ₂, η]
            field_simp [hAlgorithm.rho_mem.1.ne', show K + 1 ≠ 0 by linarith]
  have hCubicLower :
      -η ≤ (ρ / 2) * a ^ (3 : ℕ) * hessianQuadraticAt f (x (ψ N)) (d (ψ N)) :=
    (abs_le.mp hCubicAbs).1
  have hPairingScaled :
      (1 - ρ) * μ ≤ (1 - ρ) * (-inner ℝ (s (ψ N)) (gradient f (x (ψ N)))) := by
    exact mul_le_mul_of_nonneg_left hLower (sub_nonneg.mpr hAlgorithm.rho_mem.2.le)
  have hLowerBudget :
      η ≤ (1 - ρ) * (-inner ℝ (s (ψ N)) (gradient f (x (ψ N)))) +
        (ρ / 2) * a ^ (3 : ℕ) * hessianQuadraticAt f (x (ψ N)) (d (ψ N)) := by
    dsimp [η] at *
    nlinarith
  have hQuotGt :
      η <
        (f (negativeCurvatureArcTrialPoint (x (ψ N)) (s (ψ N)) (d (ψ N)) a) -
            f (x (ψ N)) -
            a * inner ℝ (s (ψ N)) (gradient f (x (ψ N)))) / a :=
    lt_of_le_of_lt hLowerBudget hRejectLower
  have hQuotAbs :
      |(f (negativeCurvatureArcTrialPoint (x (ψ N)) (s (ψ N)) (d (ψ N)) a) -
          f (x (ψ N)) -
          a * inner ℝ (s (ψ N)) (gradient f (x (ψ N)))) / a| ≤ η :=
    hQuotSmall (ψ N) ha_pos ha_le_δ₁
  have hQuotLe :
      (f (negativeCurvatureArcTrialPoint (x (ψ N)) (s (ψ N)) (d (ψ N)) a) -
          f (x (ψ N)) -
          a * inner ℝ (s (ψ N)) (gradient f (x (ψ N)))) / a ≤ η :=
    (abs_le.mp hQuotAbs).2
  exact not_lt_of_ge hQuotLe hQuotGt

/-- Helper for Chapter03 Theorem 3.5.9: along a nonstopping convergent branch with stationary
limit, the first-order search directions `s_k` converge to `0`. -/
private lemma sSubseq_tendsto_zero_of_stationary_cluster
    {D : Set Point} {f : Point → ℝ} {x s d : ℕ → Point}
    {acceptedIndex : ℕ → ℕ} {x₀ xStar : Point} {ρ γ c₁ : ℝ}
    (hD : IsOpen D)
    (hC2 : ContDiffOn ℝ 2 f D)
    (hLevelSetCompact : IsCompact (negativeCurvatureLevelSet D f x₀))
    (hAlgorithm :
      IsNegativeCurvatureDirectionMethodExtraSequenceOn D f γ ρ x₀ x s d acceptedIndex)
    (hc₁ : 0 < c₁)
    (hDescentLowerBound :
      ∀ k,
        (∃ s' d' : Point, IsDescentPairAt f (x k) s' d') →
          c₁ * ‖s k‖ ^ 2 ≤ -inner ℝ (s k) (gradient f (x k)))
    (hStoppingTail :
      ∀ k,
        negativeCurvatureDirectionMethodExtraStopsAt f x k →
          ∀ t : ℕ, k ≤ t → x t = x k)
    (hNoStop : ¬ ∃ k, negativeCurvatureDirectionMethodExtraStopsAt f x k)
    {φ : ℕ → ℕ}
    (hx : Tendsto (x ∘ φ) atTop (nhds xStar))
    (hStationary : IsStationaryPoint f xStar) :
    Tendsto (s ∘ φ) atTop (nhds 0) := by
  have hLevelEventually :
      ∀ᶠ k in atTop, (x ∘ φ) k ∈ negativeCurvatureLevelSet D f x₀ :=
    Filter.Eventually.of_forall fun k ↦
      extraIterates_memLevelSet hAlgorithm hStoppingTail (φ k)
  have hxStar_mem : xStar ∈ D :=
    (hLevelSetCompact.isClosed.mem_of_tendsto hx hLevelEventually).1
  have hGradCont : ContinuousAt (gradient f) xStar := by
    -- `C²` regularity makes the gradient continuous at the subsequential limit.
    have hfContDiffAt : ContDiffAt ℝ 1 f xStar :=
      (hC2.of_le (by norm_num)).contDiffAt (hD.mem_nhds hxStar_mem)
    have hfderivContDiffAt : ContDiffAt ℝ 0 (fderiv ℝ f) xStar :=
      hfContDiffAt.fderiv_right (by norm_num)
    have hgradContDiffAt :
        ContDiffAt ℝ 0 (((InnerProductSpace.toDual ℝ Point).symm) ∘ (fderiv ℝ f)) xStar := by
      exact
        (LinearIsometryEquiv.contDiff
          ((InnerProductSpace.toDual ℝ Point).symm)).contDiffAt.comp xStar
          hfderivContDiffAt
    change ContinuousAt (((InnerProductSpace.toDual ℝ Point).symm) ∘ (fderiv ℝ f)) xStar
    exact hgradContDiffAt.continuousAt
  have hGradTendsto :
      Tendsto (fun k ↦ gradient f (x (φ k))) atTop (nhds (gradient f xStar)) :=
    hGradCont.tendsto.comp hx
  have hStationary' := hStationary
  rw [isStationaryPoint_iff] at hStationary'
  have hGradZero : gradient f xStar = 0 := hStationary'.1
  have hGradNormTendsto :
      Tendsto (fun k ↦ ‖gradient f (x (φ k))‖) atTop (nhds 0) := by
    simpa [hGradZero] using hGradTendsto.norm
  have hActive : ∀ k, ∃ s' d' : Point, IsDescentPairAt f (x (φ k)) s' d' := by
    intro k
    exact activeBranch_of_noStop hNoStop (φ k)
  have hNormBound :
      ∀ k, c₁ * ‖s (φ k)‖ ≤ ‖gradient f (x (φ k))‖ := by
    intro k
    have hkActive := hActive k
    have hDescent := hDescentLowerBound (φ k) hkActive
    have hCauchy :
        -inner ℝ (s (φ k)) (gradient f (x (φ k))) ≤
          ‖s (φ k)‖ * ‖gradient f (x (φ k))‖ := by
      -- Cauchy controls the negative pairing by the product of the two norms.
      exact le_trans (neg_le_abs _) (abs_real_inner_le_norm _ _)
    by_cases hsZero : ‖s (φ k)‖ = 0
    · nlinarith [norm_nonneg (gradient f (x (φ k)))]
    · have hsPos : 0 < ‖s (φ k)‖ :=
        lt_of_le_of_ne (norm_nonneg _) (by simpa [eq_comm] using hsZero)
      have hProd :
          c₁ * ‖s (φ k)‖ ^ 2 ≤
            ‖s (φ k)‖ * ‖gradient f (x (φ k))‖ :=
        le_trans hDescent hCauchy
      nlinarith [hProd, hc₁, hsPos]
  have hScaledGradNorm :
      Tendsto (fun k ↦ ‖gradient f (x (φ k))‖ / c₁) atTop (nhds 0) := by
    -- Divide the vanishing gradient norm by the positive constant `c₁`.
    simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using
      hGradNormTendsto.const_mul (c₁⁻¹)
  have hSNorm :
      Tendsto (fun k ↦ ‖s (φ k)‖) atTop (nhds 0) := by
    refine squeeze_zero (fun k ↦ norm_nonneg _) ?_ hScaledGradNorm
    intro k
    exact (le_div_iff₀ hc₁).2 (by simpa [mul_comm] using hNormBound k)
  exact tendsto_zero_iff_norm_tendsto_zero.2 (by simpa [Function.comp_def] using hSNorm)

/-- Helper for Chapter03 Theorem 3.5.9: compactness of the current level set provides a
convergent subsequence of extra Armijo iterates whose limit stays inside the level set. -/
private lemma extra_hasAccumulationPoint
    {D : Set Point} {f : Point → ℝ} {x s d : ℕ → Point}
    {acceptedIndex : ℕ → ℕ} {x₀ : Point} {ρ γ : ℝ}
    (hLevelSetCompact : IsCompact (negativeCurvatureLevelSet D f x₀))
    (hAlgorithm :
      IsNegativeCurvatureDirectionMethodExtraSequenceOn D f γ ρ x₀ x s d acceptedIndex)
    (hStoppingTail :
      ∀ k,
        negativeCurvatureDirectionMethodExtraStopsAt f x k →
          ∀ t : ℕ, k ≤ t → x t = x k) :
    ∃ xStar : Point, xStar ∈ negativeCurvatureLevelSet D f x₀ ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (x ∘ φ) atTop (nhds xStar) := by
  have hIteratesLevel :
      ∀ k, x k ∈ negativeCurvatureLevelSet D f x₀ :=
    extraIterates_memLevelSet hAlgorithm hStoppingTail
  -- Sequential compactness turns the level-set containment into a convergent subsequence.
  exact hLevelSetCompact.tendsto_subseq hIteratesLevel

/-- Helper for Chapter03 Theorem 3.5.9: if every convergent subsequence limit of `x` lies in `S`,
then the full sequence eventually stays within any prescribed positive distance of `S`. -/
private lemma eventually_close_to_set_of_cluster_subset
    {K S : Set Point} {x : ℕ → Point}
    (hKCompact : IsCompact K)
    (hxK : ∀ k, x k ∈ K)
    (hCluster :
      ∀ {y : Point} {φ : ℕ → ℕ},
        StrictMono φ → Tendsto (x ∘ φ) atTop (nhds y) → y ∈ S)
    {ε : ℝ}
    (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∃ y ∈ S, dist (x k) y < ε := by
  classical
  let nearS : Set Point := {z | ∃ y ∈ S, dist z y < ε}
  have hNearSOpen : IsOpen nearS := by
    -- Any point already close to `S` lies in one open ball centered at a witness from `S`.
    rw [isOpen_iff_mem_nhds]
    intro z hz
    rcases hz with ⟨y, hyS, hyz⟩
    refine Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hyz) ?_
    intro w hw
    exact ⟨y, hyS, hw⟩
  by_contra hEventuallyNear
  have hFrequentlyFar :
      ∃ᶠ k in atTop, ¬ ∃ y ∈ S, dist (x k) y < ε := by
    exact Filter.not_eventually.1 hEventuallyNear
  have hFrequentlyBad :
      ∃ᶠ k in atTop, x k ∈ K ∩ nearSᶜ := by
    refine (hFrequentlyFar.and_eventually (Filter.Eventually.of_forall hxK)).mono ?_
    intro k hk
    exact ⟨hk.2, hk.1⟩
  have hBadClosed : IsClosed (K ∩ nearSᶜ) :=
    hKCompact.isClosed.inter hNearSOpen.isClosed_compl
  have hBadCompact : IsCompact (K ∩ nearSᶜ) :=
    hKCompact.of_isClosed_subset hBadClosed Set.inter_subset_left
  rcases hBadCompact.tendsto_subseq' hFrequentlyBad with
    ⟨y, hyBad, φ, hφ, hφTendsto⟩
  have hyS : y ∈ S := hCluster hφ hφTendsto
  have hyNearS : y ∈ nearS := by
    exact ⟨y, hyS, by simpa using hε⟩
  exact hyBad.2 hyNearS

/-- Helper for Chapter03 Theorem 3.5.9: if the cluster set of `x` is a finite subset `S` and the
successive differences `x (k + 1) - x k` vanish, then the whole sequence converges to a point of
`S`. -/
private lemma finiteCluster_tendsto_of_steps_tendsto_zero
    {K S : Set Point} {x : ℕ → Point}
    (hKCompact : IsCompact K)
    (hxK : ∀ k, x k ∈ K)
    (hSFinite : S.Finite)
    (hCluster :
      ∀ {y : Point} {φ : ℕ → ℕ},
        StrictMono φ → Tendsto (x ∘ φ) atTop (nhds y) → y ∈ S)
    (hStep :
      Tendsto (fun k ↦ x (k + 1) - x k) atTop (nhds 0)) :
    ∃ y ∈ S, Tendsto x atTop (nhds y) := by
  classical
  rcases hKCompact.tendsto_subseq hxK with ⟨xBar, hxBarK, φ, hφ, hφTendsto⟩
  have hxBarS : xBar ∈ S := hCluster hφ hφTendsto
  by_cases hSub : S.Subsingleton
  · refine ⟨xBar, hxBarS, ?_⟩
    refine Metric.tendsto_atTop.2 ?_
    intro ε hε
    -- When `S` is a singleton, being eventually close to `S` is exactly convergence to `xBar`.
    rcases (eventually_close_to_set_of_cluster_subset
        (hKCompact := hKCompact) (hxK := hxK) (hCluster := hCluster) hε).exists_forall_of_atTop with
      ⟨N, hN⟩
    refine ⟨N, ?_⟩
    intro k hk
    rcases hN k hk with ⟨y, hyS, hyDist⟩
    have hyEq : y = xBar := hSub hyS hxBarS
    simpa [hyEq] using hyDist
  · have hSNontrivial : S.Nontrivial := Set.not_subsingleton_iff.1 hSub
    have hInfsepPos : 0 < S.infsep :=
      (hSFinite.infsep_pos_iff_nontrivial).2 hSNontrivial
    let ε₀ : ℝ := S.infsep / 3
    have hε₀ : 0 < ε₀ := by
      dsimp [ε₀]
      linarith
    have hNear₀ :
        ∀ᶠ k in atTop, ∃ y ∈ S, dist (x k) y < ε₀ :=
      eventually_close_to_set_of_cluster_subset
        (hKCompact := hKCompact) (hxK := hxK) (hCluster := hCluster) hε₀
    rcases hNear₀.exists_forall_of_atTop with ⟨Nnear, hNear₀N⟩
    have hStepDist :
        Tendsto (fun k ↦ dist (x (k + 1)) (x k)) atTop (nhds 0) := by
      simpa [dist_eq_norm] using hStep.norm
    have hStepSmall :
        ∀ᶠ k in atTop, dist (x (k + 1)) (x k) < ε₀ := by
      exact hStepDist.eventually (Iio_mem_nhds hε₀)
    rcases hStepSmall.exists_forall_of_atTop with ⟨Nstep, hStepSmallN⟩
    let N₀ : ℕ := max Nnear Nstep
    let center : ℕ → Point := fun k ↦
      if hk : Nnear ≤ k then Classical.choose (hNear₀N k hk) else xBar
    have hCenter_mem : ∀ k, Nnear ≤ k → center k ∈ S := by
      intro k hk
      dsimp [center]
      simp [hk, (Classical.choose_spec (hNear₀N k hk)).1]
    have hCenter_dist : ∀ k, Nnear ≤ k → dist (x k) (center k) < ε₀ := by
      intro k hk
      dsimp [center]
      simpa [hk] using (Classical.choose_spec (hNear₀N k hk)).2
    have hCenter_eq_succ : ∀ k, N₀ ≤ k → center (k + 1) = center k := by
      intro k hk
      have hkNear : Nnear ≤ k := le_trans (Nat.le_max_left _ _) hk
      have hkNearSucc : Nnear ≤ k + 1 := le_trans hkNear (Nat.le_succ _)
      have hkStep : dist (x (k + 1)) (x k) < ε₀ :=
        hStepSmallN k (le_trans (Nat.le_max_right _ _) hk)
      by_contra hNe
      have hInfsepLe :
          S.infsep ≤ dist (center k) (center (k + 1)) :=
        Set.infsep_le_dist_of_mem
          (hCenter_mem k hkNear)
          (hCenter_mem (k + 1) hkNearSucc)
          (by exact fun hEq ↦ hNe hEq.symm)
      have hTailLe :
          dist (center k) (center (k + 1)) ≤
            dist (center k) (x k) +
              dist (x k) (x (k + 1)) +
                dist (x (k + 1)) (center (k + 1)) := by
        calc
          dist (center k) (center (k + 1)) ≤
              dist (center k) (x k) + dist (x k) (center (k + 1)) := by
                exact dist_triangle _ _ _
          _ ≤ dist (center k) (x k) +
                (dist (x k) (x (k + 1)) + dist (x (k + 1)) (center (k + 1))) := by
                gcongr
                exact dist_triangle _ _ _
          _ = dist (center k) (x k) +
                dist (x k) (x (k + 1)) +
                dist (x (k + 1)) (center (k + 1)) := by
                ring
      have hDistCenter : dist (center k) (x k) < ε₀ := by
        simpa [dist_comm] using hCenter_dist k hkNear
      have hDistCenterSucc : dist (x (k + 1)) (center (k + 1)) < ε₀ :=
        hCenter_dist (k + 1) hkNearSucc
      have hStrict :
          dist (center k) (center (k + 1)) < 3 * ε₀ := by
        have hkStep' : dist (x k) (x (k + 1)) < ε₀ := by
          simpa [dist_comm] using hkStep
        have hAll1 :
            dist (center k) (x k) + dist (x k) (x (k + 1)) < ε₀ + ε₀ := by
          exact add_lt_add hDistCenter hkStep'
        have hAll :
            dist (center k) (x k) + dist (x k) (x (k + 1)) +
                dist (x (k + 1)) (center (k + 1)) <
              3 * ε₀ := by
          have hTmp :
              dist (center k) (x k) + dist (x k) (x (k + 1)) +
                  dist (x (k + 1)) (center (k + 1)) <
                (ε₀ + ε₀) + dist (x (k + 1)) (center (k + 1)) :=
            add_lt_add_left hAll1 _
          have hRight :
              (ε₀ + ε₀) + dist (x (k + 1)) (center (k + 1)) < 3 * ε₀ := by
            nlinarith [hDistCenterSucc]
          exact lt_trans hTmp hRight
        exact lt_of_le_of_lt hTailLe hAll
      have hThree : 3 * ε₀ = S.infsep := by
        dsimp [ε₀]
        ring
      have hThreeLe : 3 * ε₀ ≤ dist (center k) (center (k + 1)) := by
        rw [hThree]
        exact hInfsepLe
      exact False.elim (not_lt_of_ge hThreeLe hStrict)
    have hCenter_const :
        ∀ m : ℕ, center (N₀ + m) = center N₀ := by
      intro m
      induction m with
      | zero =>
          simp
      | succ m hm =>
          have hEq : center (N₀ + m + 1) = center (N₀ + m) := by
            simpa [Nat.add_assoc] using
              hCenter_eq_succ (N₀ + m) (Nat.le_add_right _ _)
          simpa [Nat.add_assoc, hm] using hEq
    let xLim : Point := center N₀
    have hNnear : Nnear ≤ N₀ := Nat.le_max_left _ _
    have hxLimS : xLim ∈ S := by
      dsimp [xLim]
      exact hCenter_mem N₀ hNnear
    have hCenter_tail :
        ∀ k, N₀ ≤ k → dist (x k) xLim < ε₀ := by
      intro k hk
      have hkNear : Nnear ≤ k := le_trans hNnear hk
      have hkEq :
          center k = xLim := by
        have hk' : k = N₀ + (k - N₀) := by
          exact (Nat.add_sub_of_le hk).symm
        rw [hk', hCenter_const]
      simpa [xLim, hkEq] using hCenter_dist k hkNear
    have hUnique_center :
        ∀ {k : ℕ} {y : Point}, N₀ ≤ k → y ∈ S → dist (x k) y < ε₀ → y = xLim := by
      intro k y hk hyS hyDist
      by_contra hNe
      have hInfsepLe : S.infsep ≤ dist y xLim :=
        Set.infsep_le_dist_of_mem hyS hxLimS hNe
      have hDistTail : dist (x k) xLim < ε₀ := hCenter_tail k hk
      have hTriangle : dist y xLim ≤ dist y (x k) + dist (x k) xLim :=
        dist_triangle _ _ _
      have hStrict : dist y xLim < 2 * ε₀ := by
        have hyDist' : dist y (x k) < ε₀ := by
          simpa [dist_comm] using hyDist
        have hSum : dist y (x k) + dist (x k) xLim < ε₀ + ε₀ := by
          nlinarith [hyDist', hDistTail]
        exact lt_of_le_of_lt hTriangle (by simpa [two_mul] using hSum)
      have hTwo : 2 * ε₀ < S.infsep := by
        dsimp [ε₀]
        nlinarith [hInfsepPos]
      have hTwoLt : 2 * ε₀ < dist y xLim := lt_of_lt_of_le hTwo hInfsepLe
      exact False.elim (not_lt_of_ge hTwoLt.le hStrict)
    refine ⟨xLim, hxLimS, Metric.tendsto_atTop.2 ?_⟩
    intro ε hε
    have hNearε :
        ∀ᶠ k in atTop, ∃ y ∈ S, dist (x k) y < min ε ε₀ :=
      eventually_close_to_set_of_cluster_subset
        (hKCompact := hKCompact) (hxK := hxK) (hCluster := hCluster)
        (lt_min hε hε₀)
    -- Once the auxiliary centers are constant, any sufficiently close point of `S` must be `xLim`.
    rcases hNearε.exists_forall_of_atTop with ⟨Nε, hNε⟩
    refine ⟨max N₀ Nε, ?_⟩
    intro k hk
    have hkTail : N₀ ≤ k := le_trans (Nat.le_max_left _ _) hk
    have hkNear : Nε ≤ k := le_trans (Nat.le_max_right _ _) hk
    rcases hNε k hkNear with ⟨y, hyS, hyDist⟩
    have hyEq : y = xLim :=
      hUnique_center hkTail hyS (lt_of_lt_of_le hyDist (min_le_right _ _))
    simpa [hyEq] using lt_of_lt_of_le hyDist (min_le_left _ _)

/-- Chapter03 Theorem 3.5.9: in addition to the
assumptions of Chapter03 Theorem 3.5.8, assume that `f` has only finitely many stationary
points in the level set `L(x₀)`. If `{x_k}` is the sequence generated by the second-order
Armijo steplength algorithm `(3.5.45)` and `(3.5.46)`, with the source-faithful active-step
least-eigenvalue choice of `d_k` made explicit below and the total `ℕ`-indexed run kept
constant after any stopping index, then the whole sequence converges to a limit point `xStar`.
The stationary-point, positive-semidefinite-Hessian, and zero-eigenvalue consequences are
exposed below as separate companion theorems. Entry id:
`sun_yuan_otm_ch03_theorem_3_5_9_0178`. -/
theorem tendsto_of_finiteStationary
    {D : Set Point} {f : Point → ℝ} {x s d : ℕ → Point}
    {acceptedIndex : ℕ → ℕ} {leastEigenvalueSeq : ℕ → ℝ} {x₀ : Point} {ρ γ c₁ c₂ c₃ : ℝ}
    (hD : IsOpen D)
    (hC2 : ContDiffOn ℝ 2 f D)
    (hLevelSetCompact : IsCompact (negativeCurvatureLevelSet D f x₀))
    (hs_bounded : Bornology.IsBounded (Set.range s))
    (hd_bounded : Bornology.IsBounded (Set.range d))
    (hAlgorithm :
      IsNegativeCurvatureDirectionMethodExtraSequenceOn D f γ ρ x₀ x s d acceptedIndex)
    (hc₁ : 0 < c₁)
    (hc₂ : 0 < c₂)
    (hc₃ : 0 < c₃)
    (hStepNormLowerBound :
      ∀ k,
        (∃ s' d' : Point, IsDescentPairAt f (x k) s' d') →
          c₃ * ‖gradient f (x k)‖ ≤ ‖s k‖)
    (hLeastEigenvalue :
      ∀ k,
        (∃ s' d' : Point, IsDescentPairAt f (x k) s' d') →
          IsLeast
            {μ : ℝ |
              Module.End.HasEigenvalue (Matrix.toEuclideanLin (hessianMatrixAt f (x k))) μ}
            (leastEigenvalueSeq k))
    (hLeastEigenDirection :
      ∀ k,
        (∃ s' d' : Point, IsDescentPairAt f (x k) s' d') →
          hessianAt f (x k) (d k) = leastEigenvalueSeq k • d k)
    (hDirectionUnit :
      ∀ k,
        (∃ s' d' : Point, IsDescentPairAt f (x k) s' d') →
          ‖d k‖ = 1)
    (hDescentLowerBound :
      ∀ k,
        (∃ s' d' : Point, IsDescentPairAt f (x k) s' d') →
          c₁ * ‖s k‖ ^ 2 ≤ -inner ℝ (s k) (gradient f (x k)))
    (hCurvatureUpperBound :
      ∀ k,
        (∃ s' d' : Point, IsDescentPairAt f (x k) s' d') →
          hessianQuadraticAt f (x k) (d k) ≤ -c₂ * ‖d k‖ ^ 2)
    (hStoppingTail :
      ∀ k,
        negativeCurvatureDirectionMethodExtraStopsAt f x k →
          ∀ t : ℕ, k ≤ t → x t = x k)
    (hStationaryFinite :
      Set.Finite (negativeCurvatureStationaryPointsInLevelSet D f x₀)) :
    ∃ xStar : Point, Tendsto x atTop (nhds xStar) := by
  let _ := hLeastEigenvalue
  let _ := hLeastEigenDirection
  by_cases hStop : ∃ k, negativeCurvatureDirectionMethodExtraStopsAt f x k
  · rcases hStop with ⟨k, hkStop⟩
    -- A finite stopping index makes the tail constant, so the whole run converges immediately.
    exact ⟨x k,
      tendsto_of_stoppingIndex
        (f := f) (x := x)
        hStoppingTail hkStop⟩
  · -- Route correction: the remaining branch is the genuinely nonterminating extra-Armijo run.
    rcases extra_hasAccumulationPoint
        (hLevelSetCompact := hLevelSetCompact)
        (hAlgorithm := hAlgorithm)
        (hStoppingTail := hStoppingTail) with
      ⟨xStar, hxStar_level, φ, hφ, hφTendsto⟩
    have hAcceptedScale :
        Tendsto (fun k ↦ γ ^ acceptedIndex (φ k)) atTop (nhds 0) := by
      exact
        (acceptedScale_tendsto_zero_of_noStop
          (hC2 := hC2)
          (hLevelSetCompact := hLevelSetCompact)
          (hAlgorithm := hAlgorithm)
          (hc₂ := hc₂)
          (hDirectionUnit := hDirectionUnit)
          (hCurvatureUpperBound := hCurvatureUpperBound)
          (hStoppingTail := hStoppingTail)
          hStop).comp hφ.tendsto_atTop
    have hAcceptedIndexPos :
        ∀ᶠ k in atTop, 0 < acceptedIndex (φ k) :=
      acceptedIndexSubseq_eventually_pos_of_scale_tendsto_zero hAcceptedScale
    have hStepTendsto :
        Tendsto (fun k ↦ x (k + 1) - x k) atTop (nhds 0) :=
      extraStep_tendsto_zero
        hC2 hLevelSetCompact hAlgorithm hc₁ hc₂
        hDescentLowerBound hCurvatureUpperBound hStoppingTail
    have hAccumulationStationary :
        ∀ {y : Point} {ψ : ℕ → ℕ},
          StrictMono ψ → Tendsto (x ∘ ψ) atTop (nhds y) →
            y ∈ negativeCurvatureStationaryPointsInLevelSet D f x₀ := by
      intro y ψ hψ hψTendsto
      have hyLevel :
          y ∈ negativeCurvatureLevelSet D f x₀ :=
        hLevelSetCompact.isClosed.mem_of_tendsto hψTendsto <|
          Filter.Eventually.of_forall fun k ↦
            extraIterates_memLevelSet hAlgorithm hStoppingTail (ψ k)
      -- The no-stop subsequence lemma supplies stationarity of every cluster point.
      have hyStationary : IsStationaryPoint f y := by
        exact
          accumulationPoint_stationary_of_noStop
            hD hC2 hLevelSetCompact hs_bounded hd_bounded hAlgorithm
            hc₁ hc₂ hc₃ hStepNormLowerBound hDirectionUnit
            hDescentLowerBound hCurvatureUpperBound
            hStoppingTail hStop hψ hψTendsto
      exact ⟨hyLevel, hyStationary⟩
    -- Route correction: the finite-stationary collapse is handled separately, so the remaining
    -- open work here is only the first-order stationarity contradiction for subsequential limits.
    rcases finiteCluster_tendsto_of_steps_tendsto_zero
        (hKCompact := hLevelSetCompact)
        (hxK := extraIterates_memLevelSet hAlgorithm hStoppingTail)
        (hSFinite := hStationaryFinite)
        (hCluster := hAccumulationStationary)
        (hStep := hStepTendsto) with
      ⟨xLimit, _, hxTendsto⟩
    exact ⟨xLimit, hxTendsto⟩

/-- Companion corollary: under the hypotheses of Chapter03 Theorem 3.5.9,
any limit point `xStar` of the algorithm-generated sequence is stationary. -/
theorem stationary_of_tendsto
    {D : Set Point} {f : Point → ℝ} {x s d : ℕ → Point}
    {acceptedIndex : ℕ → ℕ} {leastEigenvalueSeq : ℕ → ℝ} {x₀ xStar : Point}
    {ρ γ c₁ c₂ c₃ : ℝ}
    (hD : IsOpen D)
    (hC2 : ContDiffOn ℝ 2 f D)
    (hLevelSetCompact : IsCompact (negativeCurvatureLevelSet D f x₀))
    (hs_bounded : Bornology.IsBounded (Set.range s))
    (hd_bounded : Bornology.IsBounded (Set.range d))
    (hAlgorithm :
      IsNegativeCurvatureDirectionMethodExtraSequenceOn D f γ ρ x₀ x s d acceptedIndex)
    (hc₁ : 0 < c₁)
    (hc₂ : 0 < c₂)
    (hc₃ : 0 < c₃)
    (hStepNormLowerBound :
      ∀ k,
        (∃ s' d' : Point, IsDescentPairAt f (x k) s' d') →
          c₃ * ‖gradient f (x k)‖ ≤ ‖s k‖)
    (hLeastEigenvalue :
      ∀ k,
        (∃ s' d' : Point, IsDescentPairAt f (x k) s' d') →
          IsLeast
            {μ : ℝ |
              Module.End.HasEigenvalue (Matrix.toEuclideanLin (hessianMatrixAt f (x k))) μ}
            (leastEigenvalueSeq k))
    (hLeastEigenDirection :
      ∀ k,
        (∃ s' d' : Point, IsDescentPairAt f (x k) s' d') →
          hessianAt f (x k) (d k) = leastEigenvalueSeq k • d k)
    (hDirectionUnit :
      ∀ k,
        (∃ s' d' : Point, IsDescentPairAt f (x k) s' d') →
          ‖d k‖ = 1)
    (hDescentLowerBound :
      ∀ k,
        (∃ s' d' : Point, IsDescentPairAt f (x k) s' d') →
          c₁ * ‖s k‖ ^ 2 ≤ -inner ℝ (s k) (gradient f (x k)))
    (hCurvatureUpperBound :
      ∀ k,
        (∃ s' d' : Point, IsDescentPairAt f (x k) s' d') →
          hessianQuadraticAt f (x k) (d k) ≤ -c₂ * ‖d k‖ ^ 2)
    (hStoppingTail :
      ∀ k,
        negativeCurvatureDirectionMethodExtraStopsAt f x k →
          ∀ t : ℕ, k ≤ t → x t = x k)
    (hx : Tendsto x atTop (nhds xStar)) :
    IsStationaryPoint f xStar := by
  let _ := hLeastEigenvalue
  let _ := hLeastEigenDirection
  by_cases hStop : ∃ k, negativeCurvatureDirectionMethodExtraStopsAt f x k
  · rcases hStop with ⟨k, hkStop⟩
    have hTailTendsto :
        Tendsto x atTop (nhds (x k)) :=
      tendsto_of_stoppingIndex
        (f := f) (x := x)
        hStoppingTail hkStop
    have hxEq : xStar = x k :=
      tendsto_nhds_unique hx hTailTendsto
    -- Identify the limit with the stopped iterate and apply the stopping criterion there.
    rw [hxEq]
    exact isStationaryPoint_of_stoppingIndex hD hC2 hAlgorithm hkStop
  · -- Route correction: without finite stopping, the proof must rule out a nonzero limit
    -- gradient by an extra-arc rejected-step contradiction.
    have hAcceptedScale :
        Tendsto (fun k ↦ γ ^ acceptedIndex k) atTop (nhds 0) :=
      acceptedScale_tendsto_zero_of_noStop
        (hC2 := hC2)
        (hLevelSetCompact := hLevelSetCompact)
        (hAlgorithm := hAlgorithm)
        (hc₂ := hc₂)
        (hDirectionUnit := hDirectionUnit)
        (hCurvatureUpperBound := hCurvatureUpperBound)
        (hStoppingTail := hStoppingTail)
        hStop
    have hAcceptedIndexPos :
        ∀ᶠ k in atTop, 0 < acceptedIndex k :=
      acceptedIndexSubseq_eventually_pos_of_scale_tendsto_zero
        (φ := fun k ↦ k) (by simpa using hAcceptedScale)
    have hPreviousRejectedScale :
        Tendsto (fun k ↦ γ ^ (acceptedIndex k - 1)) atTop (nhds 0) := by
      simpa using
        previousRejectedScale_tendsto_zero_of_scale_tendsto_zero
          (φ := fun k ↦ k) hAlgorithm.gamma_mem hAcceptedScale hAcceptedIndexPos
    have hxStar_mem :
        xStar ∈ D :=
      (limit_memLevelSet_of_tendsto
        (hLevelSetCompact := hLevelSetCompact)
        (hAlgorithm := hAlgorithm)
        (hStoppingTail := hStoppingTail)
        (hx := hx)).1
    -- Reuse the no-stop subsequence argument on the identity subsequence.
    let ψ : ℕ → ℕ := fun k ↦ k
    have hψ : StrictMono ψ := strictMono_id
    have hψTendsto : Tendsto (x ∘ ψ) atTop (nhds xStar) := by
      convert hx using 1
      funext k
      simp [ψ]
    exact
      accumulationPoint_stationary_of_noStop
        hD hC2 hLevelSetCompact hs_bounded hd_bounded hAlgorithm
        hc₁ hc₂ hc₃ hStepNormLowerBound hDirectionUnit
        hDescentLowerBound hCurvatureUpperBound
        hStoppingTail hStop hψ hψTendsto

/-- Helper for Chapter03 Theorem 3.5.9: if the accepted scales `γ ^ acceptedIndex k` tend to
`0`, then every fixed exponent is eventually smaller than the accepted exponent. -/
private lemma acceptedIndexEventuallyGt_ofScaleTendstoZero
    {acceptedIndex : ℕ → ℕ} {γ : ℝ}
    (hγ : γ ∈ Set.Ioo (0 : ℝ) 1)
    (hScale : Tendsto (fun k ↦ γ ^ acceptedIndex k) atTop (nhds 0))
    (J : ℕ) :
    ∀ᶠ k in atTop, J < acceptedIndex k := by
  have hEventuallySmall :
      ∀ᶠ k in atTop, γ ^ acceptedIndex k < γ ^ J := by
    exact hScale.eventually (Iio_mem_nhds (pow_pos hγ.1 J))
  -- A fixed geometric threshold forces the exponent eventually beyond `J`.
  refine hEventuallySmall.mono ?_
  intro k hk
  by_contra hNotLt
  have hLe : acceptedIndex k ≤ J := Nat.le_of_not_gt hNotLt
  have hPowLe :
      γ ^ J ≤ γ ^ acceptedIndex k :=
    (pow_right_strictAnti₀ hγ.1 hγ.2).le_iff_ge.2 hLe
  exact not_lt_of_ge hPowLe hk

/-- Helper for Chapter03 Theorem 3.5.9: Taylor's integral formula along the extra trial arc
rewrites the numerator in terms of the `d_k` gradient contribution and a weighted Hessian
integral. -/
private lemma extraArc_taylor_formula
    {D : Set Point} {f : Point → ℝ} {x s d : ℕ → Point}
    (hD : IsOpen D)
    (hC2 : ContDiffOn ℝ 2 f D)
    (k : ℕ) {a : ℝ}
    (hsegment :
      segment ℝ (x k) (negativeCurvatureArcTrialPoint (x k) (s k) (d k) a) ⊆ D) :
    f (negativeCurvatureArcTrialPoint (x k) (s k) (d k) a) - f (x k) -
        a * inner ℝ (s k) (gradient f (x k))
      =
        a ^ (2 : ℕ) *
          (inner ℝ (d k) (gradient f (x k)) +
            ∫ t in 0..1,
              (1 - t) *
                inner ℝ (s k + a • d k)
                  ((fderiv ℝ (gradient f) (x k + (t * a) • (s k + a • d k)))
                    (s k + a • d k))) := by
  let v : Point := s k + a • d k
  let Ht : ℝ → Point →L[ℝ] Point := fun t ↦
    fderiv ℝ (gradient f) (x k + (t * a) • v)
  have hsegment' : segment ℝ (x k) (x k + a • v) ⊆ D := by
    -- Normalize the extra arc to the Chapter 2 ray `x_k + a • v_k`.
    simpa [negativeCurvatureArcTrialPoint_eq_add_smul_perturbedDirection, v] using hsegment
  have hTaylor :
      f (negativeCurvatureArcTrialPoint (x k) (s k) (d k) a)
        =
          f (x k) + a * inner ℝ (gradient f (x k)) v
            + a ^ (2 : ℕ) *
              ∫ t in 0..1, (1 - t) * inner ℝ v ((Ht t) v) := by
    -- Apply the line-search Taylor formula to the normalized ray.
    simpa [LineSearch.profile_apply, Ht, v,
      negativeCurvatureArcTrialPoint_eq_add_smul_perturbedDirection]
      using
        (lineTaylorFormula_withIntegralHessianRemainder
          (D := D) f (x k) v a hD hsegment' hC2)
  have hpair_expand :
      inner ℝ (gradient f (x k)) v =
        inner ℝ (s k) (gradient f (x k)) + a * inner ℝ (d k) (gradient f (x k)) := by
    -- Expand the perturbed direction into the `s_k` and `a d_k` pieces.
    calc
      inner ℝ (gradient f (x k)) v = inner ℝ v (gradient f (x k)) := by
        rw [real_inner_comm]
      _ = inner ℝ (s k + a • d k) (gradient f (x k)) := by
        rfl
      _ = inner ℝ (s k) (gradient f (x k)) + inner ℝ (a • d k) (gradient f (x k)) := by
        rw [inner_add_left]
      _ = inner ℝ (s k) (gradient f (x k)) + a * inner ℝ (d k) (gradient f (x k)) := by
        simp
  -- Cancel the first-order `s_k` term to expose the fixed-scale second-order bracket.
  calc
    f (negativeCurvatureArcTrialPoint (x k) (s k) (d k) a) - f (x k) -
        a * inner ℝ (s k) (gradient f (x k))
        =
          (a * inner ℝ (gradient f (x k)) v
              + a ^ (2 : ℕ) * ∫ t in 0..1, (1 - t) * inner ℝ v ((Ht t) v))
            - a * inner ℝ (s k) (gradient f (x k)) := by
            linarith [hTaylor]
    _ =
        a ^ (2 : ℕ) *
          (inner ℝ (d k) (gradient f (x k)) +
            ∫ t in 0..1, (1 - t) * inner ℝ v ((Ht t) v)) := by
          rw [hpair_expand]
          ring

/-- Helper for Chapter03 Theorem 3.5.9: on a convergent nonstopping branch with stationary
limit, the pairings `⟪d k, ∇f (x k)⟫` converge to `0`. -/
private lemma directionGradientPairing_tendsto_zero_of_stationaryLimit
    {D : Set Point} {f : Point → ℝ} {x s d : ℕ → Point}
    {acceptedIndex : ℕ → ℕ} {x₀ xStar : Point} {ρ γ : ℝ}
    (hD : IsOpen D)
    (hC2 : ContDiffOn ℝ 2 f D)
    (hLevelSetCompact : IsCompact (negativeCurvatureLevelSet D f x₀))
    (hAlgorithm :
      IsNegativeCurvatureDirectionMethodExtraSequenceOn D f γ ρ x₀ x s d acceptedIndex)
    (hDirectionUnit :
      ∀ k,
        (∃ s' d' : Point, IsDescentPairAt f (x k) s' d') →
          ‖d k‖ = 1)
    (hStoppingTail :
      ∀ k,
        negativeCurvatureDirectionMethodExtraStopsAt f x k →
          ∀ t : ℕ, k ≤ t → x t = x k)
    (hNoStop : ¬ ∃ k, negativeCurvatureDirectionMethodExtraStopsAt f x k)
    (hx : Tendsto x atTop (nhds xStar))
    (hStationary : IsStationaryPoint f xStar) :
    Tendsto (fun k ↦ inner ℝ (d k) (gradient f (x k))) atTop (nhds 0) := by
  have hxStar_mem : xStar ∈ D :=
    (limit_memLevelSet_of_tendsto
      (hLevelSetCompact := hLevelSetCompact)
      (hAlgorithm := hAlgorithm)
      (hStoppingTail := hStoppingTail)
      (hx := hx)).1
  have hGradCont : ContinuousAt (gradient f) xStar := by
    -- The `C²` hypothesis gives continuity of `gradient f` at the limit point.
    have hfContDiffAt : ContDiffAt ℝ 1 f xStar :=
      (hC2.of_le (by norm_num)).contDiffAt (hD.mem_nhds hxStar_mem)
    have hfderivContDiffAt : ContDiffAt ℝ 0 (fderiv ℝ f) xStar :=
      hfContDiffAt.fderiv_right (by norm_num)
    have hgradContDiffAt :
        ContDiffAt ℝ 0 (((InnerProductSpace.toDual ℝ Point).symm) ∘ (fderiv ℝ f)) xStar := by
      exact
        (LinearIsometryEquiv.contDiff
          ((InnerProductSpace.toDual ℝ Point).symm)).contDiffAt.comp xStar
          hfderivContDiffAt
    change ContinuousAt (((InnerProductSpace.toDual ℝ Point).symm) ∘ (fderiv ℝ f)) xStar
    exact hgradContDiffAt.continuousAt
  have hGradTendsto :
      Tendsto (fun k ↦ gradient f (x k)) atTop (nhds (gradient f xStar)) :=
    hGradCont.tendsto.comp hx
  have hStationary' := hStationary
  rw [isStationaryPoint_iff] at hStationary'
  have hGradZero : gradient f xStar = 0 := hStationary'.1
  have hGradNormTendsto :
      Tendsto (fun k ↦ ‖gradient f (x k)‖) atTop (nhds 0) := by
    simpa [hGradZero] using hGradTendsto.norm
  have hActive : ∀ k, ∃ s' d' : Point, IsDescentPairAt f (x k) s' d' :=
    activeBranch_of_noStop hNoStop
  have hAbsBound :
      ∀ k, |inner ℝ (d k) (gradient f (x k))| ≤ ‖gradient f (x k)‖ := by
    intro k
    -- The unit-length normalization of `d k` turns Cauchy's inequality into the desired bound.
    calc
      |inner ℝ (d k) (gradient f (x k))|
          ≤ ‖d k‖ * ‖gradient f (x k)‖ := by
              simpa [Real.norm_eq_abs] using
                norm_inner_le_norm (𝕜 := ℝ) (d k) (gradient f (x k))
      _ = ‖gradient f (x k)‖ := by
            simp [hDirectionUnit k (hActive k)]
  have hAbsTendsto :
      Tendsto (fun k ↦ |inner ℝ (d k) (gradient f (x k))|) atTop (nhds 0) := by
    refine squeeze_zero ?_ hAbsBound hGradNormTendsto
    intro k
    positivity
  exact (tendsto_zero_iff_abs_tendsto_zero _).2 hAbsTendsto

/-- Helper for Chapter03 Theorem 3.5.9: once `s k` is eventually at most `β * a`, the frozen
perturbed directions `s k + a • d k` and their segment points satisfy the `O(a)` bounds used in
the fixed-scale Taylor comparison. -/
private lemma extraArc_fixedScalePerturbedDirection_eventually
    {f : Point → ℝ} {x s d : ℕ → Point} {a β : ℝ}
    (ha : 0 < a)
    (_hβ_nonneg : 0 ≤ β)
    (hβ_le_one : β ≤ 1)
    (hDirectionUnit :
      ∀ k,
        (∃ s' d' : Point, IsDescentPairAt f (x k) s' d') →
          ‖d k‖ = 1)
    (hNoStop : ¬ ∃ k, negativeCurvatureDirectionMethodExtraStopsAt f x k)
    (hsSmall :
      ∀ᶠ k in atTop, ‖s k‖ ≤ β * a) :
    ∀ᶠ k in atTop,
      ‖s k + a • d k‖ ≤ 2 * a ∧
        ∀ t ∈ Set.Icc (0 : ℝ) 1,
          dist (x k + (t * a) • (s k + a • d k)) (x k) ≤ 2 * a ^ (2 : ℕ) := by
  have hActive : ∀ k, ∃ s' d' : Point, IsDescentPairAt f (x k) s' d' :=
    activeBranch_of_noStop hNoStop
  filter_upwards [hsSmall] with k hkSmall
  constructor
  · -- The unit-length normalization of `d k` turns the fixed-scale perturbation into `O(a)`.
    calc
      ‖s k + a • d k‖ ≤ ‖s k‖ + ‖a • d k‖ := norm_add_le _ _
      _ = ‖s k‖ + a := by
            rw [norm_smul, Real.norm_of_nonneg ha.le, hDirectionUnit k (hActive k)]
            simp
      _ ≤ β * a + a := by gcongr
      _ ≤ 2 * a := by nlinarith
  · intro t ht
    have ht_nonneg : 0 ≤ t := ht.1
    have ht_le_one : t ≤ 1 := ht.2
    have hVec :
        ‖s k + a • d k‖ ≤ 2 * a := by
      calc
        ‖s k + a • d k‖ ≤ ‖s k‖ + ‖a • d k‖ := norm_add_le _ _
        _ = ‖s k‖ + a := by
              rw [norm_smul, Real.norm_of_nonneg ha.le, hDirectionUnit k (hActive k)]
              simp
        _ ≤ β * a + a := by gcongr
        _ ≤ 2 * a := by nlinarith
    -- The affine segment parameterization contributes one more factor of `a`.
    calc
      dist (x k + (t * a) • (s k + a • d k)) (x k)
          = ‖(t * a) • (s k + a • d k)‖ := by
              rw [dist_eq_norm]
              simp
      _ = (t * a) * ‖s k + a • d k‖ := by
            rw [norm_smul, Real.norm_of_nonneg (mul_nonneg ht_nonneg ha.le)]
      _ ≤ (1 * a) * (2 * a) := by
            gcongr
      _ = 2 * a ^ (2 : ℕ) := by ring

/-- Helper for Chapter03 Theorem 3.5.9: after dividing by the fixed scale `a`, the extra-arc
Taylor remainder separates into the vanishing gradient-pairing term, the nearby-Hessian integral,
and the frozen base-Hessian perturbation around `(1 / 2) * a^3 * hessianQuadraticAt`. -/
private lemma extraArc_secondOrderRemainder_integral_form
    {D : Set Point} {f : Point → ℝ} {x s d : ℕ → Point}
    (hD : IsOpen D)
    (hC2 : ContDiffOn ℝ 2 f D)
    (k : ℕ) {a : ℝ}
    (ha : 0 < a)
    (hsegment :
      segment ℝ (x k) (negativeCurvatureArcTrialPoint (x k) (s k) (d k) a) ⊆ D) :
    ((f (negativeCurvatureArcTrialPoint (x k) (s k) (d k) a) - f (x k) -
          a * inner ℝ (s k) (gradient f (x k))) / a)
        - (1 / 2 : ℝ) * a ^ (3 : ℕ) * hessianQuadraticAt f (x k) (d k)
      =
        a * inner ℝ (d k) (gradient f (x k))
          + (a *
              ∫ t in 0..1,
                (1 - t) *
                  inner ℝ (s k + a • d k)
                    (((fderiv ℝ (gradient f) (x k + (t * a) • (s k + a • d k))) -
                        fderiv ℝ (gradient f) (x k))
                      (s k + a • d k)))
          + (a / 2 : ℝ) *
              (inner ℝ (s k + a • d k)
                  ((fderiv ℝ (gradient f) (x k)) (s k + a • d k))
                - a ^ (2 : ℕ) * hessianQuadraticAt f (x k) (d k)) := by
  let v : Point := s k + a • d k
  let Hx : Point →L[ℝ] Point := fderiv ℝ (gradient f) (x k)
  let Ht : ℝ → Point →L[ℝ] Point := fun t ↦
    fderiv ℝ (gradient f) (x k + (t * a) • v)
  have ha_ne : a ≠ 0 := ha.ne'
  have hHess_cont : ContinuousOn (fun z ↦ fderiv ℝ (gradient f) z) D := by
    -- Rebuild Hessian continuity locally so the decomposition only depends on the current item.
    have hC1fderiv : ContDiffOn ℝ 1 (fderiv ℝ f) D := by
      simpa using hC2.fderiv_of_isOpen hD (by norm_num)
    have hC1grad : ContDiffOn ℝ 1 (gradient f) D := by
      change ContDiffOn ℝ 1
        (fun z ↦ (InnerProductSpace.toDual ℝ Point).symm (fderiv ℝ f z)) D
      exact (InnerProductSpace.toDual ℝ Point).symm.contDiff.comp_contDiffOn hC1fderiv
    exact hC1grad.continuousOn_fderiv_of_isOpen hD le_rfl
  have hHt_cont : ContinuousOn (fun t : ℝ ↦ Ht t) (Set.Icc (0 : ℝ) 1) := by
    -- Keep the Hessian field on the normalized extra-arc segment.
    refine hHess_cont.comp ?_ ?_
    · fun_prop
    · intro t ht
      exact hsegment <|
        negativeCurvatureArc_segmentPoint_mem x s d k a t ht
  have hdiffInt :
      IntervalIntegrable
        (fun t : ℝ ↦
          (1 - t) * inner ℝ v (((Ht t) - Hx) v))
        MeasureTheory.volume 0 1 := by
    -- The nearby-Hessian integrand is continuous on `[0,1]`, hence interval integrable.
    apply ContinuousOn.intervalIntegrable_of_Icc zero_le_one
    have hEval :
        ContinuousOn (fun t : ℝ ↦ (((Ht t) - Hx) v)) (Set.Icc (0 : ℝ) 1) := by
      exact ContinuousOn.clm_apply (hHt_cont.sub continuousOn_const) continuousOn_const
    exact (continuousOn_const.sub continuousOn_id).mul (continuousOn_const.inner hEval)
  have hconstInt :
      IntervalIntegrable
        (fun t : ℝ ↦
          (1 - t) * inner ℝ v (Hx v))
        MeasureTheory.volume 0 1 := by
    -- The frozen base-point Hessian contribution is constant in `t`.
    exact Continuous.intervalIntegrable (by fun_prop) 0 1
  have hquot :
      (f (negativeCurvatureArcTrialPoint (x k) (s k) (d k) a) - f (x k) -
          a * inner ℝ (s k) (gradient f (x k))) / a
        =
      a *
        (inner ℝ (d k) (gradient f (x k)) +
          ∫ t in 0..1, (1 - t) * inner ℝ v ((Ht t) v)) := by
    -- Divide the exact Taylor identity by the fixed positive scale `a`.
    rw [extraArc_taylor_formula hD hC2 k hsegment]
    rw [pow_two, mul_assoc]
    exact mul_div_cancel_left₀ (a * (inner ℝ (d k) (gradient f (x k)) +
      ∫ t in 0..1, (1 - t) * inner ℝ v ((Ht t) v))) ha_ne
  have hsplit :
      (∫ t in 0..1, (1 - t) * inner ℝ v ((Ht t) v))
        =
      (∫ t in 0..1, (1 - t) * inner ℝ v (((Ht t) - Hx) v))
        +
      ∫ t in 0..1, (1 - t) * inner ℝ v (Hx v) := by
    -- Split the Hessian integrand into the nearby variation and the frozen base-point term.
    calc
      (∫ t in 0..1, (1 - t) * inner ℝ v ((Ht t) v))
          =
        ∫ t in 0..1,
          ((1 - t) * inner ℝ v (((Ht t) - Hx) v) +
            (1 - t) * inner ℝ v (Hx v)) := by
              apply intervalIntegral.integral_congr
              intro t ht
              calc
                (1 - t) * inner ℝ v ((Ht t) v)
                    = (1 - t) * inner ℝ v ((((Ht t) - Hx) v) + Hx v) := by
                        simp [Ht, Hx, sub_eq_add_neg, add_assoc]
                _ = (1 - t) * inner ℝ v (((Ht t) - Hx) v) +
                      (1 - t) * inner ℝ v (Hx v) := by
                        rw [inner_add_right, mul_add]
      _ =
        (∫ t in 0..1, (1 - t) * inner ℝ v (((Ht t) - Hx) v))
          + ∫ t in 0..1, (1 - t) * inner ℝ v (Hx v) := by
            rw [intervalIntegral.integral_add hdiffInt hconstInt]
  have hconst :
      ∫ t in 0..1, (1 - t) * inner ℝ v (Hx v)
        =
      (1 / 2 : ℝ) * inner ℝ v (Hx v) := by
    let c : ℝ := inner ℝ v (Hx v)
    -- Factor the constant Hessian contribution through the scalar weight integral.
    calc
      ∫ t in 0..1, (1 - t) * inner ℝ v (Hx v)
          = ∫ t in 0..1, c * (1 - t : ℝ) := by
              apply intervalIntegral.integral_congr
              intro t ht
              simp [c, mul_comm]
      _ = c * ∫ t in 0..1, (1 - t : ℝ) := by
            rw [intervalIntegral.integral_const_mul]
      _ = c * (1 / 2 : ℝ) := by
            rw [negativeCurvature_weightIntegral_one_sub]
      _ = (1 / 2 : ℝ) * inner ℝ v (Hx v) := by
            simp [c, mul_comm]
  let I : ℝ :=
    ∫ t in 0..1, (1 - t) * inner ℝ v (((Ht t) - Hx) v)
  let Q : ℝ := inner ℝ v (Hx v)
  have hownerForm :
      a * (inner ℝ (d k) (gradient f (x k)) + (I + (1 / 2 : ℝ) * Q)) -
          (1 / 2 : ℝ) * a ^ (3 : ℕ) * hessianQuadraticAt f (x k) (d k)
        =
      a * inner ℝ (d k) (gradient f (x k)) + a * I +
        (a / 2 : ℝ) * (Q - a ^ (2 : ℕ) * hessianQuadraticAt f (x k) (d k)) := by
    -- Package the already-separated scalar pieces into the final owner form.
    dsimp [I, Q]
    ring
  -- Route correction: keep the quotient in the owner spelling `v = s k + a • d k`,
  -- then separate the nearby-Hessian and frozen-Hessian pieces exactly once.
  calc
    ((f (negativeCurvatureArcTrialPoint (x k) (s k) (d k) a) - f (x k) -
          a * inner ℝ (s k) (gradient f (x k))) / a)
        - (1 / 2 : ℝ) * a ^ (3 : ℕ) * hessianQuadraticAt f (x k) (d k)
        =
      a *
          (inner ℝ (d k) (gradient f (x k)) +
            ∫ t in 0..1, (1 - t) * inner ℝ v ((Ht t) v))
        - (1 / 2 : ℝ) * a ^ (3 : ℕ) * hessianQuadraticAt f (x k) (d k) := by
          rw [hquot]
    _ =
      a *
          (inner ℝ (d k) (gradient f (x k)) +
            ((∫ t in 0..1, (1 - t) * inner ℝ v (((Ht t) - Hx) v)) +
              ∫ t in 0..1, (1 - t) * inner ℝ v (Hx v)))
        - (1 / 2 : ℝ) * a ^ (3 : ℕ) * hessianQuadraticAt f (x k) (d k) := by
          rw [hsplit]
    _ =
      a *
          (inner ℝ (d k) (gradient f (x k)) +
            ((∫ t in 0..1, (1 - t) * inner ℝ v (((Ht t) - Hx) v)) +
              (1 / 2 : ℝ) * inner ℝ v (Hx v)))
        - (1 / 2 : ℝ) * a ^ (3 : ℕ) * hessianQuadraticAt f (x k) (d k) := by
          rw [hconst]
    _ =
      a * inner ℝ (d k) (gradient f (x k))
        + (a *
            ∫ t in 0..1,
              (1 - t) *
                inner ℝ (s k + a • d k)
                  (((fderiv ℝ (gradient f) (x k + (t * a) • (s k + a • d k))) -
                      fderiv ℝ (gradient f) (x k))
                    (s k + a • d k)))
        + (a / 2 : ℝ) *
            (inner ℝ (s k + a • d k)
                ((fderiv ℝ (gradient f) (x k)) (s k + a • d k))
              - a ^ (2 : ℕ) * hessianQuadraticAt f (x k) (d k)) := by
          simpa [I, Q, v, Hx, Ht, add_assoc] using hownerForm

/-- Helper for Chapter03 Theorem 3.5.9: if `‖s k‖` is at most `β * a`, then the frozen
base-point Hessian perturbation on the owner quotient surface is `O((β² + 2β) a³)`. -/
private lemma extraArc_baseQuadraticDeviation_le_of_stepRatio
    {f : Point → ℝ} {x s d : ℕ → Point}
    (k : ℕ) {a β M : ℝ}
    (ha : 0 < a)
    (hβ_nonneg : 0 ≤ β)
    (hsSmall : ‖s k‖ ≤ β * a)
    (hdUnit : ‖d k‖ = 1)
    (hHessBound : ‖fderiv ℝ (gradient f) (x k)‖ ≤ M) :
    |(a / 2 : ℝ) *
        (inner ℝ (s k + a • d k)
            ((fderiv ℝ (gradient f) (x k)) (s k + a • d k))
          - a ^ (2 : ℕ) * hessianQuadraticAt f (x k) (d k))|
      ≤ ((M / 2 : ℝ) * (β ^ (2 : ℕ) + 2 * β)) * a ^ (3 : ℕ) := by
  let v : Point := s k + a • d k
  let Hx : Point →L[ℝ] Point := fderiv ℝ (gradient f) (x k)
  have hM_nonneg : 0 ≤ M := le_trans (norm_nonneg _) hHessBound
  have hsd :
      |inner ℝ (s k) (Hx (s k))| ≤ M * β ^ (2 : ℕ) * a ^ (2 : ℕ) := by
    -- The pure `s_k` contribution is quadratic in the small ratio `‖s k‖ / a`.
    calc
      |inner ℝ (s k) (Hx (s k))|
          ≤ ‖s k‖ * ‖Hx (s k)‖ := by
              simpa [Real.norm_eq_abs] using
                (norm_inner_le_norm (𝕜 := ℝ) (s k) (Hx (s k)))
      _ ≤ ‖s k‖ * (‖Hx‖ * ‖s k‖) := by
            gcongr
            exact Hx.le_opNorm (s k)
      _ ≤ (β * a) * (M * (β * a)) := by
            gcongr
      _ = M * β ^ (2 : ℕ) * a ^ (2 : ℕ) := by
            ring
  have hcrossLeft :
      |inner ℝ (s k) (Hx (d k))| ≤ M * β * a := by
    -- One mixed term uses the small ratio once and the unit direction once.
    calc
      |inner ℝ (s k) (Hx (d k))|
          ≤ ‖s k‖ * ‖Hx (d k)‖ := by
              simpa [Real.norm_eq_abs] using
                (norm_inner_le_norm (𝕜 := ℝ) (s k) (Hx (d k)))
      _ ≤ ‖s k‖ * (‖Hx‖ * ‖d k‖) := by
            gcongr
            exact Hx.le_opNorm (d k)
      _ = ‖s k‖ * ‖Hx‖ := by
            rw [hdUnit]
            ring
      _ ≤ (β * a) * M := by
            gcongr
      _ = M * β * a := by
            ring
  have hcrossRight :
      |inner ℝ (d k) (Hx (s k))| ≤ M * β * a := by
    -- The symmetric mixed term has the same bound.
    calc
      |inner ℝ (d k) (Hx (s k))|
          ≤ ‖d k‖ * ‖Hx (s k)‖ := by
              simpa [Real.norm_eq_abs] using
                (norm_inner_le_norm (𝕜 := ℝ) (d k) (Hx (s k)))
      _ ≤ ‖d k‖ * (‖Hx‖ * ‖s k‖) := by
            gcongr
            exact Hx.le_opNorm (s k)
      _ = ‖Hx‖ * ‖s k‖ := by
            rw [hdUnit]
            ring
      _ ≤ M * (β * a) := by
            gcongr
      _ = M * β * a := by
            ring
  have hcrossLeftScaled :
      |a * inner ℝ (s k) (Hx (d k))| ≤ a * (M * β * a) := by
    rw [abs_mul, abs_of_nonneg ha.le]
    exact mul_le_mul_of_nonneg_left hcrossLeft ha.le
  have hcrossRightScaled :
      |a * inner ℝ (d k) (Hx (s k))| ≤ a * (M * β * a) := by
    rw [abs_mul, abs_of_nonneg ha.le]
    exact mul_le_mul_of_nonneg_left hcrossRight ha.le
  have hexpand :
      inner ℝ v (Hx v) - a ^ (2 : ℕ) * hessianQuadraticAt f (x k) (d k)
        =
      inner ℝ (s k) (Hx (s k))
        + a * inner ℝ (s k) (Hx (d k))
        + a * inner ℝ (d k) (Hx (s k)) := by
    -- Route correction: expand around `v = s_k + a d_k` once, then cancel the `a² d_k` term.
    calc
      inner ℝ v (Hx v) - a ^ (2 : ℕ) * hessianQuadraticAt f (x k) (d k)
          =
        (inner ℝ (s k) (Hx (s k))
          + a * inner ℝ (s k) (Hx (d k))
          + a * inner ℝ (d k) (Hx (s k))
          + a ^ (2 : ℕ) * hessianQuadraticAt f (x k) (d k))
          - a ^ (2 : ℕ) * hessianQuadraticAt f (x k) (d k) := by
              change
                inner ℝ (s k + a • d k) ((fderiv ℝ (gradient f) (x k)) (s k + a • d k))
                    - a ^ (2 : ℕ) * hessianQuadraticAt f (x k) (d k)
                  =
                (inner ℝ (s k) (Hx (s k))
                  + a * inner ℝ (s k) (Hx (d k))
                  + a * inner ℝ (d k) (Hx (s k))
                  + a ^ (2 : ℕ) * hessianQuadraticAt f (x k) (d k))
                  - a ^ (2 : ℕ) * hessianQuadraticAt f (x k) (d k)
              rw [hessianQuadraticAt, hessianAt, Hx.map_add, Hx.map_smul, inner_add_left,
                inner_add_right, inner_add_right]
              rw [real_inner_smul_left, real_inner_smul_right, real_inner_smul_left,
                real_inner_smul_right]
              ring
      _ =
        inner ℝ (s k) (Hx (s k))
          + a * inner ℝ (s k) (Hx (d k))
          + a * inner ℝ (d k) (Hx (s k)) := by
              ring
  have hdiff :
      |inner ℝ v (Hx v) - a ^ (2 : ℕ) * hessianQuadraticAt f (x k) (d k)|
        ≤ (M * β ^ (2 : ℕ) + 2 * (M * β)) * a ^ (2 : ℕ) := by
    -- Triangle inequality reduces the perturbation to the three algebraic pieces above.
    calc
      |inner ℝ v (Hx v) - a ^ (2 : ℕ) * hessianQuadraticAt f (x k) (d k)|
          =
        |inner ℝ (s k) (Hx (s k))
          + (a * inner ℝ (s k) (Hx (d k))
              + a * inner ℝ (d k) (Hx (s k)))| := by
              rw [hexpand]
              ring_nf
      _ ≤
        |inner ℝ (s k) (Hx (s k))|
          + |a * inner ℝ (s k) (Hx (d k))
              + a * inner ℝ (d k) (Hx (s k))| := by
              exact abs_add_le _ _
      _ ≤
        |inner ℝ (s k) (Hx (s k))|
          + (|a * inner ℝ (s k) (Hx (d k))|
              + |a * inner ℝ (d k) (Hx (s k))|) := by
              gcongr
              exact abs_add_le _ _
      _ ≤
        (M * β ^ (2 : ℕ) * a ^ (2 : ℕ))
          + (a * (M * β * a) + a * (M * β * a)) := by
              exact add_le_add hsd (add_le_add hcrossLeftScaled hcrossRightScaled)
      _ = (M * β ^ (2 : ℕ) + 2 * (M * β)) * a ^ (2 : ℕ) := by
            ring
  have hscaled :
      |(a / 2 : ℝ) *
          (inner ℝ v (Hx v) - a ^ (2 : ℕ) * hessianQuadraticAt f (x k) (d k))|
        ≤ ((M / 2 : ℝ) * (β ^ (2 : ℕ) + 2 * β)) * a ^ (3 : ℕ) := by
    -- The front factor `a / 2` converts the `a²` estimate into the desired `a³` scale.
    calc
      |(a / 2 : ℝ) * (inner ℝ v (Hx v) - a ^ (2 : ℕ) * hessianQuadraticAt f (x k) (d k))|
          = (a / 2 : ℝ) *
              |inner ℝ v (Hx v) - a ^ (2 : ℕ) * hessianQuadraticAt f (x k) (d k)| := by
              rw [abs_mul, abs_of_nonneg (by positivity)]
      _ ≤ (a / 2 : ℝ) * ((M * β ^ (2 : ℕ) + 2 * (M * β)) * a ^ (2 : ℕ)) := by
            gcongr
      _ = ((M / 2 : ℝ) * (β ^ (2 : ℕ) + 2 * β)) * a ^ (3 : ℕ) := by
            ring
  simpa [v, Hx] using hscaled

/-- Helper for Chapter03 Theorem 3.5.9: if the Hessian field is uniformly `ε`-close to its
base value along the frozen extra-arc segment, then the nearby-Hessian integral contributes at
most `2 ε a³` to the normalized second-order remainder. -/
private lemma extraArc_nearbyHessianIntegral_le_of_closeness
    {D : Set Point} {f : Point → ℝ} {x s d : ℕ → Point}
    (hD : IsOpen D)
    (hC2 : ContDiffOn ℝ 2 f D)
    (k : ℕ) {a ε : ℝ}
    (ha : 0 < a)
    (hsegment :
      segment ℝ (x k) (negativeCurvatureArcTrialPoint (x k) (s k) (d k) a) ⊆ D)
    (hVec : ‖s k + a • d k‖ ≤ 2 * a)
    (hClose :
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        ‖fderiv ℝ (gradient f) (x k + (t * a) • (s k + a • d k))
            - fderiv ℝ (gradient f) (x k)‖ ≤ ε) :
    |a *
        ∫ t in 0..1,
          (1 - t) *
            inner ℝ (s k + a • d k)
              (((fderiv ℝ (gradient f) (x k + (t * a) • (s k + a • d k))) -
                  fderiv ℝ (gradient f) (x k))
                (s k + a • d k))|
      ≤ 2 * ε * a ^ (3 : ℕ) := by
  let v : Point := s k + a • d k
  let Hx : Point →L[ℝ] Point := fderiv ℝ (gradient f) (x k)
  let Ht : ℝ → Point →L[ℝ] Point := fun t ↦
    fderiv ℝ (gradient f) (x k + (t * a) • v)
  have hε_nonneg : 0 ≤ ε := by
    have hzero := hClose 0 (by simp)
    exact le_trans (norm_nonneg _) hzero
  have hHess_cont : ContinuousOn (fun z ↦ fderiv ℝ (gradient f) z) D := by
    -- Rebuild Hessian continuity locally so the estimate stays item-local.
    have hC1fderiv : ContDiffOn ℝ 1 (fderiv ℝ f) D := by
      simpa using hC2.fderiv_of_isOpen hD (by norm_num)
    have hC1grad : ContDiffOn ℝ 1 (gradient f) D := by
      change ContDiffOn ℝ 1
        (fun z ↦ (InnerProductSpace.toDual ℝ Point).symm (fderiv ℝ f z)) D
      exact (InnerProductSpace.toDual ℝ Point).symm.contDiff.comp_contDiffOn hC1fderiv
    exact hC1grad.continuousOn_fderiv_of_isOpen hD le_rfl
  have hHt_cont : ContinuousOn (fun t : ℝ ↦ Ht t) (Set.Icc (0 : ℝ) 1) := by
    -- Keep the Hessian field on the frozen extra-arc segment.
    refine hHess_cont.comp ?_ ?_
    · fun_prop
    · intro t ht
      exact hsegment <| negativeCurvatureArc_segmentPoint_mem x s d k a t ht
  have hF_cont :
      ContinuousOn
        (fun t : ℝ ↦ (1 - t) * inner ℝ v (((Ht t) - Hx) v))
        (Set.Icc (0 : ℝ) 1) := by
    -- The nearby-Hessian integrand is continuous on `[0,1]`.
    have hEval :
        ContinuousOn (fun t : ℝ ↦ (((Ht t) - Hx) v)) (Set.Icc (0 : ℝ) 1) := by
      exact ContinuousOn.clm_apply (hHt_cont.sub continuousOn_const) continuousOn_const
    exact (continuousOn_const.sub continuousOn_id).mul (continuousOn_const.inner hEval)
  have hAbsInt :
      IntervalIntegrable
        (fun t : ℝ ↦ |(1 - t) * inner ℝ v (((Ht t) - Hx) v)|)
        MeasureTheory.volume 0 1 := by
    -- Absolute values preserve continuity, hence interval integrability.
    apply ContinuousOn.intervalIntegrable_of_Icc zero_le_one
    exact hF_cont.abs
  have hBoundInt :
      IntervalIntegrable
        (fun t : ℝ ↦ (1 - t) * (ε * (2 * a) ^ (2 : ℕ)))
        MeasureTheory.volume 0 1 := by
    -- The comparison function is a scalar multiple of the fixed weight `1 - t`.
    exact Continuous.intervalIntegrable (by fun_prop) 0 1
  have hpointBound :
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        |(1 - t) * inner ℝ v (((Ht t) - Hx) v)|
          ≤ (1 - t) * (ε * (2 * a) ^ (2 : ℕ)) := by
    intro t ht
    have ht_weight_nonneg : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
    have hinner :
        |inner ℝ v (((Ht t) - Hx) v)| ≤ ε * (2 * a) ^ (2 : ℕ) := by
      calc
        |inner ℝ v (((Ht t) - Hx) v)|
            ≤ ‖v‖ * ‖((Ht t) - Hx) v‖ := by
                simpa [Real.norm_eq_abs] using
                  (norm_inner_le_norm (𝕜 := ℝ) v (((Ht t) - Hx) v))
        _ ≤ ‖v‖ * (‖Ht t - Hx‖ * ‖v‖) := by
              gcongr
              exact (Ht t - Hx).le_opNorm v
        _ ≤ (2 * a) * (‖Ht t - Hx‖ * ‖v‖) := by
              gcongr
        _ ≤ (2 * a) * (ε * ‖v‖) := by
              gcongr
              exact hClose t ht
        _ ≤ (2 * a) * (ε * (2 * a)) := by
              gcongr
        _ = ε * (2 * a) ^ (2 : ℕ) := by
              ring
    calc
      |(1 - t) * inner ℝ v (((Ht t) - Hx) v)|
          = |1 - t| * |inner ℝ v (((Ht t) - Hx) v)| := by
              rw [abs_mul]
      _ = (1 - t) * |inner ℝ v (((Ht t) - Hx) v)| := by
            rw [abs_of_nonneg ht_weight_nonneg]
      _ ≤ (1 - t) * (ε * (2 * a) ^ (2 : ℕ)) := by
            exact mul_le_mul_of_nonneg_left hinner ht_weight_nonneg
  have hmono :
      ∫ t in 0..1, |(1 - t) * inner ℝ v (((Ht t) - Hx) v)|
        ≤ ∫ t in 0..1, (1 - t) * (ε * (2 * a) ^ (2 : ℕ)) := by
    -- Compare the absolute integrand with its uniform scalar upper bound.
    exact intervalIntegral.integral_mono_on zero_le_one hAbsInt hBoundInt hpointBound
  have hweight :
      ∫ t in 0..1, (1 - t) * (ε * (2 * a) ^ (2 : ℕ))
        = (ε * (2 * a) ^ (2 : ℕ)) * (1 / 2 : ℝ) := by
    -- Factor the scalar bound through the standard weight integral.
    calc
      ∫ t in 0..1, (1 - t) * (ε * (2 * a) ^ (2 : ℕ))
          = ∫ t in 0..1, (ε * (2 * a) ^ (2 : ℕ)) * (1 - t : ℝ) := by
              apply intervalIntegral.integral_congr
              intro t ht
              ring
      _ = (ε * (2 * a) ^ (2 : ℕ)) * ∫ t in 0..1, (1 - t : ℝ) := by
            rw [intervalIntegral.integral_const_mul]
      _ = (ε * (2 * a) ^ (2 : ℕ)) * (1 / 2 : ℝ) := by
            rw [negativeCurvature_weightIntegral_one_sub]
  calc
    |a *
        ∫ t in 0..1,
          (1 - t) *
            inner ℝ (s k + a • d k)
              (((fderiv ℝ (gradient f) (x k + (t * a) • (s k + a • d k))) -
                  fderiv ℝ (gradient f) (x k))
                (s k + a • d k))|
        =
      a *
        |∫ t in 0..1, (1 - t) * inner ℝ v (((Ht t) - Hx) v)| := by
          rw [abs_mul, abs_of_nonneg ha.le]
    _ ≤
      a * ∫ t in 0..1, |(1 - t) * inner ℝ v (((Ht t) - Hx) v)| := by
          gcongr
          exact intervalIntegral.abs_integral_le_integral_abs zero_le_one
    _ ≤ a * ∫ t in 0..1, (1 - t) * (ε * (2 * a) ^ (2 : ℕ)) := by
          exact mul_le_mul_of_nonneg_left hmono ha.le
    _ = a * ((ε * (2 * a) ^ (2 : ℕ)) * (1 / 2 : ℝ)) := by
          rw [hweight]
    _ = 2 * ε * a ^ (3 : ℕ) := by
          ring

/-- Helper for Chapter03 Theorem 3.5.9: on a convergent nonstopping branch with stationary
limit, one fixed exponent is eventually accepted by the extra Armijo test. -/
private lemma extraArc_accepts_fixedExponent_eventually_of_convergent_noStop
    {D : Set Point} {f : Point → ℝ} {x s d : ℕ → Point}
    {acceptedIndex : ℕ → ℕ} {x₀ xStar : Point} {ρ γ c₂ : ℝ}
    (hD : IsOpen D)
    (hC2 : ContDiffOn ℝ 2 f D)
    (hLevelSetCompact : IsCompact (negativeCurvatureLevelSet D f x₀))
    (hs_bounded : Bornology.IsBounded (Set.range s))
    (hd_bounded : Bornology.IsBounded (Set.range d))
    (hAlgorithm :
      IsNegativeCurvatureDirectionMethodExtraSequenceOn D f γ ρ x₀ x s d acceptedIndex)
    (hc₂ : 0 < c₂)
    (hDirectionUnit :
      ∀ k,
        (∃ s' d' : Point, IsDescentPairAt f (x k) s' d') →
          ‖d k‖ = 1)
    (hCurvatureUpperBound :
      ∀ k,
        (∃ s' d' : Point, IsDescentPairAt f (x k) s' d') →
          hessianQuadraticAt f (x k) (d k) ≤ -c₂ * ‖d k‖ ^ 2)
    (hStoppingTail :
      ∀ k,
        negativeCurvatureDirectionMethodExtraStopsAt f x k →
          ∀ t : ℕ, k ≤ t → x t = x k)
    (hNoStop : ¬ ∃ k, negativeCurvatureDirectionMethodExtraStopsAt f x k)
    (_hx : Tendsto x atTop (nhds xStar))
    (_hStationary : IsStationaryPoint f xStar)
    (hsTendstoZero : Tendsto s atTop (nhds 0))
    (hPairingTendstoZero :
      Tendsto (fun k ↦ inner ℝ (d k) (gradient f (x k))) atTop (nhds 0)) :
    ∃ J, ∀ᶠ k in atTop, negativeCurvatureArcAccepts f (x k) (s k) (d k) γ ρ J := by
  have hActive : ∀ k, ∃ s' d' : Point, IsDescentPairAt f (x k) s' d' :=
    activeBranch_of_noStop hNoStop
  obtain ⟨M, hM_nonneg, hM_bound⟩ :=
    negativeCurvature_hessian_bound_on_levelSet
      (D := D) (f := f) (x₀ := x₀) hD hC2 hLevelSetCompact
  let errorBudget : ℝ := ((1 - ρ) * c₂) / 8
  have hErrorBudget_pos : 0 < errorBudget := by
    dsimp [errorBudget]
    have hOneSubRho : 0 < 1 - ρ := sub_pos.mpr hAlgorithm.rho_mem.2
    positivity
  let β : ℝ := min 1 (errorBudget / (3 * (M + 1)))
  have hβ_pos : 0 < β := by
    dsimp [β]
    refine lt_min zero_lt_one ?_
    have hDen_pos : 0 < 3 * (M + 1) := by nlinarith
    exact div_pos hErrorBudget_pos hDen_pos
  have hβ_nonneg : 0 ≤ β := hβ_pos.le
  have hβ_le_one : β ≤ 1 := by
    dsimp [β]
    exact min_le_left _ _
  have hβ_le_ratio : β ≤ errorBudget / (3 * (M + 1)) := by
    dsimp [β]
    exact min_le_right _ _
  have hBaseCoeff_le :
      (M / 2 : ℝ) * (β ^ (2 : ℕ) + 2 * β) ≤ errorBudget := by
    have hBetaShape : β ^ (2 : ℕ) + 2 * β ≤ 3 * β := by
      nlinarith [hβ_nonneg, hβ_le_one]
    have hStep1 :
        (M / 2 : ℝ) * (β ^ (2 : ℕ) + 2 * β) ≤ (M / 2 : ℝ) * (3 * β) := by
      gcongr
    have hStep2 :
        (M / 2 : ℝ) * (3 * β) ≤ (M / 2 : ℝ) * (3 * (errorBudget / (3 * (M + 1)))) := by
      gcongr
    have hStep3 :
        (M / 2 : ℝ) * (3 * (errorBudget / (3 * (M + 1)))) ≤ errorBudget := by
      have hDen_pos : 0 < 3 * (M + 1) := by nlinarith
      have hMfrac :
          (M / 2 : ℝ) * (3 / (3 * (M + 1))) ≤ 1 := by
        have hMhalf : M / (2 * (M + 1)) ≤ 1 := by
          have hM1_pos : 0 < M + 1 := by linarith
          have hMul :
              M ≤ 2 * (M + 1) := by nlinarith
          exact (div_le_iff₀ (show 0 < 2 * (M + 1) by nlinarith)).2
            (by simpa [two_mul, mul_assoc, mul_left_comm, mul_comm] using hMul)
        simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hMhalf
      calc
        (M / 2 : ℝ) * (3 * (errorBudget / (3 * (M + 1))))
            = ((M / 2 : ℝ) * (3 / (3 * (M + 1)))) * errorBudget := by
                ring
        _ ≤ 1 * errorBudget := by
              gcongr
        _ = errorBudget := by ring
    exact le_trans hStep1 (le_trans hStep2 hStep3)
  obtain ⟨δStep, hδStep_pos, R, hR_nonneg, hstep⟩ :=
    extraArc_smallStepControl
      hD hLevelSetCompact hs_bounded hd_bounded hAlgorithm hStoppingTail
  obtain ⟨δH, hδH_pos, hnear⟩ :=
    negativeCurvature_hessianField_near_levelSet
      (D := D) (f := f) (x₀ := x₀) hD hC2 hLevelSetCompact errorBudget hErrorBudget_pos
  let δa : ℝ := min δStep (min 1 (δH / 2))
  have hδa_pos : 0 < δa := by
    dsimp [δa]
    refine lt_min hδStep_pos ?_
    exact lt_min zero_lt_one (half_pos hδH_pos)
  have hpow :
      Tendsto (fun n : ℕ ↦ γ ^ n) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (le_of_lt hAlgorithm.gamma_mem.1) hAlgorithm.gamma_mem.2
  rw [Metric.tendsto_nhds] at hpow
  have hpow_eventually : ∀ᶠ m in atTop, γ ^ m < δa := by
    refine (hpow δa hδa_pos).mono ?_
    intro m hm
    have hm' : |γ ^ m| < δa := by
      simpa [Real.dist_eq] using hm
    simpa [abs_of_nonneg (pow_nonneg hAlgorithm.gamma_mem.1.le _)] using hm'
  obtain ⟨J, hJtail⟩ := Filter.eventually_atTop.1 hpow_eventually
  set a : ℝ := γ ^ J with ha
  have ha_pos : 0 < a := by
    simpa [ha] using pow_pos hAlgorithm.gamma_mem.1 J
  have ha_le_δa : a ≤ δa := (hJtail J le_rfl).le
  have ha_le_δStep : a ≤ δStep := by
    exact le_trans ha_le_δa (by dsimp [δa]; exact min_le_left _ _)
  have ha_le_one : a ≤ 1 := by
    exact le_trans ha_le_δa (by dsimp [δa]; exact le_trans (min_le_right _ _) (min_le_left _ _))
  have ha_le_δH_half : a ≤ δH / 2 := by
    exact le_trans ha_le_δa (by dsimp [δa]; exact le_trans (min_le_right _ _) (min_le_right _ _))
  have hTwoASq_le_δH : 2 * a ^ (2 : ℕ) ≤ δH := by
    have hsq_le : a ^ (2 : ℕ) ≤ a := by
      nlinarith [ha_pos.le, ha_le_one]
    calc
      2 * a ^ (2 : ℕ) ≤ 2 * a := by
            gcongr
      _ ≤ δH := by
            nlinarith
  have hPow4 : γ ^ (4 * J) = a ^ (4 : ℕ) := by
    rw [ha, Nat.mul_comm, pow_mul]
  have hsNormTendsto :
      Tendsto (fun k ↦ ‖s k‖) atTop (nhds 0) := by
    simpa using hsTendstoZero.norm
  have hsSmall :
      ∀ᶠ k in atTop, ‖s k‖ ≤ β * a := by
    have hβa_pos : 0 < β * a := mul_pos hβ_pos ha_pos
    refine (hsNormTendsto.eventually (Iio_mem_nhds hβa_pos)).mono ?_
    intro k hk
    exact hk.le
  have hVecEventual :
      ∀ᶠ k in atTop,
        ‖s k + a • d k‖ ≤ 2 * a ∧
          ∀ t ∈ Set.Icc (0 : ℝ) 1,
            dist (x k + (t * a) • (s k + a • d k)) (x k) ≤ 2 * a ^ (2 : ℕ) :=
    extraArc_fixedScalePerturbedDirection_eventually
      ha_pos hβ_nonneg hβ_le_one hDirectionUnit hNoStop hsSmall
  have hPairAbsTendsto :
      Tendsto (fun k ↦ |inner ℝ (d k) (gradient f (x k))|) atTop (nhds 0) := by
    simpa [Real.norm_eq_abs] using hPairingTendstoZero.norm
  have hPairSmall :
      ∀ᶠ k in atTop, |inner ℝ (d k) (gradient f (x k))| ≤ errorBudget * a ^ (2 : ℕ) := by
    have hTargetPos : 0 < errorBudget * a ^ (2 : ℕ) := by
      positivity
    refine (hPairAbsTendsto.eventually (Iio_mem_nhds hTargetPos)).mono ?_
    intro k hk
    exact hk.le
  refine ⟨J, ?_⟩
  filter_upwards [hsSmall, hVecEventual, hPairSmall] with k hkSmall hkVec hkPair
  have hk_level :
      x k ∈ negativeCurvatureLevelSet D f x₀ :=
    extraIterates_memLevelSet hAlgorithm hStoppingTail k
  have hkActive := hActive k
  have hPair : IsDescentPairAt f (x k) (s k) (d k) :=
    (hAlgorithm.continuesAt k hkActive).1
  have hdUnit : ‖d k‖ = 1 := hDirectionUnit k hkActive
  have hInner_nonpos :
      inner ℝ (s k) (gradient f (x k)) ≤ 0 :=
    IsDescentPairAt.inner_left_nonpos hPair
  have hCurv :
      hessianQuadraticAt f (x k) (d k) ≤ -c₂ := by
    simpa [hdUnit] using hCurvatureUpperBound k hkActive
  have hHx_norm :
      ‖fderiv ℝ (gradient f) (x k)‖ ≤ M :=
    hM_bound hk_level
  rcases hstep k ha_pos.le ha_le_δStep with ⟨hsegment, hsmallBound⟩
  have hClose :
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        ‖fderiv ℝ (gradient f) (x k + (t * a) • (s k + a • d k))
            - fderiv ℝ (gradient f) (x k)‖ ≤ errorBudget := by
    intro t ht
    exact hnear hk_level (le_trans (hkVec.2 t ht) hTwoASq_le_δH)
  let pairTerm : ℝ := a * inner ℝ (d k) (gradient f (x k))
  let nearTerm : ℝ :=
    a *
      ∫ t in 0..1,
        (1 - t) *
          inner ℝ (s k + a • d k)
            (((fderiv ℝ (gradient f) (x k + (t * a) • (s k + a • d k))) -
                fderiv ℝ (gradient f) (x k))
              (s k + a • d k))
  let baseTerm : ℝ :=
    (a / 2 : ℝ) *
      (inner ℝ (s k + a • d k)
          ((fderiv ℝ (gradient f) (x k)) (s k + a • d k))
        - a ^ (2 : ℕ) * hessianQuadraticAt f (x k) (d k))
  have hPairBudget :
      |pairTerm| ≤ errorBudget * a ^ (3 : ℕ) := by
    -- The frozen gradient-pairing term is `o(a³)` because the pairing is `o(a²)`.
    calc
      |pairTerm|
          = |a * inner ℝ (d k) (gradient f (x k))| := by
              simp [pairTerm]
      _
          = a * |inner ℝ (d k) (gradient f (x k))| := by
              rw [abs_mul, abs_of_nonneg ha_pos.le]
      _ ≤ a * (errorBudget * a ^ (2 : ℕ)) := by
            gcongr
      _ = errorBudget * a ^ (3 : ℕ) := by
            ring
  have hNearBudget :
      |nearTerm| ≤ (2 : ℝ) * errorBudget * a ^ (3 : ℕ) := by
    -- The nearby-Hessian integral is controlled by the continuity radius along the frozen segment.
    simpa [nearTerm] using
      (extraArc_nearbyHessianIntegral_le_of_closeness
        hD hC2 k ha_pos hsegment hkVec.1 hClose)
  have hBaseBudget :
      |baseTerm| ≤ errorBudget * a ^ (3 : ℕ) := by
    -- The frozen base-point Hessian perturbation is controlled by the small ratio `‖s k‖ / a`.
    calc
      |baseTerm|
          = |(a / 2 : ℝ) *
              (inner ℝ (s k + a • d k)
                  ((fderiv ℝ (gradient f) (x k)) (s k + a • d k))
                - a ^ (2 : ℕ) * hessianQuadraticAt f (x k) (d k))| := by
              simp [baseTerm]
      _
          ≤ ((M / 2 : ℝ) * (β ^ (2 : ℕ) + 2 * β)) * a ^ (3 : ℕ) := by
              exact extraArc_baseQuadraticDeviation_le_of_stepRatio
                (k := k) ha_pos hβ_nonneg hkSmall hdUnit hHx_norm
      _ ≤ errorBudget * a ^ (3 : ℕ) := by
            gcongr
  have hSplitBudget :
      |nearTerm + baseTerm| ≤ |nearTerm| + |baseTerm| := by
    -- Keep the two remainder pieces bundled behind named scalars before taking absolute values.
    exact abs_add_le _ _
  have hRemainderForm :
      ((f (negativeCurvatureArcTrialPoint (x k) (s k) (d k) a) - f (x k) -
            a * inner ℝ (s k) (gradient f (x k))) / a)
          - (1 / 2 : ℝ) * a ^ (3 : ℕ) * hessianQuadraticAt f (x k) (d k)
        = pairTerm + (nearTerm + baseTerm) := by
    -- Rewrite the normalized quotient once into the named three-term owner surface.
    simpa [pairTerm, nearTerm, baseTerm, add_assoc] using
      (extraArc_secondOrderRemainder_integral_form hD hC2 k ha_pos hsegment)
  have hRemainderAbs :
      |(((f (negativeCurvatureArcTrialPoint (x k) (s k) (d k) a) - f (x k) -
            a * inner ℝ (s k) (gradient f (x k))) / a)
          - (1 / 2 : ℝ) * a ^ (3 : ℕ) * hessianQuadraticAt f (x k) (d k))|
        ≤ 4 * errorBudget * a ^ (3 : ℕ) := by
    -- One rewrite by the owner-level remainder identity reduces the proof to three budgets.
    calc
      |(((f (negativeCurvatureArcTrialPoint (x k) (s k) (d k) a) - f (x k) -
            a * inner ℝ (s k) (gradient f (x k))) / a)
          - (1 / 2 : ℝ) * a ^ (3 : ℕ) * hessianQuadraticAt f (x k) (d k))|
          = |pairTerm + (nearTerm + baseTerm)| := by
              rw [hRemainderForm]
      _ ≤ |pairTerm| + |nearTerm + baseTerm| := by
            exact abs_add_le _ _
      _ = |nearTerm + baseTerm| + |pairTerm| := by
            ring
      _ ≤ (|nearTerm| + |baseTerm|) + |pairTerm| := by
            exact add_le_add_left hSplitBudget |pairTerm|
      _ = |pairTerm| + (|nearTerm| + |baseTerm|) := by
            ring
      _ ≤
        errorBudget * a ^ (3 : ℕ)
          + ((2 : ℝ) * errorBudget * a ^ (3 : ℕ)
              + errorBudget * a ^ (3 : ℕ)) := by
              exact add_le_add hPairBudget (add_le_add hNearBudget hBaseBudget)
      _ = 4 * errorBudget * a ^ (3 : ℕ) := by
            ring_nf
  have hRemainderLe :
      ((f (negativeCurvatureArcTrialPoint (x k) (s k) (d k) a) - f (x k) -
            a * inner ℝ (s k) (gradient f (x k))) / a)
          - (1 / 2 : ℝ) * a ^ (3 : ℕ) * hessianQuadraticAt f (x k) (d k)
        ≤ 4 * errorBudget * a ^ (3 : ℕ) := by
    exact le_trans (le_abs_self _) hRemainderAbs
  have hRemainderCurv :
      ((f (negativeCurvatureArcTrialPoint (x k) (s k) (d k) a) - f (x k) -
            a * inner ℝ (s k) (gradient f (x k))) / a)
          - (1 / 2 : ℝ) * a ^ (3 : ℕ) * hessianQuadraticAt f (x k) (d k)
        ≤ -((1 - ρ) / 2 : ℝ) * a ^ (3 : ℕ) * hessianQuadraticAt f (x k) (d k) := by
    have hBudgetRewrite :
        4 * errorBudget * a ^ (3 : ℕ) = ((1 - ρ) / 2 : ℝ) * c₂ * a ^ (3 : ℕ) := by
      dsimp [errorBudget]
      ring
    have hCurvBudget :
        ((1 - ρ) / 2 : ℝ) * c₂ * a ^ (3 : ℕ)
          ≤ -((1 - ρ) / 2 : ℝ) * a ^ (3 : ℕ) * hessianQuadraticAt f (x k) (d k) := by
      have hCoeff_nonneg : 0 ≤ ((1 - ρ) / 2 : ℝ) * a ^ (3 : ℕ) := by
        have hOneSubRho_nonneg : 0 ≤ 1 - ρ := sub_nonneg.mpr hAlgorithm.rho_mem.2.le
        positivity
      have hMul :
          (((1 - ρ) / 2 : ℝ) * a ^ (3 : ℕ)) * hessianQuadraticAt f (x k) (d k)
            ≤ (((1 - ρ) / 2 : ℝ) * a ^ (3 : ℕ)) * (-c₂) :=
        mul_le_mul_of_nonneg_left hCurv hCoeff_nonneg
      have hNeg := neg_le_neg hMul
      simpa [mul_assoc, mul_left_comm, mul_comm] using hNeg
    rw [hBudgetRewrite] at hRemainderLe
    exact le_trans hRemainderLe hCurvBudget
  have hQuotBound :
      (f (negativeCurvatureArcTrialPoint (x k) (s k) (d k) a) - f (x k) -
          a * inner ℝ (s k) (gradient f (x k))) / a
        ≤ (ρ / 2 : ℝ) * a ^ (3 : ℕ) * hessianQuadraticAt f (x k) (d k) := by
    -- Absorb the controlled remainder into the negative curvature contribution.
    have hAdd :=
      add_le_add_right hRemainderCurv
        ((1 / 2 : ℝ) * a ^ (3 : ℕ) * hessianQuadraticAt f (x k) (d k))
    ring_nf at hAdd ⊢
    simpa [sub_eq_add_neg] using hAdd
  have hTrialBound :
      f (negativeCurvatureArcTrialPoint (x k) (s k) (d k) a) - f (x k)
        ≤ a * inner ℝ (s k) (gradient f (x k)) +
          (ρ / 2 : ℝ) * a ^ (4 : ℕ) * hessianQuadraticAt f (x k) (d k) := by
    -- Multiply the quotient estimate back by the fixed positive scale `a`.
    have hMul := (div_le_iff₀ ha_pos).1 hQuotBound
    nlinarith [hMul]
  have hScaledInner :
      a * inner ℝ (s k) (gradient f (x k))
        ≤ ρ * (a * inner ℝ (s k) (gradient f (x k))) := by
    have hNonpos : a * inner ℝ (s k) (gradient f (x k)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos ha_pos.le hInner_nonpos
    have hOneSub_nonneg : 0 ≤ 1 - ρ := sub_nonneg.mpr hAlgorithm.rho_mem.2.le
    have hExtra_nonpos :
        (1 - ρ) * (a * inner ℝ (s k) (gradient f (x k))) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hOneSub_nonneg hNonpos
    calc
      a * inner ℝ (s k) (gradient f (x k))
          = ρ * (a * inner ℝ (s k) (gradient f (x k))) +
              (1 - ρ) * (a * inner ℝ (s k) (gradient f (x k))) := by
                ring
      _ ≤ ρ * (a * inner ℝ (s k) (gradient f (x k))) := by
            linarith
  have hAccept :
      f (negativeCurvatureArcTrialPoint (x k) (s k) (d k) a) - f (x k)
        ≤ ρ *
            (a * inner ℝ (s k) (gradient f (x k)) +
              (1 / 2 : ℝ) * a ^ (4 : ℕ) * hessianQuadraticAt f (x k) (d k)) := by
    -- The first-order term is nonpositive, so replacing its coefficient `1` by `ρ`
    -- weakens the bound.
    calc
      f (negativeCurvatureArcTrialPoint (x k) (s k) (d k) a) - f (x k)
          ≤ a * inner ℝ (s k) (gradient f (x k)) +
              (ρ / 2 : ℝ) * a ^ (4 : ℕ) * hessianQuadraticAt f (x k) (d k) := hTrialBound
      _ ≤ ρ * (a * inner ℝ (s k) (gradient f (x k))) +
            (ρ / 2 : ℝ) * a ^ (4 : ℕ) * hessianQuadraticAt f (x k) (d k) := by
              gcongr
      _ = ρ *
            (a * inner ℝ (s k) (gradient f (x k)) +
              (1 / 2 : ℝ) * a ^ (4 : ℕ) * hessianQuadraticAt f (x k) (d k)) := by
              ring
  simpa [negativeCurvatureArcAccepts, ha, hPow4] using hAccept

/-- Helper for Chapter03 Theorem 3.5.9: a fully convergent extra-Armijo run cannot stay on the
nonstopping branch forever. -/
private lemma noStopConvergentBranch_false
    {D : Set Point} {f : Point → ℝ} {x s d : ℕ → Point}
    {acceptedIndex : ℕ → ℕ} {leastEigenvalueSeq : ℕ → ℝ} {x₀ xStar : Point}
    {ρ γ c₁ c₂ c₃ : ℝ}
    (hD : IsOpen D)
    (hC2 : ContDiffOn ℝ 2 f D)
    (hLevelSetCompact : IsCompact (negativeCurvatureLevelSet D f x₀))
    (hs_bounded : Bornology.IsBounded (Set.range s))
    (hd_bounded : Bornology.IsBounded (Set.range d))
    (hAlgorithm :
      IsNegativeCurvatureDirectionMethodExtraSequenceOn D f γ ρ x₀ x s d acceptedIndex)
    (hc₁ : 0 < c₁)
    (hc₂ : 0 < c₂)
    (hc₃ : 0 < c₃)
    (hStepNormLowerBound :
      ∀ k,
        (∃ s' d' : Point, IsDescentPairAt f (x k) s' d') →
          c₃ * ‖gradient f (x k)‖ ≤ ‖s k‖)
    (hLeastEigenvalue :
      ∀ k,
        (∃ s' d' : Point, IsDescentPairAt f (x k) s' d') →
          IsLeast
            {μ : ℝ |
              Module.End.HasEigenvalue (Matrix.toEuclideanLin (hessianMatrixAt f (x k))) μ}
            (leastEigenvalueSeq k))
    (hLeastEigenDirection :
      ∀ k,
        (∃ s' d' : Point, IsDescentPairAt f (x k) s' d') →
          hessianAt f (x k) (d k) = leastEigenvalueSeq k • d k)
    (hDirectionUnit :
      ∀ k,
        (∃ s' d' : Point, IsDescentPairAt f (x k) s' d') →
          ‖d k‖ = 1)
    (hDescentLowerBound :
      ∀ k,
        (∃ s' d' : Point, IsDescentPairAt f (x k) s' d') →
          c₁ * ‖s k‖ ^ 2 ≤ -inner ℝ (s k) (gradient f (x k)))
    (hCurvatureUpperBound :
      ∀ k,
        (∃ s' d' : Point, IsDescentPairAt f (x k) s' d') →
          hessianQuadraticAt f (x k) (d k) ≤ -c₂ * ‖d k‖ ^ 2)
    (hStoppingTail :
      ∀ k,
        negativeCurvatureDirectionMethodExtraStopsAt f x k →
          ∀ t : ℕ, k ≤ t → x t = x k)
    (hNoStop : ¬ ∃ k, negativeCurvatureDirectionMethodExtraStopsAt f x k)
    (hx : Tendsto x atTop (nhds xStar)) :
    False := by
  -- Route correction: reduce the contradiction to one frozen exponent `J` that is eventually
  -- accepted, then combine that acceptance with the minimal accepted-index property.
  have hStationary :
      IsStationaryPoint f xStar :=
    stationary_of_tendsto
      hD hC2 hLevelSetCompact hs_bounded hd_bounded hAlgorithm
      hc₁ hc₂ hc₃ hStepNormLowerBound hLeastEigenvalue hLeastEigenDirection
      hDirectionUnit hDescentLowerBound hCurvatureUpperBound hStoppingTail hx
  have hsTendstoZero :
      Tendsto s atTop (nhds 0) :=
    sSubseq_tendsto_zero_of_stationary_cluster
      hD hC2 hLevelSetCompact hAlgorithm hc₁ hDescentLowerBound
      hStoppingTail hNoStop hx hStationary
  have hPairingTendstoZero :
      Tendsto (fun k ↦ inner ℝ (d k) (gradient f (x k))) atTop (nhds 0) :=
    directionGradientPairing_tendsto_zero_of_stationaryLimit
      hD hC2 hLevelSetCompact hAlgorithm hDirectionUnit
      hStoppingTail hNoStop hx hStationary
  have hAcceptedScale :
      Tendsto (fun k ↦ γ ^ acceptedIndex k) atTop (nhds 0) :=
    acceptedScale_tendsto_zero_of_noStop
      (hC2 := hC2)
      (hLevelSetCompact := hLevelSetCompact)
      (hAlgorithm := hAlgorithm)
      (hc₂ := hc₂)
      (hDirectionUnit := hDirectionUnit)
      (hCurvatureUpperBound := hCurvatureUpperBound)
      (hStoppingTail := hStoppingTail)
      hNoStop
  have hActive : ∀ k, ∃ s' d' : Point, IsDescentPairAt f (x k) s' d' :=
    activeBranch_of_noStop hNoStop
  obtain ⟨J, hJAccepted⟩ :=
    extraArc_accepts_fixedExponent_eventually_of_convergent_noStop
      hD hC2 hLevelSetCompact hs_bounded hd_bounded hAlgorithm
      hc₂ hDirectionUnit hCurvatureUpperBound hStoppingTail
      hNoStop hx hStationary hsTendstoZero hPairingTendstoZero
  have hEventuallyGt :
      ∀ᶠ k in atTop, J < acceptedIndex k :=
    acceptedIndexEventuallyGt_ofScaleTendstoZero hAlgorithm.gamma_mem hAcceptedScale J
  have hEventuallyLe :
      ∀ᶠ k in atTop, acceptedIndex k ≤ J := by
    filter_upwards [hJAccepted] with k hkAccept
    have hkSmallest := hAlgorithm.acceptedIndex_isSmallest k (hActive k)
    by_contra hkGt
    have hkLt : J < acceptedIndex k := Nat.lt_of_not_ge hkGt
    have hkReject :
        ¬ negativeCurvatureArcAccepts f (x k) (s k) (d k) γ ρ J :=
      hkSmallest.2 J hkLt
    exact hkReject hkAccept
  obtain ⟨Ngt, hNgt⟩ := hEventuallyGt.exists_forall_of_atTop
  obtain ⟨Nle, hNle⟩ := hEventuallyLe.exists_forall_of_atTop
  let N : ℕ := max Ngt Nle
  have hGt : J < acceptedIndex N := hNgt N (le_max_left _ _)
  have hLe : acceptedIndex N ≤ J := hNle N (le_max_right _ _)
  exact (not_lt_of_ge hLe) hGt

/-- Companion corollary: under the hypotheses of Chapter03 Theorem 3.5.9,
the Hessian at any limit point `xStar` of the algorithm-generated sequence is
positive semidefinite. -/
theorem posSemidefinite_of_tendsto
    {D : Set Point} {f : Point → ℝ} {x s d : ℕ → Point}
    {acceptedIndex : ℕ → ℕ} {leastEigenvalueSeq : ℕ → ℝ} {x₀ xStar : Point}
    {ρ γ c₁ c₂ c₃ : ℝ}
    (hD : IsOpen D)
    (hC2 : ContDiffOn ℝ 2 f D)
    (hLevelSetCompact : IsCompact (negativeCurvatureLevelSet D f x₀))
    (hs_bounded : Bornology.IsBounded (Set.range s))
    (hd_bounded : Bornology.IsBounded (Set.range d))
    (hAlgorithm :
      IsNegativeCurvatureDirectionMethodExtraSequenceOn D f γ ρ x₀ x s d acceptedIndex)
    (hc₁ : 0 < c₁)
    (hc₂ : 0 < c₂)
    (hc₃ : 0 < c₃)
    (hStepNormLowerBound :
      ∀ k,
        (∃ s' d' : Point, IsDescentPairAt f (x k) s' d') →
          c₃ * ‖gradient f (x k)‖ ≤ ‖s k‖)
    (hLeastEigenvalue :
      ∀ k,
        (∃ s' d' : Point, IsDescentPairAt f (x k) s' d') →
          IsLeast
            {μ : ℝ |
              Module.End.HasEigenvalue (Matrix.toEuclideanLin (hessianMatrixAt f (x k))) μ}
            (leastEigenvalueSeq k))
    (hLeastEigenDirection :
      ∀ k,
        (∃ s' d' : Point, IsDescentPairAt f (x k) s' d') →
          hessianAt f (x k) (d k) = leastEigenvalueSeq k • d k)
    (hDirectionUnit :
      ∀ k,
        (∃ s' d' : Point, IsDescentPairAt f (x k) s' d') →
          ‖d k‖ = 1)
    (hDescentLowerBound :
      ∀ k,
        (∃ s' d' : Point, IsDescentPairAt f (x k) s' d') →
          c₁ * ‖s k‖ ^ 2 ≤ -inner ℝ (s k) (gradient f (x k)))
    (hCurvatureUpperBound :
      ∀ k,
        (∃ s' d' : Point, IsDescentPairAt f (x k) s' d') →
          hessianQuadraticAt f (x k) (d k) ≤ -c₂ * ‖d k‖ ^ 2)
    (hStoppingTail :
      ∀ k,
        negativeCurvatureDirectionMethodExtraStopsAt f x k →
          ∀ t : ℕ, k ≤ t → x t = x k)
    (hx : Tendsto x atTop (nhds xStar)) :
    HasPositiveSemidefiniteHessianAt f xStar := by
  by_cases hStop : ∃ k, negativeCurvatureDirectionMethodExtraStopsAt f x k
  · rcases hStop with ⟨k, hkStop⟩
    have hTailTendsto :
        Tendsto x atTop (nhds (x k)) :=
      tendsto_of_stoppingIndex
        (f := f) (x := x)
        hStoppingTail hkStop
    have hxEq : xStar = x k :=
      tendsto_nhds_unique hx hTailTendsto
    -- On a stopped tail, positive semidefiniteness is already part of the stopping criterion.
    rw [hxEq]
    exact hasPositiveSemidefiniteHessianAt_of_stoppingIndex hD hC2 hAlgorithm hkStop
  · -- Route correction: in the nonterminating branch, PSD should be assembled only after the
    -- extra-arc second-order contradiction rules out the whole no-stop convergent branch.
    exact False.elim <|
      noStopConvergentBranch_false
        hD hC2 hLevelSetCompact hs_bounded hd_bounded hAlgorithm
        hc₁ hc₂ hc₃ hStepNormLowerBound hLeastEigenvalue hLeastEigenDirection
        hDirectionUnit hDescentLowerBound hCurvatureUpperBound hStoppingTail hStop hx

/-- Companion matrix bridge: under the hypotheses of Chapter03 Theorem 3.5.9,
the explicit Hessian matrix `G(xStar)` at any limit point is positive semidefinite. -/
theorem hessianMatrix_posSemidef_of_tendsto
    {D : Set Point} {f : Point → ℝ} {x s d : ℕ → Point}
    {acceptedIndex : ℕ → ℕ} {leastEigenvalueSeq : ℕ → ℝ} {x₀ xStar : Point}
    {ρ γ c₁ c₂ c₃ : ℝ}
    (hD : IsOpen D)
    (hC2 : ContDiffOn ℝ 2 f D)
    (hLevelSetCompact : IsCompact (negativeCurvatureLevelSet D f x₀))
    (hs_bounded : Bornology.IsBounded (Set.range s))
    (hd_bounded : Bornology.IsBounded (Set.range d))
    (hAlgorithm :
      IsNegativeCurvatureDirectionMethodExtraSequenceOn D f γ ρ x₀ x s d acceptedIndex)
    (hc₁ : 0 < c₁)
    (hc₂ : 0 < c₂)
    (hc₃ : 0 < c₃)
    (hStepNormLowerBound :
      ∀ k,
        (∃ s' d' : Point, IsDescentPairAt f (x k) s' d') →
          c₃ * ‖gradient f (x k)‖ ≤ ‖s k‖)
    (hLeastEigenvalue :
      ∀ k,
        (∃ s' d' : Point, IsDescentPairAt f (x k) s' d') →
          IsLeast
            {μ : ℝ |
              Module.End.HasEigenvalue (Matrix.toEuclideanLin (hessianMatrixAt f (x k))) μ}
            (leastEigenvalueSeq k))
    (hLeastEigenDirection :
      ∀ k,
        (∃ s' d' : Point, IsDescentPairAt f (x k) s' d') →
          hessianAt f (x k) (d k) = leastEigenvalueSeq k • d k)
    (hDirectionUnit :
      ∀ k,
        (∃ s' d' : Point, IsDescentPairAt f (x k) s' d') →
          ‖d k‖ = 1)
    (hDescentLowerBound :
      ∀ k,
        (∃ s' d' : Point, IsDescentPairAt f (x k) s' d') →
          c₁ * ‖s k‖ ^ 2 ≤ -inner ℝ (s k) (gradient f (x k)))
    (hCurvatureUpperBound :
      ∀ k,
        (∃ s' d' : Point, IsDescentPairAt f (x k) s' d') →
          hessianQuadraticAt f (x k) (d k) ≤ -c₂ * ‖d k‖ ^ 2)
    (hStoppingTail :
      ∀ k,
        negativeCurvatureDirectionMethodExtraStopsAt f x k →
          ∀ t : ℕ, k ≤ t → x t = x k)
    (hx : Tendsto x atTop (nhds xStar)) :
    (hessianMatrixAt f xStar).PosSemidef := by
  -- First place the limit point back in `D`, then apply the intrinsic-to-matrix PSD bridge.
  have hxStar_mem : xStar ∈ D :=
    (limit_memLevelSet_of_tendsto
      (hLevelSetCompact := hLevelSetCompact)
      (hAlgorithm := hAlgorithm)
      (hStoppingTail := hStoppingTail)
      (hx := hx)).1
  have hpsd :
      HasPositiveSemidefiniteHessianAt f xStar :=
    posSemidefinite_of_tendsto
      hD hC2 hLevelSetCompact hs_bounded hd_bounded hAlgorithm
      hc₁ hc₂ hc₃ hStepNormLowerBound hLeastEigenvalue hLeastEigenDirection
      hDirectionUnit hDescentLowerBound hCurvatureUpperBound hStoppingTail hx
  exact
    hessianMatrix_posSemidef_of_hasPositiveSemidefiniteHessianAt
      hD hC2 hxStar_mem hpsd

/-- Companion corollary: under the hypotheses of Chapter03 Theorem 3.5.9, if
infinitely many iterate Hessian matrices `G_k` fail to be positive semidefinite, then
the limit Hessian `G(xStar)` has `0` as an eigenvalue. -/
theorem zero_eigenvalue_of_tendsto
    {D : Set Point} {f : Point → ℝ} {x s d : ℕ → Point}
    {acceptedIndex : ℕ → ℕ} {leastEigenvalueSeq : ℕ → ℝ} {x₀ xStar : Point}
    {ρ γ c₁ c₂ c₃ : ℝ}
    (hD : IsOpen D)
    (hC2 : ContDiffOn ℝ 2 f D)
    (hLevelSetCompact : IsCompact (negativeCurvatureLevelSet D f x₀))
    (hs_bounded : Bornology.IsBounded (Set.range s))
    (hd_bounded : Bornology.IsBounded (Set.range d))
    (hAlgorithm :
      IsNegativeCurvatureDirectionMethodExtraSequenceOn D f γ ρ x₀ x s d acceptedIndex)
    (hc₁ : 0 < c₁)
    (hc₂ : 0 < c₂)
    (hc₃ : 0 < c₃)
    (hStepNormLowerBound :
      ∀ k,
        (∃ s' d' : Point, IsDescentPairAt f (x k) s' d') →
          c₃ * ‖gradient f (x k)‖ ≤ ‖s k‖)
    (hLeastEigenvalue :
      ∀ k,
        (∃ s' d' : Point, IsDescentPairAt f (x k) s' d') →
          IsLeast
            {μ : ℝ |
              Module.End.HasEigenvalue (Matrix.toEuclideanLin (hessianMatrixAt f (x k))) μ}
            (leastEigenvalueSeq k))
    (hLeastEigenDirection :
      ∀ k,
        (∃ s' d' : Point, IsDescentPairAt f (x k) s' d') →
          hessianAt f (x k) (d k) = leastEigenvalueSeq k • d k)
    (hDirectionUnit :
      ∀ k,
        (∃ s' d' : Point, IsDescentPairAt f (x k) s' d') →
          ‖d k‖ = 1)
    (hDescentLowerBound :
      ∀ k,
        (∃ s' d' : Point, IsDescentPairAt f (x k) s' d') →
          c₁ * ‖s k‖ ^ 2 ≤ -inner ℝ (s k) (gradient f (x k)))
    (hCurvatureUpperBound :
      ∀ k,
        (∃ s' d' : Point, IsDescentPairAt f (x k) s' d') →
          hessianQuadraticAt f (x k) (d k) ≤ -c₂ * ‖d k‖ ^ 2)
    (hStoppingTail :
      ∀ k,
        negativeCurvatureDirectionMethodExtraStopsAt f x k →
          ∀ t : ℕ, k ≤ t → x t = x k)
    (hx : Tendsto x atTop (nhds xStar))
    (hFrequently_non_posSemidef :
      Set.Infinite {k : ℕ | ¬ (hessianMatrixAt f (x k)).PosSemidef}) :
    Module.End.HasEigenvalue
      (Matrix.toEuclideanLin (hessianMatrixAt f xStar))
      0 := by
  by_cases hStop : ∃ k, negativeCurvatureDirectionMethodExtraStopsAt f x k
  · rcases hStop with ⟨k, hkStop⟩
    have hPsdAtStop :
        (hessianMatrixAt f (x k)).PosSemidef :=
      hessianMatrix_posSemidef_of_hasPositiveSemidefiniteHessianAt
        hD hC2 (hAlgorithm.iterates_mem k)
        (hasPositiveSemidefiniteHessianAt_of_stoppingIndex hD hC2 hAlgorithm hkStop)
    obtain ⟨j, hjBad, hjgt⟩ := Set.Infinite.exists_gt hFrequently_non_posSemidef k
    have hEq : x j = x k :=
      hStoppingTail k hkStop j (Nat.le_of_lt hjgt)
    have hPsdAtBad :
        (hessianMatrixAt f (x j)).PosSemidef := by
      simpa [hEq] using hPsdAtStop
    exact False.elim (hjBad hPsdAtBad)
  · -- Route correction: in the nonterminating branch, use PSD at the limit together with a
    -- compact unit-sphere subsequence of least-eigenvalue directions.
    exact False.elim <|
      noStopConvergentBranch_false
        hD hC2 hLevelSetCompact hs_bounded hd_bounded hAlgorithm
        hc₁ hc₂ hc₃ hStepNormLowerBound hLeastEigenvalue hLeastEigenDirection
        hDirectionUnit hDescentLowerBound hCurvatureUpperBound hStoppingTail hStop hx

end FiniteDimensionalNegativeCurvatureDirectionMethod
