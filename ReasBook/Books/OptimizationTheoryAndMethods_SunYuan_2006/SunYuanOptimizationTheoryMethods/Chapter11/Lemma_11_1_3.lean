/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Set.Basic
import Mathlib.Order.Filter.Extr
import SunYuanOptimizationTheoryMethods.Chapter01.Definition_1_2_28
import SunYuanOptimizationTheoryMethods.Chapter02.Definition_2_1_extra_1
import SunYuanOptimizationTheoryMethods.Chapter08.Definition_8_2_1
import SunYuanOptimizationTheoryMethods.Chapter11.Lemma_11_1_1

noncomputable section

open MeasureTheory

section Chapter11Lemma113

variable {n : ℕ}

local notation "Point" => EuclideanSpace ℝ (Fin n)

-- Semantic recall: `lean_leansearch` surfaced the generic extremum/minimizer APIs and
-- `DifferentiableAt.hasGradientAt`, so the Hessian-max owner below records the along-ray
-- differentiability needed for `gradient f` and `fderiv ℝ (gradient f)` to denote the source
-- `∇ f` and `∇² f` data rather than their totalized Lean terms. The chapter already owns the
-- source feasible-direction predicate in `Chapter08.Definition_8_2_1` and the Chapter 11
-- use of the canonical distance owner `Metric.infDist x Xᶜ`, so this file keeps only the exact
-- line-search step domain and the Hessian-ray bound that are specific to Lemma 11.1.3.

/-- The source exact line-search step domain along `d` from `x`, truncated by the radius bound
`Metric.infDist x Xᶜ / ‖d‖` and including the endpoint `0`. -/
def feasibleDirectionStepSet
    (X : Set Point) (x d : Point) : Set ℝ :=
  Set.Icc (0 : ℝ) (Metric.infDist x Xᶜ / ‖d‖)

/-- Membership in `feasibleDirectionStepSet X x d` means exactly that `α` lies in the source
truncated interval `Set.Icc 0 (Metric.infDist x Xᶜ / ‖d‖)`. -/
theorem mem_feasibleDirectionStepSet_iff
    (X : Set Point) (x d : Point) (α : ℝ) :
    α ∈ feasibleDirectionStepSet X x d ↔
      α ∈ Set.Icc (0 : ℝ) (Metric.infDist x Xᶜ / ‖d‖) :=
  Iff.rfl

/-- `IsFeasibleDirectionHessianRayMaximum f x d M` says that `M` is the source quantity
`max_(t ≥ 0) ‖∇² f (x + t • d)‖₂`, with the needed along-ray differentiability hypotheses bundled
so that `gradient f` and `fderiv ℝ (gradient f)` denote the actual gradient and Hessian data
along the nonnegative ray `x + t • d`. -/
class IsFeasibleDirectionHessianRayMaximum
    (f : Point → ℝ) (x d : Point) (M : ℝ) : Prop where
  differentiableAlongRay :
    ∀ t ∈ Set.Ici (0 : ℝ), DifferentiableAt ℝ f (x + t • d)
  gradientDifferentiableAlongRay :
    ∀ t ∈ Set.Ici (0 : ℝ), DifferentiableAt ℝ (gradient f) (x + t • d)
  isGreatest :
    IsGreatest ((fun t : ℝ ↦ ‖fderiv ℝ (gradient f) (x + t • d)‖) '' Set.Ici (0 : ℝ)) M

/-- `IsFeasibleDirectionHessianRayMaximum f x d M` is proposition-valued. -/
instance isFeasibleDirectionHessianRayMaximumSubsingleton
    (f : Point → ℝ) (x d : Point) (M : ℝ) :
    Subsingleton (IsFeasibleDirectionHessianRayMaximum f x d M) := inferInstance

/-- Unfolding formula for `IsFeasibleDirectionHessianRayMaximum f x d M`. -/
theorem isFeasibleDirectionHessianRayMaximum_iff
    (f : Point → ℝ) (x d : Point) (M : ℝ) :
    IsFeasibleDirectionHessianRayMaximum f x d M ↔
      (∀ t ∈ Set.Ici (0 : ℝ), DifferentiableAt ℝ f (x + t • d)) ∧
        (∀ t ∈ Set.Ici (0 : ℝ), DifferentiableAt ℝ (gradient f) (x + t • d)) ∧
          IsGreatest ((fun t : ℝ ↦ ‖fderiv ℝ (gradient f) (x + t • d)‖) '' Set.Ici (0 : ℝ))
            M := by
  constructor
  · intro h
    exact ⟨h.differentiableAlongRay, h.gradientDifferentiableAlongRay, h.isGreatest⟩
  · rintro ⟨hdiff, hgrad, hGreatest⟩
    exact
      { differentiableAlongRay := hdiff
        gradientDifferentiableAlongRay := hgrad
        isGreatest := hGreatest }

/-- Helper for Chapter11 Lemma 11.1.3: the raywise Hessian norm bound controls the variation of
`gradient f` along any initial ray segment. -/
lemma gradientRayDifference_norm_le
    (f : Point → ℝ) (x d : Point) (M t : ℝ)
    (hM : IsFeasibleDirectionHessianRayMaximum f x d M)
    (_hM_pos : 0 < M)
    (ht : 0 ≤ t) :
    ‖gradient f (x + t • d) - gradient f x‖ ≤ M * t * ‖d‖ := by
  let g : ℝ → Point := fun s ↦ gradient f (x + (s * t) • d)
  have hderiv :
      ∀ s ∈ Set.Icc (0 : ℝ) 1,
        HasDerivWithinAt g
          ((fderiv ℝ (gradient f) (x + (s * t) • d)) (t • d))
          (Set.Icc (0 : ℝ) 1) s := by
    intro s hs
    have hgradDiff :
        DifferentiableAt ℝ (gradient f) (x + (s * t) • d) :=
      hM.gradientDifferentiableAlongRay (s * t) (mul_nonneg hs.1 ht)
    have hline :
        HasDerivAt (fun u : ℝ ↦ x + (u * t) • d) (t • d) s := by
      simpa [one_smul] using (((hasDerivAt_id s).mul_const t).smul_const d).const_add x
    -- Differentiate the pulled-back gradient trace on `[0, 1]`.
    exact hgradDiff.hasFDerivAt.comp_hasDerivWithinAt s hline.hasDerivWithinAt
  have hbound :
      ∀ s ∈ Set.Ico (0 : ℝ) 1,
        ‖(fderiv ℝ (gradient f) (x + (s * t) • d)) (t • d)‖ ≤ M * t * ‖d‖ := by
    intro s hs
    have hnormBound :
        ‖fderiv ℝ (gradient f) (x + (s * t) • d)‖ ≤ M := by
      exact hM.isGreatest.2 ⟨s * t, mul_nonneg hs.1 ht, rfl⟩
    calc
      ‖(fderiv ℝ (gradient f) (x + (s * t) • d)) (t • d)‖
          ≤ ‖fderiv ℝ (gradient f) (x + (s * t) • d)‖ * ‖t • d‖ :=
            ContinuousLinearMap.le_opNorm _ _
      _ ≤ M * ‖t • d‖ := by
            gcongr
      _ = M * t * ‖d‖ := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht]
            ring
  have hsegment :=
    norm_image_sub_le_of_norm_deriv_le_segment_01' (f := g) hderiv hbound
  simpa [g, mul_comm, mul_left_comm, mul_assoc] using hsegment

/-- Helper for Chapter11 Lemma 11.1.3: the directional derivative along the nonnegative ray is
dominated by its base value plus the Hessian maximum times the traveled distance. -/
lemma directionalDerivativeIncrement_le
    (f : Point → ℝ) (x d : Point) (M t : ℝ)
    (hM : IsFeasibleDirectionHessianRayMaximum f x d M)
    (hM_pos : 0 < M)
    (ht : 0 ≤ t) :
    inner ℝ (gradient f (x + t • d)) d ≤
      inner ℝ (gradient f x) d + M * t * ‖d‖ ^ (2 : ℕ) := by
  have hgradDiff := gradientRayDifference_norm_le f x d M t hM hM_pos ht
  -- Split the current directional derivative into its base part and the gradient increment.
  calc
    inner ℝ (gradient f (x + t • d)) d =
        inner ℝ (gradient f x) d +
          inner ℝ (gradient f (x + t • d) - gradient f x) d := by
          rw [inner_sub_left]
          ring
    _ ≤ inner ℝ (gradient f x) d + ‖gradient f (x + t • d) - gradient f x‖ * ‖d‖ := by
          gcongr
          exact real_inner_le_norm _ _
    _ ≤ inner ℝ (gradient f x) d + (M * t * ‖d‖) * ‖d‖ := by
          gcongr
    _ = inner ℝ (gradient f x) d + M * t * ‖d‖ ^ (2 : ℕ) := by
          rw [pow_two]
          ring

/-- Helper for Chapter11 Lemma 11.1.3: the objective value along the nonnegative ray is bounded
above by the textbook quadratic model with coefficient `M / 2`. -/
lemma rayQuadraticUpperModel
    (f : Point → ℝ) (x d : Point) (M α : ℝ)
    (hM : IsFeasibleDirectionHessianRayMaximum f x d M)
    (hM_pos : 0 < M)
    (hα : 0 ≤ α) :
    f (x + α • d) ≤
      f x + α * inner ℝ (gradient f x) d + (M / 2) * α ^ (2 : ℕ) * ‖d‖ ^ (2 : ℕ) := by
  let g0 : ℝ := inner ℝ (gradient f x) d
  let ψ : ℝ → ℝ := fun t ↦ LineSearch.profile f x d t - t * g0
  have hψDerivInt :
      IntervalIntegrable
        (fun t : ℝ ↦ inner ℝ (gradient f (x + t • d)) d - g0)
        volume 0 α := by
    have hcont :
        ContinuousOn
          (fun t : ℝ ↦ inner ℝ (gradient f (x + t • d)) d - g0)
          (Set.Icc (0 : ℝ) α) := by
      intro t ht
      have hgradDiff :
          DifferentiableAt ℝ (gradient f) (x + t • d) :=
        hM.gradientDifferentiableAlongRay t (by exact ht.1)
      let G : Point → Point := gradient f
      have hlineDiff : DifferentiableAt ℝ (fun s : ℝ ↦ x + s • d) t := by
        exact (((hasDerivAt_id t).smul_const d).const_add x).differentiableAt
      have hGDiff : DifferentiableAt ℝ G (x + t • d) := by
        simpa [G] using hgradDiff
      have htraceCont : ContinuousAt (fun s : ℝ ↦ gradient f (x + s • d)) t := by
        have htraceDiff : DifferentiableAt ℝ (G ∘ fun s : ℝ ↦ x + s • d) t :=
          hGDiff.comp t hlineDiff
        change ContinuousAt (G ∘ fun s : ℝ ↦ x + s • d) t
        exact htraceDiff.continuousAt
      -- Raywise differentiability of `gradient f` gives continuity of the scalar derivative
      -- profile on the whole comparison interval.
      exact ((htraceCont.inner continuousAt_const).sub continuousAt_const).continuousWithinAt
    exact hcont.intervalIntegrable_of_Icc hα
  have hquadInt :
      IntervalIntegrable (fun t : ℝ ↦ M * t * ‖d‖ ^ (2 : ℕ)) volume 0 α := by
    exact (by
      continuity : Continuous fun t : ℝ ↦ M * t * ‖d‖ ^ (2 : ℕ)).intervalIntegrable 0 α
  have hψDerivEq :
      ∫ t in 0..α, (inner ℝ (gradient f (x + t • d)) d - g0) = ψ α - ψ 0 := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := ψ) ?_ hψDerivInt
    intro t ht
    have htIcc : t ∈ Set.Icc (0 : ℝ) α := by
      simpa [Set.uIcc_of_le hα] using ht
    have hDiff : DifferentiableAt ℝ f (x + t • d) :=
      hM.differentiableAlongRay t (by exact htIcc.1)
    have hlineDiff : DifferentiableAt ℝ (LineSearch.profile f x d) t := by
      have hline :
          DifferentiableAt ℝ (fun s : ℝ ↦ x + s • d) t := by
        exact (((hasDerivAt_id t).smul_const d).const_add x).differentiableAt
      change DifferentiableAt ℝ (fun s : ℝ ↦ f (x + s • d)) t
      exact hDiff.comp t hline
    have hObjDeriv :
        HasDerivAt
          (LineSearch.profile f x d)
          (inner ℝ (gradient f (x + t • d)) d) t := by
      have hderivEq :
          deriv (LineSearch.profile f x d) t =
            inner ℝ (gradient f (x + t • d)) d :=
        deriv_lineSearchObjective_apply f x d t hDiff
      exact hderivEq ▸ hlineDiff.hasDerivAt
    -- Differentiate the centered ray profile.
    change HasDerivAt ((LineSearch.profile f x d) - fun s : ℝ ↦ s * g0)
      (inner ℝ (gradient f (x + t • d)) d - g0) t
    let ℓ : ℝ → ℝ := fun s ↦ s * g0
    have hlin : HasDerivAt ℓ g0 t := by
      simpa [ℓ] using (hasDerivAt_id t).mul_const g0
    simpa [ℓ] using hObjDeriv.sub hlin
  have hpointwise :
      ∀ t ∈ Set.Icc (0 : ℝ) α,
        inner ℝ (gradient f (x + t • d)) d - g0 ≤ M * t * ‖d‖ ^ (2 : ℕ) := by
    intro t ht
    -- The derivative increment estimate is the only place where the Hessian maximum is used.
    simpa [g0, sub_le_iff_le_add, add_comm, add_left_comm, add_assoc] using
      directionalDerivativeIncrement_le f x d M t hM hM_pos ht.1
  have hIntegralLe :
      ∫ t in 0..α, (inner ℝ (gradient f (x + t • d)) d - g0) ≤
        ∫ t in 0..α, M * t * ‖d‖ ^ (2 : ℕ) := by
    exact intervalIntegral.integral_mono_on hα hψDerivInt hquadInt hpointwise
  have hIntegralEval :
      ∫ t in 0..α, M * t * ‖d‖ ^ (2 : ℕ) = (M / 2) * α ^ (2 : ℕ) * ‖d‖ ^ (2 : ℕ) := by
    have hcont : IntervalIntegrable (fun _ : ℝ ↦ M * ‖d‖ ^ (2 : ℕ)) volume 0 α :=
      intervalIntegrable_const
    have hid : IntervalIntegrable (fun t : ℝ ↦ t) volume 0 α :=
      continuous_id.intervalIntegrable 0 α
    calc
      ∫ t in 0..α, M * t * ‖d‖ ^ (2 : ℕ)
          = (M * ‖d‖ ^ (2 : ℕ)) * ∫ t in 0..α, t := by
              rw [show (fun t : ℝ ↦ M * t * ‖d‖ ^ (2 : ℕ)) =
                fun t : ℝ ↦ (M * ‖d‖ ^ (2 : ℕ)) * t by
                  funext t
                  ring, intervalIntegral.integral_const_mul]
      _ = (M * ‖d‖ ^ (2 : ℕ)) * (α ^ (2 : ℕ) / 2) := by
            rw [integral_id]
            ring
      _ = (M / 2) * α ^ (2 : ℕ) * ‖d‖ ^ (2 : ℕ) := by
            ring
  have hψBound :
      ψ α - ψ 0 ≤ (M / 2) * α ^ (2 : ℕ) * ‖d‖ ^ (2 : ℕ) := by
    rw [← hψDerivEq]
    exact le_trans hIntegralLe (by rw [hIntegralEval])
  -- Unfold the centered profile back to the original objective values.
  have hbase :
      f (x + α • d) - (f x + α * inner ℝ (gradient f x) d) ≤
        (M / 2) * α ^ (2 : ℕ) * ‖d‖ ^ (2 : ℕ) := by
    simpa [ψ, g0, LineSearch.profile_apply, LineSearch.profile_zero,
      add_assoc, add_left_comm, add_comm] using hψBound
  linarith

/-- Helper for Chapter11 Lemma 11.1.3: evaluating the quadratic model at the unconstrained trial
step `-g / (M * ‖d‖²)` gives the source square-over-norm decrease. -/
lemma interiorTrialDecreaseAtOptimalRayStep
    {obj0 g M dirNorm : ℝ}
    (hM : 0 < M)
    (hDirNorm : 0 < dirNorm) :
    let α0 := -g / (M * dirNorm ^ (2 : ℕ))
    obj0 - (obj0 + α0 * g + (M / 2) * α0 ^ (2 : ℕ) * dirNorm ^ (2 : ℕ)) =
      (1 / (2 * M)) * (g / dirNorm) ^ (2 : ℕ) := by
  let α0 := -g / (M * dirNorm ^ (2 : ℕ))
  have hM_ne : M ≠ 0 := ne_of_gt hM
  have hDirNorm_ne : dirNorm ≠ 0 := ne_of_gt hDirNorm
  -- Normalize the explicit trial-step formula to the target square expression.
  field_simp [α0, hM_ne, hDirNorm_ne]
  ring

/-- Helper for Chapter11 Lemma 11.1.3: when the unconstrained trial step lies beyond the
truncation radius, the quadratic model at the radius endpoint still gives the boundary decrease
estimate. -/
lemma boundaryTrialDecreaseAtRadius
    {g M dirNorm b : ℝ}
    (hM : 0 < M)
    (hDirNorm : 0 < dirNorm)
    (hb_nonneg : 0 ≤ b)
    (hb_le : b ≤ -g / (M * dirNorm ^ (2 : ℕ))) :
    -(b * g) - (M / 2) * b ^ (2 : ℕ) * dirNorm ^ (2 : ℕ) ≥ -(b / 2) * g := by
  have hden_pos : 0 < M * dirNorm ^ (2 : ℕ) := by
    exact mul_pos hM (sq_pos_of_pos hDirNorm)
  have hcore : b * (M * dirNorm ^ (2 : ℕ)) ≤ -g := by
    exact (le_div_iff₀ hden_pos).mp hb_le
  have hscaled : M * b ^ (2 : ℕ) * dirNorm ^ (2 : ℕ) ≤ -b * g := by
    nlinarith [hcore, hb_nonneg]
  -- The endpoint model is at least half of the linear decrease because `b ≤ α0`.
  nlinarith

/-- Chapter11 Lemma 11.1.3. Assume `d ∈ FD(x, X)` and `αStar` satisfies the source exact
line-search condition `(11.1.11)` on the truncated step domain
`feasibleDirectionStepSet X x d = Set.Icc 0 (Metric.infDist x Xᶜ / ‖d‖)`, encoded as both
`αStar ∈ feasibleDirectionStepSet X x d` and minimization of `α ↦ f (x + α • d)` on that set
because `IsMinOn` itself does not enforce set membership. If `M` is the source maximum
`max_(t ≥ 0) ‖∇² f (x + t • d)‖₂` along the ray, with the needed along-ray differentiability
bundled into `IsFeasibleDirectionHessianRayMaximum`, and `0 < M` so the coefficient
`1 / (2 * M)` matches the source formula, then either the source quadratic-model decrease
estimate `(11.1.12)` or the boundary-limited decrease estimate `(11.1.13)` holds. -/
theorem exactLineSearch_decrease_or_boundaryDecrease_of_feasibleDirection
    (f : Point → ℝ) (X : Set Point) (x d : Point) (M αStar : ℝ)
    (hd : d ∈ feasibleDirections x X)
    (hM : IsFeasibleDirectionHessianRayMaximum f x d M)
    (hM_pos : 0 < M)
    (hαStar_mem : αStar ∈ feasibleDirectionStepSet X x d)
    (hαStar :
      IsMinOn (fun α : ℝ ↦ f (x + α • d))
        (feasibleDirectionStepSet X x d) αStar) :
    f x - f (x + αStar • d) ≥
        (1 / (2 * M)) * (inner ℝ d (gradient f x) / ‖d‖) ^ (2 : ℕ) ∨
      f x - f (x + αStar • d) ≥
        -((Metric.infDist x Xᶜ) / (2 * ‖d‖)) * inner ℝ d (gradient f x) := by
  let _ := hαStar_mem
  let g : ℝ := inner ℝ (gradient f x) d
  let b : ℝ := Metric.infDist x Xᶜ / ‖d‖
  have hd_feasible : IsFeasibleDirectionAt X x d := (mem_feasibleDirections_iff x d X).mp hd
  have hd_ne : d ≠ 0 := hd_feasible.ne
  have hd_norm_pos : 0 < ‖d‖ := norm_pos_iff.mpr hd_ne
  have hb_nonneg : 0 ≤ b := by
    exact div_nonneg Metric.infDist_nonneg (norm_nonneg _)
  have hzero_mem : (0 : ℝ) ∈ feasibleDirectionStepSet X x d := by
    exact ⟨le_rfl, hb_nonneg⟩
  have hαStar_le_zero :
      f (x + αStar • d) ≤ f x := by
    -- Compare the exact minimizer with the zero step in the truncated feasible interval.
    have hmin := (isMinOn_iff.mp hαStar) 0 hzero_mem
    simpa [zero_smul] using hmin
  have hdrop_nonneg : 0 ≤ f x - f (x + αStar • d) := sub_nonneg.mpr hαStar_le_zero
  by_cases hg_nonneg : 0 ≤ g
  · have hright_nonpos :
        -((Metric.infDist x Xᶜ) / (2 * ‖d‖)) * inner ℝ d (gradient f x) ≤ 0 := by
      have hcoef_nonneg :
          0 ≤ (Metric.infDist x Xᶜ) / (2 * ‖d‖) := by
        exact div_nonneg Metric.infDist_nonneg (mul_nonneg (by norm_num) (norm_nonneg _))
      have hg'_nonneg : 0 ≤ inner ℝ d (gradient f x) := by
        simpa [g, real_inner_comm] using hg_nonneg
      have hprod_nonneg :
          0 ≤ ((Metric.infDist x Xᶜ) / (2 * ‖d‖)) * inner ℝ d (gradient f x) := by
        exact mul_nonneg hcoef_nonneg hg'_nonneg
      simpa [neg_mul, mul_assoc] using (neg_nonpos.mpr hprod_nonneg)
    exact Or.inr (le_trans hright_nonpos hdrop_nonneg)
  have hg_neg : g < 0 := lt_of_not_ge hg_nonneg
  let α0 : ℝ := -g / (M * ‖d‖ ^ (2 : ℕ))
  have hα0_nonneg : 0 ≤ α0 := by
    have hnum_nonneg : 0 ≤ -g := by linarith
    have hden_pos : 0 < M * ‖d‖ ^ (2 : ℕ) := by
      exact mul_pos hM_pos (sq_pos_of_pos hd_norm_pos)
    exact div_nonneg hnum_nonneg hden_pos.le
  by_cases hα0_mem : α0 ≤ b
  · have htrial_mem : α0 ∈ feasibleDirectionStepSet X x d := by
      exact ⟨hα0_nonneg, hα0_mem⟩
    have hopt :
        f (x + αStar • d) ≤ f (x + α0 • d) :=
      (isMinOn_iff.mp hαStar) α0 htrial_mem
    have hupper :
        f (x + α0 • d) ≤
          f x + α0 * g + (M / 2) * α0 ^ (2 : ℕ) * ‖d‖ ^ (2 : ℕ) := by
      simpa [g, α0] using rayQuadraticUpperModel f x d M α0 hM hM_pos hα0_nonneg
    have hdrop_lower :
        f x - f (x + αStar • d) ≥
          f x - (f x + α0 * g + (M / 2) * α0 ^ (2 : ℕ) * ‖d‖ ^ (2 : ℕ)) := by
      nlinarith
    have hrewrite :
        f x - (f x + α0 * g + (M / 2) * α0 ^ (2 : ℕ) * ‖d‖ ^ (2 : ℕ)) =
          (1 / (2 * M)) * (g / ‖d‖) ^ (2 : ℕ) := by
      simpa [α0] using
        interiorTrialDecreaseAtOptimalRayStep (obj0 := f x) (g := g) (M := M) (dirNorm := ‖d‖)
          hM_pos hd_norm_pos
    have hmain : (1 / (2 * M)) * (g / ‖d‖) ^ (2 : ℕ) ≤ f x - f (x + αStar • d) := by
      rw [← hrewrite]
      exact hdrop_lower
    refine Or.inl ?_
    simpa [g, real_inner_comm] using hmain
  · have hb_mem : b ∈ feasibleDirectionStepSet X x d := by
      exact ⟨hb_nonneg, le_rfl⟩
    have hopt :
        f (x + αStar • d) ≤ f (x + b • d) :=
      (isMinOn_iff.mp hαStar) b hb_mem
    have hupper :
        f (x + b • d) ≤
          f x + b * g + (M / 2) * b ^ (2 : ℕ) * ‖d‖ ^ (2 : ℕ) := by
      simpa [g, b] using rayQuadraticUpperModel f x d M b hM hM_pos hb_nonneg
    have hb_le_α0 : b ≤ -g / (M * ‖d‖ ^ (2 : ℕ)) := by
      exact le_of_lt (lt_of_not_ge hα0_mem)
    have hdrop_lower :
        f x - f (x + αStar • d) ≥
          -(b * g) - (M / 2) * b ^ (2 : ℕ) * ‖d‖ ^ (2 : ℕ) := by
      nlinarith
    have hboundary :
        -(b * g) - (M / 2) * b ^ (2 : ℕ) * ‖d‖ ^ (2 : ℕ) ≥ -(b / 2) * g :=
      boundaryTrialDecreaseAtRadius
        (g := g) (M := M) (dirNorm := ‖d‖) (b := b)
        hM_pos hd_norm_pos hb_nonneg hb_le_α0
    have hrewrite :
        -(b / 2) * g = -((Metric.infDist x Xᶜ) / (2 * ‖d‖)) * inner ℝ d (gradient f x) := by
      simp [b, g, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm]
    refine Or.inr ?_
    rw [← hrewrite]
    exact le_trans hboundary hdrop_lower

#print axioms IsFeasibleDirectionHessianRayMaximum
#print axioms feasibleDirectionStepSet

end Chapter11Lemma113
