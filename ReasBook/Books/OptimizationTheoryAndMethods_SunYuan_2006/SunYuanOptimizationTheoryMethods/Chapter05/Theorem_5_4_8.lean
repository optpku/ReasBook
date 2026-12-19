/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter02.Definition_2_5_extra_3
import SunYuanOptimizationTheoryMethods.Chapter05.Theorem_5_4_6
import SunYuanOptimizationTheoryMethods.Chapter05.Theorem_5_4_7
import ReasLib.Optimization.QuasiNewton.Wolfe

noncomputable section

open Filter Topology
open scoped Matrix.Norms.L2Operator

section Chapter05Theorem548

variable {n : ℕ}

local notation "Point" => EuclideanSpace ℝ (Fin n)

/-- The unscaled direction in (5.4.24). -/
def ScaledQuasiNewtonSetup.trialDirection
    {D : Set Point} {F : Point → Point} (A : ScaledQuasiNewtonSetup F D)
    (k : ℕ) : Point := -(A.BInv k (F (A.x k)))

/-- Wolfe–Powell with a unit trial first, (5.4.30)–(5.4.33). The parameter
restriction on sufficient decrease is the one in §2.5.1. -/
structure WolfeScaledQuasiNewtonSearch
    {D : Set Point} {f : Point → ℝ} (A : ScaledQuasiNewtonSetup (gradient f) D)
    (z : Point) (ρ σ : ℝ) : Prop where
  posDef : ∀ k, (A.matrix k).PosDef
  avoids : ∀ k, A.x k ≠ z
  rho_lt_half : ρ < 1 / 2
  accepted : ∀ k, WolfePowellCondition
    (LineSearch.profile f (A.x k) (A.trialDirection k))
    (fun t ↦ inner ℝ (gradient f (A.x k + t • A.trialDirection k)) (A.trialDirection k))
    ρ σ (A.α k)
  unit_first : ∀ k, WolfePowellCondition
    (LineSearch.profile f (A.x k) (A.trialDirection k))
    (fun t ↦ inner ℝ (gradient f (A.x k + t • A.trialDirection k)) (A.trialDirection k))
    ρ σ 1 → A.α k = 1

private theorem hessianRatio_as_secant
    {D : Set Point} {f : Point → ℝ} (A : ScaledQuasiNewtonSetup (gradient f) D)
    (z : Point)
    (herr : Tendsto (quasiNewtonHessianSecantErrorRatio f z A.matrix A.x) atTop (𝓝 0)) :
    Tendsto (quasiNewtonSecantErrorRatio (gradient f) z A.B A.x) atTop (𝓝 0) := by
  simpa only [quasiNewtonHessianSecantErrorRatio_eq_secantErrorRatio,
    ScaledQuasiNewtonSetup.matrix_toEuclideanCLM] using! herr

/-- Passing from the scaled step to the unscaled residual, equation (5.4.34). -/
theorem WolfeScaledQuasiNewtonSearch.relativeResidual
    {D : Set Point} {f : Point → ℝ} {A : ScaledQuasiNewtonSetup (gradient f) D}
    {z : Point} {ρ σ : ℝ} (hs : WolfeScaledQuasiNewtonSearch A z ρ σ)
    (hx : Tendsto A.x atTop (𝓝 z))
    (herr : Tendsto (quasiNewtonHessianSecantErrorRatio f z A.matrix A.x) atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop,
      ‖gradient f (A.x k) + fderiv ℝ (gradient f) z (A.trialDirection k)‖ ≤
        ε * ‖A.trialDirection k‖ := by
  intro ε hε
  filter_upwards [(hessianRatio_as_secant A z herr).eventually (gt_mem_nhds hε)] with k hk
  let d := A.trialDirection k
  have hd : d ≠ 0 := by
    have hdesc := A.descent_of_posDef k (hs.posDef k) (A.ne_zero_of_ne_limit hx k (hs.avoids k))
    change inner ℝ (gradient f (A.x k)) d < 0 at hdesc
    intro he
    simp [he] at hdesc
  have hstep : A.x (k + 1) - A.x k = A.α k • d := by
    rw [A.update]
    simp only [d, ScaledQuasiNewtonSetup.trialDirection, smul_neg, sub_eq_add_neg]
    abel
  let H := fderiv ℝ (gradient f) z
  have hBd : (A.B k - H) d = -(gradient f (A.x k) + H d) := by
    rw [ContinuousLinearMap.sub_apply, show A.B k d = -gradient f (A.x k) from
      (map_neg (A.B k) _).trans (congrArg Neg.neg (A.rightInverse k _))]
    abel
  have hα := (hs.accepted k).step_pos
  change ‖(A.B k - H) (A.x (k + 1) - A.x k)‖ / ‖A.x (k + 1) - A.x k‖ < ε at hk
  rw [hstep, map_smul, hBd, norm_smul, norm_smul, norm_neg,
    mul_div_mul_left _ _ (norm_ne_zero_iff.mpr hα.ne')] at hk
  exact ((div_lt_iff₀ (norm_pos_iff.mpr hd)).mp hk).le

/-- Sun–Yuan, Theorem 5.4.8. The full step passes both tests eventually. -/
theorem scaledQuasiNewton_eventually_unit_of_hessianSecantError
    {D : Set Point} (f : Point → ℝ) (h : QuasiNewtonMinimizer D f)
    (A : ScaledQuasiNewtonSetup (gradient f) D)
    {ρ σ : ℝ} (hs : WolfeScaledQuasiNewtonSearch A h.xStar ρ σ)
    (hx : Tendsto A.x atTop (𝓝 h.xStar))
    (herr : Tendsto (quasiNewtonHessianSecantErrorRatio f h.xStar A.matrix A.x)
      atTop (𝓝 0)) : ∀ᶠ k in atTop, A.α k = 1 := by
  have hp := (hs.accepted 0).parameters
  obtain ⟨c, hc, hl⟩ := h.coercive
  have hgrad : ∀ᶠ y in 𝓝 h.xStar, HasGradientAt f (gradient f y) y := by
    filter_upwards [h.open_domain.mem_nhds h.strong_local_min.mem] with y hy
    exact (h.differentiable hy).hasGradientAt
  have hw := QuasiNewton.eventually_wolfe_unit_step hp.rho_pos hs.rho_lt_half
    (hp.rho_pos.trans hp.rho_lt_sigma) hp.sigma_lt_one hc hl hgrad
    h.strictGradient h.gradient_eq_zero hx (hs.relativeResidual hx herr)
  filter_upwards [hw] with k hk
  apply hs.unit_first
  refine ⟨hp, one_pos, ?_, ?_⟩
  · simpa only [LineSearch.profile, one_smul, zero_smul, add_zero, mul_one] using hk.1
  · simpa only [one_smul, zero_smul, add_zero] using hk.2

/-- The step-size conclusion of Theorem 5.4.8. -/
theorem scaledQuasiNewton_stepsizes_tendsto_one_of_hessianSecantError
    {D : Set Point} (f : Point → ℝ) (h : QuasiNewtonMinimizer D f)
    (A : ScaledQuasiNewtonSetup (gradient f) D)
    {ρ σ : ℝ} (hs : WolfeScaledQuasiNewtonSearch A h.xStar ρ σ)
    (hx : Tendsto A.x atTop (𝓝 h.xStar))
    (herr : Tendsto (quasiNewtonHessianSecantErrorRatio f h.xStar A.matrix A.x)
      atTop (𝓝 0)) : Tendsto A.α atTop (𝓝 1) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [scaledQuasiNewton_eventually_unit_of_hessianSecantError f h A hs hx herr]
    with k hk using hk.symm

/-- The superlinear conclusion of Theorem 5.4.8. -/
theorem scaledQuasiNewton_qsuperlinear_of_hessianSecantError
    {D : Set Point} (f : Point → ℝ) (h : QuasiNewtonMinimizer D f)
    (A : ScaledQuasiNewtonSetup (gradient f) D)
    {ρ σ : ℝ} (hs : WolfeScaledQuasiNewtonSearch A h.xStar ρ σ)
    (hx : Tendsto A.x atTop (𝓝 h.xStar))
    (herr : Tendsto (quasiNewtonHessianSecantErrorRatio f h.xStar A.matrix A.x)
      atTop (𝓝 0)) : HasQSuperlinearConvergenceTo A.x h.xStar :=
  h.superlinear_of_stepsizes A hx (hessianRatio_as_secant A h.xStar herr)
    (scaledQuasiNewton_stepsizes_tendsto_one_of_hessianSecantError f h A hs hx herr)

end Chapter05Theorem548
