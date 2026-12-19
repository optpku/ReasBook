/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter02.Definition_2_5_extra_3
import SunYuanOptimizationTheoryMethods.Chapter02.Lemma_2_5_6
import SunYuanOptimizationTheoryMethods.Chapter01.Definition_1_2_28
import SunYuanOptimizationTheoryMethods.Chapter01.Theorem_1_3_14
import SunYuanOptimizationTheoryMethods.Chapter01.Theorem_1_3_19.HessianBounds
import SunYuanOptimizationTheoryMethods.Chapter01.Theorem_1_3_17
import SunYuanOptimizationTheoryMethods.Chapter03.Algorithm_3_6_extra_2
import SunYuanOptimizationTheoryMethods.Chapter03.Definition_3_5_1
import SunYuanOptimizationTheoryMethods.Chapter03.Lemma_3_6_3
import SunYuanOptimizationTheoryMethods.Chapter03.Theorem_3_2_2.ConvergenceRates
import SunYuanOptimizationTheoryMethods.Chapter03.Theorem_3_4_1
import SunYuanOptimizationTheoryMethods.Chapter03.Theorem_3_6_2
import SunYuanOptimizationTheoryMethods.Chapter03.Theorem_3_6_6
import SunYuanOptimizationTheoryMethods.Chapter05.Algorithm_5_1_1
import SunYuanOptimizationTheoryMethods.Chapter05.Definition_5_1_extra_3
import SunYuanOptimizationTheoryMethods.Chapter05.Definition_5_2_extra_1
import SunYuanOptimizationTheoryMethods.Chapter05.Theorem_5_3_5
import SunYuanOptimizationTheoryMethods.Chapter05.Theorem_5_2_2
import SunYuanOptimizationTheoryMethods.Chapter05.Theorem_5_4_23.Ambient
import SunYuanOptimizationTheoryMethods.Chapter05.Theorem_5_4_23.Assumptions
import SunYuanOptimizationTheoryMethods.Chapter05.Theorem_5_4_23.Suboptimality
import SunYuanOptimizationTheoryMethods.Chapter05.Theorem_5_4_23.Run
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Convex.Extrema
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.ToLin

noncomputable section

open Filter
open Asymptotics
open scoped Matrix.Norms.L2Operator
open RestrictedBroydenAmbient

section Chapter05Theorem5423

variable {n : ℕ}

namespace RestrictedBroydenRun

/-- Secondary compatibility alias for the canonical Chapter 3 superlinear convergence owner on a
restricted-Broyden run. -/
abbrev ConvergesQSuperlinearlyTo
    {D : Set (Point n)} {f : Point n → ℝ}
    (xStar : Point n) (A : RestrictedBroydenRun D f) : Prop :=
  HasSuperlinearConvergenceTo A xStar

/-- The compatibility `Q`-superlinear owner keeps the traditional `superlinear` accessor name
for downstream run-level consumers. -/
theorem ConvergesQSuperlinearlyTo.superlinear
    {D : Set (Point n)} {f : Point n → ℝ}
    {xStar : Point n} {A : RestrictedBroydenRun D f}
    (hA : ConvergesQSuperlinearlyTo xStar A) :
    ((fun k ↦ ‖A (k + 1) - xStar‖) =o[atTop] fun k ↦ ‖A k - xStar‖) :=
  hA.isLittleO

/-- Helper for Chapter05 Theorem 5.4.23: the chapter-level superlinear convergence owner
packages directly into the source-facing restricted-Broyden convergence class. -/
theorem convergesQSuperlinearlyTo_of_hasSuperlinearConvergenceTo
    {D : Set (Point n)} {f : Point n → ℝ}
    {xStar : Point n} {A : RestrictedBroydenRun D f}
    (hA : HasSuperlinearConvergenceTo A xStar) :
    ConvergesQSuperlinearlyTo xStar A := by
  -- The two owners record the same convergence data on the same iterate sequence.
  exact ⟨hA.tendsto, hA.isLittleO⟩

end RestrictedBroydenRun

/-- Helper for Chapter05 Theorem 5.4.23: if a vector sequence does not converge to `0`, then a
fixed positive lower bound for its norms occurs frequently along that sequence. -/
lemma frequentlyNormGe_of_not_tendsto_zero
    {E : Type*} [NormedAddCommGroup E]
    (u : ℕ → E)
    (hNot : ¬ Tendsto u atTop (nhds (0 : E))) :
    ∃ ε > 0, ∃ᶠ k : ℕ in atTop, ε ≤ ‖u k‖ := by
  have hNotNorm : ¬ Tendsto (fun k : ℕ ↦ ‖u k‖) atTop (nhds (0 : ℝ)) := by
    intro hNorm
    apply hNot
    -- Vanishing norms are exactly convergence of the ambient vector sequence to `0`.
    simpa [tendsto_iff_dist_tendsto_zero, dist_eq_norm] using hNorm
  have hNormChar :
      Tendsto (fun k : ℕ ↦ ‖u k‖) atTop (nhds (0 : ℝ)) ↔
        ∀ ε > 0, ∃ N, ∀ n ≥ N, dist (‖u n‖) 0 < ε := by
    exact Metric.tendsto_atTop
  rw [hNormChar] at hNotNorm
  push_neg at hNotNorm
  rcases hNotNorm with ⟨ε, hε, hFail⟩
  refine ⟨ε, hε, ?_⟩
  rw [frequently_atTop]
  intro N
  rcases hFail N with ⟨n, hnN, hn⟩
  refine ⟨n, hnN, ?_⟩
  simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg _)] using hn

/-- Helper for Chapter05 Theorem 5.4.23: the restricted-Broyden Hessian update is the
inverse-form Broyden convex-class update with the secant data swapped. This lets us reuse the
existing positive-definiteness theorem for the inverse-form class. -/
theorem restricted_broyden_hessian_update_posDef_of_posDef
    (B : MatrixN n) (s y : Point n) (θ : ℝ)
    (hB : B.PosDef)
    (hθ : θ ∈ Set.Ioo (0 : ℝ) 1)
    (hcurv : 0 < dotProduct s y)
    (hquad : 0 < dotProduct s (Matrix.toEuclideanLin B s)) :
    (restrictedBroydenHessianUpdate B s y θ).PosDef := by
  have hθ_nonneg : 0 ≤ θ := le_of_lt hθ.1
  have hBsymm : B.IsSymm := by
    simpa using hB.isHermitian
  have hExplicit :
      restrictedBroydenHessianUpdate B s y θ =
        broydenClassInverseUpdate B y s θ := by
    calc
      restrictedBroydenHessianUpdate B s y θ
          = broydenClassHessianUpdate B s y θ := by
              rw [broydenClassHessianUpdate_eq_explicitUpdate B hBsymm s y θ
                (ne_of_gt hcurv) hquad]
              rfl
      _ = θ • bfgsInverseUpdate B y s + (1 - θ) • dfpInverseUpdate B y s := by
        have hBfgs :
            bfgsHessianUpdate B s y = dfpInverseUpdate B y s := by
          simpa [bfgsHessianUpdate, dotProduct_comm] using
            (dfpInverseUpdate_eq_symmetricMatrixForm hBsymm y s).symm
        simp [broydenClassHessianUpdate, dfpDualHessianUpdate_eq_bfgsInverseUpdate, hBfgs]
      _ = broydenClassInverseUpdate B y s θ := by
        simp [broydenClassInverseUpdate, add_comm]
  have hPos :
      (broydenClassInverseUpdate B y s θ).PosDef := by
    exact
      (broydenClassInverseUpdate_posDef_iff
        B hB y s θ hθ_nonneg (ne_of_gt (by simpa [dotProduct_comm] using hcurv))).2
        (by simpa [dotProduct_comm] using hcurv)
  simpa [hExplicit] using hPos

namespace RestrictedBroydenMethod

/-- Helper for Chapter05 Theorem 5.4.23: positive definiteness of the initial matrix propagates
through every restricted-Broyden Hessian update. -/
theorem matrices_posDef_of_initial_posDef
    {D : Set (Point n)} {f : Point n → ℝ}
    (A : RestrictedBroydenMethod D f) (hB0_posDef : A.B0.PosDef) :
    ∀ k : ℕ, (A.B k).PosDef := by
  intro k
  induction k with
  | zero =>
      simpa [A.toRestrictedBroydenRun.B_zero] using hB0_posDef
  | succ k hk =>
      rcases A.stepSpec k with
        ⟨_, _, _, hθ, hcurv, hquad, hupdate, _, _, _⟩
      simpa [hupdate] using
        restricted_broyden_hessian_update_posDef_of_posDef
          (A.B k)
          (A.x (k + 1) - A.x k)
          (A.g (k + 1) - A.g k)
          A.θ
          hk
          hθ
          hcurv
          hquad

/-- Helper for Chapter05 Theorem 5.4.23: the realized restricted-Broyden Newton step
`sₖ = xₖ₊₁ - xₖ`. -/
def step
    {D : Set (Point n)} {f : Point n → ℝ}
    (A : RestrictedBroydenMethod D f) : ℕ → Point n :=
  fun k ↦ A.x (k + 1) - A.x k

/-- Helper for Chapter05 Theorem 5.4.23: the inexact-Newton residual
`rₖ = fderiv (gradient f) (xₖ) sₖ + gₖ` attached to the actual restricted-Broyden step. -/
def residual
    {D : Set (Point n)} {f : Point n → ℝ}
    (A : RestrictedBroydenMethod D f) : ℕ → Point n :=
  fun k ↦ fderiv ℝ (gradient f) (A.x k) (step A k) + A.g k

/-- Helper for Chapter05 Theorem 5.4.23: the normalized residual ratio used as the forcing
sequence for the restricted-Broyden inexact-Newton package. -/
def forcing
    {D : Set (Point n)} {f : Point n → ℝ}
    (A : RestrictedBroydenMethod D f) : ℕ → ℝ :=
  fun k ↦ if A.g k = 0 then 0 else ‖residual A k‖ / ‖A.g k‖

/-- Helper for Chapter05 Theorem 5.4.23: a zero recorded gradient forces the realized
restricted-Broyden step to vanish. -/
lemma step_eq_zero_of_gradient_eq_zero
    {D : Set (Point n)} {f : Point n → ℝ}
    (A : RestrictedBroydenMethod D f) {k : ℕ}
    (hg : A.g k = 0) :
    step A k = 0 := by
  rcases A.stepSpec k with ⟨hd, _, hx, _, _, _, _, _, _, _⟩
  calc
    step A k = A.α k • A.d k := by
      simp [step, hx]
    _ = A.α k • (-Matrix.toEuclideanLin ((A.B k)⁻¹) (A.g k)) := by rw [hd]
    _ = 0 := by simp [hg]

/-- Helper for Chapter05 Theorem 5.4.23: every realized restricted-Broyden step is the stored
steplength times the stored search direction. -/
lemma step_eq_smul_direction
    {D : Set (Point n)} {f : Point n → ℝ}
    (A : RestrictedBroydenMethod D f) (k : ℕ) :
    step A k = A.α k • A.d k := by
  rcases A.stepSpec k with ⟨_, _, hx, _, _, _, _, _, _, _⟩
  simp [step, hx]

/-- Helper for Chapter05 Theorem 5.4.23: the concrete forcing sequence is pointwise
nonnegative because it is either zero or a norm ratio. -/
lemma forcing_nonneg
    {D : Set (Point n)} {f : Point n → ℝ}
    (A : RestrictedBroydenMethod D f) (k : ℕ) :
    0 ≤ forcing A k := by
  by_cases hg : A.g k = 0
  · simp [forcing, hg]
  · rw [forcing, if_neg hg]
    exact div_nonneg (norm_nonneg _) (norm_nonneg _)

/-- Helper for Chapter05 Theorem 5.4.23: positive secant curvature rules out a zero recorded
gradient at every restricted-Broyden stage. -/
lemma gradient_ne
    {D : Set (Point n)} {f : Point n → ℝ}
    (A : RestrictedBroydenMethod D f) (k : ℕ) :
    A.g k ≠ 0 := by
  intro hg
  have hstep : step A k = 0 :=
    step_eq_zero_of_gradient_eq_zero A hg
  rcases A.stepSpec k with ⟨_, _, _, _, _, hquad, _, _, _, _⟩
  have hquadStep :
      0 < dotProduct (step A k) (Matrix.toEuclideanLin (A.B k) (step A k)) := by
    simpa [step] using hquad
  simpa [hstep] using hquadStep

/-- Helper for Chapter05 Theorem 5.4.23: a positive-definite restricted-Broyden stage makes the
stored Newton direction a Chapter 1 descent direction. -/
theorem direction_isDescentDirectionAt
    {D : Set (Point n)} {f : Point n → ℝ}
    (A : RestrictedBroydenMethod D f) {k : ℕ}
    (hB_pos : (A.B k).PosDef) :
    IsDescentDirectionAt f (A k) (A.d k) := by
  have hGrad : gradient f (A k) = A.g k := by
    simpa using (A.hasGradientAt k).gradient
  have hg_ne : A.g k ≠ 0 :=
    A.gradient_ne k
  have hInvPos : ((A.B k)⁻¹).PosDef := by
    simpa using hB_pos.inv
  have hQuad :
      0 < dotProduct (A.g k) (Matrix.toEuclideanLin ((A.B k)⁻¹) (A.g k)) := by
    have hg_ne' : (A.g k).1 ≠ 0 := by
      simpa using hg_ne
    simpa using hInvPos.dotProduct_mulVec_pos hg_ne'
  have hDir : A.d k = -Matrix.toEuclideanLin ((A.B k)⁻¹) (A.g k) :=
    (A.stepSpec k).1
  rw [isDescentDirectionAt_iff, hGrad]
  simpa [hDir, PiLp.inner_apply, dotProduct, mul_comm] using neg_neg_of_pos hQuad

/-- Helper for Chapter05 Theorem 5.4.23: with the concrete step, residual, and forcing data,
the restricted-Broyden run is an inexact Newton sequence for `gradient f`. -/
theorem is_inexact_newton
    {D : Set (Point n)} (f : Point n → ℝ)
    (h : HasRestrictedBroydenLocalSuperlinearAssumptions D f)
    (A : RestrictedBroydenMethod D f) :
    IsInexactNewtonSequence (gradient f) A (step A) (residual A) (forcing A) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k
    simpa [(h.hessian_hasFDerivAt (A.x k) (A.iterates_mem k)).fderiv] using
      h.hessian_hasFDerivAt (A.x k) (A.iterates_mem k)
  · intro k
    have hg : gradient f (A.x k) = A.g k := by
      simpa using (A.hasGradientAt k).gradient
    rw [residual, hg]
    abel
  · intro k
    have hg : gradient f (A.x k) = A.g k := by
      simpa using (A.hasGradientAt k).gradient
    by_cases hgk : A.g k = 0
    · have hstep : step A k = 0 :=
        step_eq_zero_of_gradient_eq_zero A hgk
      have hres : residual A k = 0 := by
        simp [residual, hstep, hgk]
      simp [forcing, hg, hgk, hres]
    · have hgnorm_ne : ‖A.g k‖ ≠ 0 := by
        exact norm_ne_zero_iff.mpr hgk
      rw [forcing, if_neg hgk, hg]
      have hratio :
          ‖residual A k‖ / ‖A.g k‖ * ‖A.g k‖ = ‖residual A k‖ := by
        field_simp [hgnorm_ne]
      exact le_of_eq hratio.symm
  · intro k
    simp [step]

end RestrictedBroydenMethod

/-- Helper for Chapter05 Theorem 5.4.23: once the restricted-Broyden iterates converge to
`xStar`, the realized steps `xₖ₊₁ - xₖ` converge to zero. -/
theorem restricted_broyden_step_tendsto_zero_of_tendsto
    {D : Set (Point n)} {f : Point n → ℝ}
    {xStar : Point n} {A : RestrictedBroydenMethod D f}
    (hA : Tendsto A atTop (nhds xStar)) :
    Tendsto (RestrictedBroydenMethod.step A) atTop (nhds 0) := by
  have hShift : Tendsto (fun k : ℕ ↦ A (k + 1)) atTop (nhds xStar) := by
    exact hA.comp (tendsto_add_atTop_nat 1)
  have hSub :
      Tendsto (fun k : ℕ ↦ A (k + 1) - A k) atTop (nhds (xStar - xStar)) :=
    hShift.sub hA
  change Tendsto (fun k : ℕ ↦ A.x (k + 1) - A.x k) atTop (nhds 0)
  simpa using hSub

/-- Helper for Chapter05 Theorem 5.4.23: if a restricted-Broyden subsequence already converges
to `xStar` and its realized steps vanish, then the one-step-shifted subsequence converges to the
same limit. -/
theorem RestrictedBroydenMethod.shiftedSubsequence_tendsto_of_step_tendsto_zero_local
    {D : Set (Point n)} {f : Point n → ℝ}
    (A : RestrictedBroydenMethod D f)
    {xStar : Point n} {s : ℕ → ℕ}
    (hsTendsto : Tendsto (fun i ↦ A (s i)) atTop (nhds xStar))
    (hStepZero : Tendsto (fun i ↦ RestrictedBroydenMethod.step A (s i)) atTop (nhds 0)) :
    Tendsto (fun i ↦ A (s i + 1)) atTop (nhds xStar) := by
  have hStepEq :
      Tendsto (fun i ↦ A (s i + 1) - A (s i)) atTop (nhds 0) := by
    -- Rewrite the realized step once so the shifted subsequence is a sum with the current tail.
    simpa [RestrictedBroydenMethod.step] using hStepZero
  have hShift :
      Tendsto (fun i ↦ (A (s i + 1) - A (s i)) + A (s i)) atTop (nhds (0 + xStar)) :=
    hStepEq.add hsTendsto
  -- The shifted iterate is exactly the current iterate plus the realized step.
  simpa using hShift

/-- Helper for Chapter05 Theorem 5.4.23: convergence of the iterates to `h.xStar` already forces
the recorded gradient norms to vanish. This keeps the support file independent from the main-file
postprocessing theorem of the same mathematical content. -/
theorem restrictedBroyden_gradientNorm_tendsto_zero_of_tendsto_local
    (f : Point n → ℝ) (D : Set (Point n))
    (h : HasRestrictedBroydenLocalSuperlinearAssumptions D f)
    (A : RestrictedBroydenMethod D f)
    (hA : Tendsto A atTop (nhds h.xStar)) :
    Tendsto (fun k ↦ ‖A.g k‖) atTop (nhds 0) := by
  have hGradAt : ContinuousAt (gradient f) h.xStar := by
    -- The source `C²` package supplies continuity of `gradient f` at the distinguished limit.
    exact (h.hessian_hasFDerivAt h.xStar h.xStar_mem).continuousAt
  have hGradTendsto :
      Tendsto (fun k ↦ A.g k) atTop (nhds (gradient f h.xStar)) := by
    have hAmbient :
        Tendsto (fun k ↦ gradient f (A k)) atTop (nhds (gradient f h.xStar)) :=
      hGradAt.tendsto.comp hA
    have hEq :
        ∀ᶠ k in atTop, gradient f (A k) = A.g k := by
      filter_upwards [] with k
      simpa using (A.hasGradientAt k).gradient
    -- Rewrite the ambient gradient trace back to the stored run gradient.
    exact hAmbient.congr' hEq
  have hGradStarZero : gradient f h.xStar = 0 := by
    -- The distinguished local minimizer is stationary.
    rw [gradient, IsLocalMin.fderiv_eq_zero h.isLocalMin, map_zero]
  -- Apply norm continuity at the stationary gradient value.
  simpa [hGradStarZero] using hGradTendsto.norm

/-- Helper for Chapter05 Theorem 5.4.23: if the recorded gradient norms do not tend to `0`, some
strictly increasing subsequence stays uniformly away from `0`. -/
theorem restrictedBroyden_extractLargeGradientSubsequence_of_not_tendsto_zero
    {D : Set (Point n)} {f : Point n → ℝ}
    (A : RestrictedBroydenMethod D f)
    (hNot : ¬ Tendsto (fun k ↦ ‖A.g k‖) atTop (nhds 0)) :
    ∃ εg > 0, ∃ s : ℕ → ℕ, StrictMono s ∧ ∀ i : ℕ, εg ≤ ‖A.g (s i)‖ := by
  obtain ⟨εg, hεg, hFreq⟩ :=
    frequentlyNormGe_of_not_tendsto_zero (fun k ↦ ‖A.g k‖) hNot
  obtain ⟨s, hsMono, hsLarge⟩ := Filter.extraction_of_frequently_atTop hFreq
  refine ⟨εg, hεg, s, hsMono, ?_⟩
  intro i
  -- Every extracted stage keeps the same positive lower gradient floor.
  simpa using hsLarge i

/-- Helper for Chapter05 Theorem 5.4.23: if the next-gradient quotient is not little-`o` of the
current gradient norm, a strictly increasing subsequence carries a fixed positive lower bound for
that quotient. -/
theorem restrictedBroyden_extractBadNextGradientSubsequence_of_not_isLittleO
    {D : Set (Point n)} {f : Point n → ℝ}
    (A : RestrictedBroydenMethod D f)
    (hNot :
      ¬ ((fun k ↦ ‖A.g (k + 1)‖) =o[atTop] fun k ↦ ‖gradient f (A k)‖)) :
    ∃ c > 0, ∃ s : ℕ → ℕ, StrictMono s ∧
      ∀ i : ℕ, c * ‖gradient f (A (s i))‖ ≤ ‖A.g (s i + 1)‖ := by
  rw [Asymptotics.isLittleO_iff] at hNot
  push_neg at hNot
  rcases hNot with ⟨c, hc, hFail⟩
  have hFreq :
      ∃ᶠ k : ℕ in atTop, c * ‖gradient f (A k)‖ < ‖A.g (k + 1)‖ := by
    -- Turn the failure of the eventual quotient bound into frequent bad stages.
    simpa [not_le, mul_comm] using hFail
  obtain ⟨s, hsMono, hsBad⟩ := Filter.extraction_of_frequently_atTop hFreq
  refine ⟨c, hc, s, hsMono, ?_⟩
  intro i
  -- Every extracted stage still carries the same lower quotient bound.
  exact (hsBad i).le

/-- Helper for Chapter05 Theorem 5.4.23: on the local source ball, `gradient f` inherits the
needed `C¹` regularity from the `C²` objective package. -/
theorem restrictedBroyden_gradientContDiffOnBall_local
    (f : Point n → ℝ) (D : Set (Point n))
    (h : HasRestrictedBroydenLocalSuperlinearAssumptions D f) :
    ContDiffOn ℝ 1 (gradient f) (Metric.ball h.xStar h.ε) := by
  let U : Set (Point n) := Metric.ball h.xStar h.ε
  have hU_open : IsOpen U := by
    simp [U]
  have hC2On_ball : ContDiffOn ℝ 2 f U := h.contDiffOn.mono h.ball_subset_domain
  have hC1fderiv : ContDiffOn ℝ 1 (fderiv ℝ f) U := by
    simpa using hC2On_ball.fderiv_of_isOpen hU_open (by norm_num)
  -- Rewrite the gradient as the Riesz representative of the Fréchet derivative.
  change ContDiffOn ℝ 1 (fun x ↦ (InnerProductSpace.toDual ℝ (Point n)).symm (fderiv ℝ f x)) U
  exact (InnerProductSpace.toDual ℝ (Point n)).symm.contDiff.comp_contDiffOn hC1fderiv

/-- Helper for Chapter05 Theorem 5.4.23: the source Hessian-Lipschitz hypothesis becomes the
exact `fderiv ℝ (gradient f)` difference estimate needed for local gradient Lipschitz control. -/
theorem restrictedBroydenFDerivGradientLipschitzOnBall_local
    (f : Point n → ℝ) (D : Set (Point n))
    (h : HasRestrictedBroydenLocalSuperlinearAssumptions D f) :
    ∀ x xBar,
      x ∈ Metric.ball h.xStar h.ε →
      xBar ∈ Metric.ball h.xStar h.ε →
      ‖fderiv ℝ (gradient f) xBar - fderiv ℝ (gradient f) x‖ ≤ h.γ * ‖xBar - x‖ := by
  intro x xBar hx hxBar
  -- Rewrite both derivatives to the concrete Hessian field before using the source bound.
  calc
    ‖fderiv ℝ (gradient f) xBar - fderiv ℝ (gradient f) x‖
        = ‖((Matrix.toEuclideanCLM : MatrixN n ≃⋆ₐ[ℝ] Point n →L[ℝ] Point n) (h.hessian xBar)) -
            ((Matrix.toEuclideanCLM : MatrixN n ≃⋆ₐ[ℝ] Point n →L[ℝ] Point n) (h.hessian x))‖ := by
            rw [(h.hessian_hasFDerivAt xBar (h.ball_subset_domain hxBar)).fderiv,
              (h.hessian_hasFDerivAt x (h.ball_subset_domain hx)).fderiv]
    _ = ‖h.hessian xBar - h.hessian x‖ := by
          simpa using (Matrix.cstar_norm_def (h.hessian xBar - h.hessian x)).symm
    _ ≤ h.γ * ‖xBar - x‖ := h.hessian_lipschitz x xBar hx hxBar

/-- Helper for Chapter05 Theorem 5.4.23: on the source ball, the Fréchet derivative of
`gradient f` has a uniform operator-norm bound. -/
theorem restrictedBroydenFDerivGradientNormLeOnBall_local
    (f : Point n → ℝ) (D : Set (Point n))
    (h : HasRestrictedBroydenLocalSuperlinearAssumptions D f) :
    ∃ M > 0, ∀ x ∈ Metric.ball h.xStar h.ε, ‖fderiv ℝ (gradient f) x‖ ≤ M := by
  let M0 : ℝ := ‖h.hessian h.xStar‖ + max h.γ 0 * h.ε
  let M : ℝ := M0 + 1
  have hM0_nonneg : 0 ≤ M0 := by
    dsimp [M0]
    exact add_nonneg (norm_nonneg _) (mul_nonneg (le_max_right h.γ 0) h.ε_pos.le)
  refine ⟨M, by
    dsimp [M]
    linarith, ?_⟩
  intro x hx
  have hxStar_ball : h.xStar ∈ Metric.ball h.xStar h.ε := by
    simpa [Metric.mem_ball] using h.ε_pos
  have hdiff_norm :
      ‖h.hessian x - h.hessian h.xStar‖ ≤ max h.γ 0 * h.ε := by
    calc
      ‖h.hessian x - h.hessian h.xStar‖ ≤ h.γ * ‖x - h.xStar‖ :=
        h.hessian_lipschitz h.xStar x hxStar_ball hx
      _ ≤ max h.γ 0 * ‖x - h.xStar‖ := by
        gcongr
        exact le_max_left h.γ 0
      _ ≤ max h.γ 0 * h.ε := by
        have hx_norm_lt : ‖x - h.xStar‖ < h.ε := by
          simpa [Metric.mem_ball, dist_eq_norm, norm_sub_rev] using hx
        exact mul_le_mul_of_nonneg_left hx_norm_lt.le (le_max_right h.γ 0)
  have hmatrix_norm :
      ‖h.hessian x‖ ≤ ‖h.hessian h.xStar‖ + max h.γ 0 * h.ε := by
    have htriangle :
        ‖h.hessian x‖ ≤ ‖h.hessian x - h.hessian h.xStar‖ + ‖h.hessian h.xStar‖ := by
      simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using
        (norm_add_le (h.hessian x - h.hessian h.xStar) (h.hessian h.xStar))
    calc
      ‖h.hessian x‖ ≤ ‖h.hessian x - h.hessian h.xStar‖ + ‖h.hessian h.xStar‖ := htriangle
      _ ≤ max h.γ 0 * h.ε + ‖h.hessian h.xStar‖ := by
        gcongr
      _ = ‖h.hessian h.xStar‖ + max h.γ 0 * h.ε := by ring
  have hmatrix_norm_M : ‖h.hessian x‖ ≤ M := by
    dsimp [M, M0]
    linarith
  -- Rewrite the derivative through the concrete Hessian representative and bound its norm.
  calc
    ‖fderiv ℝ (gradient f) x‖
        = ‖((Matrix.toEuclideanCLM : MatrixN n ≃⋆ₐ[ℝ] Point n →L[ℝ] Point n) (h.hessian x))‖ := by
            rw [(h.hessian_hasFDerivAt x (h.ball_subset_domain hx)).fderiv]
    _ = ‖h.hessian x‖ := by
          simpa using (Matrix.cstar_norm_def (h.hessian x)).symm
    _ ≤ M := hmatrix_norm_M

/-- Helper for Chapter05 Theorem 5.4.23: the source-ball Hessian bound makes `gradient f`
Lipschitz on that same ball with one uniform constant. -/
theorem restrictedBroyden_gradientLipschitzOnBall_local
    (f : Point n → ℝ) (D : Set (Point n))
    (h : HasRestrictedBroydenLocalSuperlinearAssumptions D f) :
    ∃ L : NNReal, LipschitzOnWith L (gradient f) (Metric.ball h.xStar h.ε) := by
  obtain ⟨M, hM, hBound⟩ := restrictedBroydenFDerivGradientNormLeOnBall_local f D h
  let L : NNReal := ⟨M, hM.le⟩
  have hBallConvex : Convex ℝ (Metric.ball h.xStar h.ε) := by
    simpa using convex_ball h.xStar h.ε
  have hGradDiff :
      ∀ x ∈ Metric.ball h.xStar h.ε, DifferentiableAt ℝ (gradient f) x := by
    intro x hx
    exact
      ((restrictedBroyden_gradientContDiffOnBall_local f D h).contDiffAt
        (Metric.isOpen_ball.mem_nhds hx)).differentiableAt (by norm_num)
  refine ⟨L, ?_⟩
  rw [lipschitzOnWith_iff_norm_sub_le]
  intro x hx y hy
  have hxy :
      ‖gradient f x - gradient f y‖ ≤ M * ‖x - y‖ := by
    simpa [norm_sub_rev] using
      hBallConvex.norm_image_sub_le_of_norm_fderiv_le
        (fun z hz ↦ hGradDiff z hz)
        hBound
        hy
        hx
  -- Repackage the norm form as the `dist` form expected by `LipschitzOnWith`.
  change ‖gradient f x - gradient f y‖ ≤ ((⟨M, hM.le⟩ : NNReal) : ℝ) * ‖x - y‖
  simpa [L] using hxy

/-- Helper for Chapter05 Theorem 5.4.23: on the source ball, the first-order Taylor remainder
for `gradient f` along the realized restricted-Broyden step is quadratic in the step norm. -/
theorem restrictedBroydenGradientRemainderNorm_le_stepSq_onBall
    (f : Point n → ℝ) (D : Set (Point n))
    (h : HasRestrictedBroydenLocalSuperlinearAssumptions D f)
    (A : RestrictedBroydenMethod D f) (k : ℕ)
    (hxk : A k ∈ Metric.ball h.xStar h.ε)
    (hxk1 : A (k + 1) ∈ Metric.ball h.xStar h.ε) :
    ‖A.g (k + 1) - RestrictedBroydenMethod.residual A k‖ ≤
      ((max h.γ 0) / 2) * ‖RestrictedBroydenMethod.step A k‖ ^ (2 : ℕ) := by
  let U : Set (Point n) := Metric.ball h.xStar h.ε
  let γNN : NNReal := ⟨max h.γ 0, le_max_right h.γ 0⟩
  have hU_open : IsOpen U := by
    simp [U]
  have hU_convex : Convex ℝ U := by
    simpa [U] using (convex_ball h.xStar h.ε)
  have hGradDiff : DifferentiableOn ℝ (gradient f) U := by
    exact (restrictedBroyden_gradientContDiffOnBall_local f D h).differentiableOn (by norm_num)
  have hLip :
      LipschitzOnWith γNN (fderiv ℝ (gradient f)) U := by
    intro x hx y hy
    have hLip' :
        ‖fderiv ℝ (gradient f) y - fderiv ℝ (gradient f) x‖ ≤ h.γ * ‖y - x‖ :=
      restrictedBroydenFDerivGradientLipschitzOnBall_local f D h x y hx hy
    have hLipReal :
        ‖fderiv ℝ (gradient f) x - fderiv ℝ (gradient f) y‖ ≤
          (γNN : ℝ) * dist x y := by
      calc
        ‖fderiv ℝ (gradient f) x - fderiv ℝ (gradient f) y‖
            = ‖fderiv ℝ (gradient f) y - fderiv ℝ (gradient f) x‖ := by
                rw [norm_sub_rev]
        _ ≤ h.γ * ‖y - x‖ := hLip'
        _ = h.γ * dist x y := by simp [dist_eq_norm, norm_sub_rev]
        _ ≤ max h.γ 0 * dist x y := by
              gcongr
              exact le_max_left h.γ 0
        _ = (γNN : ℝ) * dist x y := by
              rfl
    -- Convert the Hessian-Lipschitz bound to the `dist` surface expected by the Taylor owner.
    simpa [edist_dist, dist_eq_norm, ENNReal.ofReal_mul, γNN.2] using
      (ENNReal.ofReal_le_ofReal hLipReal)
  have hstep_mem :
      A k + RestrictedBroydenMethod.step A k ∈ U := by
    simpa [U, RestrictedBroydenMethod.step, sub_eq_add_neg, add_assoc] using hxk1
  have hTaylor :=
    quadraticRemainderBoundAlongSegment_of_fderiv_lipschitzOn
      U
      (gradient f)
      (A k)
      (RestrictedBroydenMethod.step A k)
      γNN
      hU_open
      hU_convex
      hxk
      hGradDiff
      hLip
      hstep_mem
  have hTaylorReal :
      ‖gradient f (A (k + 1)) - (gradient f (A k) + fderiv ℝ (gradient f) (A k)
          (RestrictedBroydenMethod.step A k))‖ ≤
        ((max h.γ 0) / 2) * ‖RestrictedBroydenMethod.step A k‖ ^ (2 : ℕ) := by
    have hTaylorCast :
        ‖gradient f (A (k + 1)) - (gradient f (A k) + fderiv ℝ (gradient f) (A k)
            (RestrictedBroydenMethod.step A k))‖ ≤
          (((γNN : ℝ) / 2) * ‖RestrictedBroydenMethod.step A k‖ ^ (2 : ℕ)) := by
      simpa [RestrictedBroydenMethod.step, sub_eq_add_neg, add_assoc, add_left_comm, add_comm]
        using hTaylor
    have hcoef : ((γNN : ℝ) / 2) = ((max h.γ 0) / 2) := by
      rfl
    exact hcoef ▸ hTaylorCast
  have hgk : gradient f (A k) = A.g k := by
    simpa using (A.hasGradientAt k).gradient
  have hgk1 : gradient f (A (k + 1)) = A.g (k + 1) := by
    simpa using (A.hasGradientAt (k + 1)).gradient
  -- Rewrite the generic Taylor remainder into the concrete restricted-Broyden residual.
  simpa [RestrictedBroydenMethod.residual, RestrictedBroydenMethod.step, hgk, hgk1,
    sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using hTaylorReal

/-- Helper for Chapter05 Theorem 5.4.23: on the source ball, the restricted-Broyden residual is
controlled by the next gradient norm plus the quadratic Taylor remainder term. -/
theorem restrictedBroydenResidualNorm_le_nextGradient_add_stepSq_onBall
    (f : Point n → ℝ) (D : Set (Point n))
    (h : HasRestrictedBroydenLocalSuperlinearAssumptions D f)
    (A : RestrictedBroydenMethod D f) (k : ℕ)
    (hxk : A k ∈ Metric.ball h.xStar h.ε)
    (hxk1 : A (k + 1) ∈ Metric.ball h.xStar h.ε) :
    ‖RestrictedBroydenMethod.residual A k‖ ≤
      ‖A.g (k + 1)‖ + ((max h.γ 0) / 2) * ‖RestrictedBroydenMethod.step A k‖ ^ (2 : ℕ) := by
  have hRemainder :
      ‖A.g (k + 1) - RestrictedBroydenMethod.residual A k‖ ≤
        ((max h.γ 0) / 2) * ‖RestrictedBroydenMethod.step A k‖ ^ (2 : ℕ) :=
    restrictedBroydenGradientRemainderNorm_le_stepSq_onBall f D h A k hxk hxk1
  -- Split the residual into the next gradient plus the local Taylor defect.
  have hTriangle :
      ‖RestrictedBroydenMethod.residual A k‖ ≤
        ‖A.g (k + 1)‖ + ‖A.g (k + 1) - RestrictedBroydenMethod.residual A k‖ := by
    calc
      ‖RestrictedBroydenMethod.residual A k‖
          = ‖A.g (k + 1) - (A.g (k + 1) - RestrictedBroydenMethod.residual A k)‖ := by
              abel_nf
      _ ≤ ‖A.g (k + 1)‖ + ‖A.g (k + 1) - RestrictedBroydenMethod.residual A k‖ := by
            exact norm_sub_le _ _
  linarith

/-- Helper for Chapter05 Theorem 5.4.23: on the local source ball, the concrete forcing term is
bounded by the next-gradient quotient plus the quadratic Taylor remainder quotient. -/
theorem restrictedBroyden_forcing_le_nextGradientQuotient_add_stepSq_onBall
    (f : Point n → ℝ) (D : Set (Point n))
    (h : HasRestrictedBroydenLocalSuperlinearAssumptions D f)
    (A : RestrictedBroydenMethod D f) (k : ℕ)
    (hxk : A k ∈ Metric.ball h.xStar h.ε)
    (hxk1 : A (k + 1) ∈ Metric.ball h.xStar h.ε) :
    RestrictedBroydenMethod.forcing A k ≤
      ‖A.g (k + 1)‖ / ‖A.g k‖ +
        (((max h.γ 0) / 2) * ‖RestrictedBroydenMethod.step A k‖ ^ (2 : ℕ)) / ‖A.g k‖ := by
  have hResidual :
      ‖RestrictedBroydenMethod.residual A k‖ ≤
        ‖A.g (k + 1)‖ + ((max h.γ 0) / 2) * ‖RestrictedBroydenMethod.step A k‖ ^ (2 : ℕ) :=
    restrictedBroydenResidualNorm_le_nextGradient_add_stepSq_onBall f D h A k hxk hxk1
  have hgk_ne : A.g k ≠ 0 :=
    A.gradient_ne k
  have hgnorm_pos : 0 < ‖A.g k‖ :=
    norm_pos_iff.mpr hgk_ne
  -- Divide the residual estimate by the positive current gradient norm to expose the forcing
  -- quotient and its two natural summands.
  rw [RestrictedBroydenMethod.forcing, if_neg hgk_ne]
  have hdiv :
      ‖RestrictedBroydenMethod.residual A k‖ / ‖A.g k‖ ≤
        (‖A.g (k + 1)‖ + ((max h.γ 0) / 2) * ‖RestrictedBroydenMethod.step A k‖ ^ (2 : ℕ)) /
          ‖A.g k‖ :=
    div_le_div_of_nonneg_right hResidual (le_of_lt hgnorm_pos)
  simpa [add_div] using hdiv

/-- Helper for Chapter05 Theorem 5.4.23: on the source ball, the next recorded gradient norm is
controlled by the restricted-Broyden residual plus the same quadratic Taylor remainder term. -/
theorem restrictedBroyden_nextGradientNorm_le_residualNorm_add_stepSq_onBall
    (f : Point n → ℝ) (D : Set (Point n))
    (h : HasRestrictedBroydenLocalSuperlinearAssumptions D f)
    (A : RestrictedBroydenMethod D f) (k : ℕ)
    (hxk : A k ∈ Metric.ball h.xStar h.ε)
    (hxk1 : A (k + 1) ∈ Metric.ball h.xStar h.ε) :
    ‖A.g (k + 1)‖ ≤
      ‖RestrictedBroydenMethod.residual A k‖ +
        ((max h.γ 0) / 2) * ‖RestrictedBroydenMethod.step A k‖ ^ (2 : ℕ) := by
  have hRemainder :
      ‖A.g (k + 1) - RestrictedBroydenMethod.residual A k‖ ≤
        ((max h.γ 0) / 2) * ‖RestrictedBroydenMethod.step A k‖ ^ (2 : ℕ) :=
    restrictedBroydenGradientRemainderNorm_le_stepSq_onBall f D h A k hxk hxk1
  have hTriangle :
      ‖A.g (k + 1)‖ ≤
        ‖RestrictedBroydenMethod.residual A k‖ +
          ‖A.g (k + 1) - RestrictedBroydenMethod.residual A k‖ := by
    -- Split the next gradient into the residual plus the local Taylor defect.
    calc
      ‖A.g (k + 1)‖
          = ‖RestrictedBroydenMethod.residual A k +
              (A.g (k + 1) - RestrictedBroydenMethod.residual A k)‖ := by
              abel_nf
      _ ≤ ‖RestrictedBroydenMethod.residual A k‖ +
            ‖A.g (k + 1) - RestrictedBroydenMethod.residual A k‖ := by
            exact norm_add_le _ _
  linarith

/-- Helper for Chapter05 Theorem 5.4.23: once the restricted-Broyden iterates converge to
`h.xStar`, both the current and next iterates are eventually inside the local source ball. -/
theorem restrictedBroyden_eventually_mem_ball_pair_of_tendsto_local
    (f : Point n → ℝ) (D : Set (Point n))
    (h : HasRestrictedBroydenLocalSuperlinearAssumptions D f)
    (A : RestrictedBroydenMethod D f)
    (hA : Tendsto A atTop (nhds h.xStar)) :
    ∀ᶠ k in atTop,
      A k ∈ Metric.ball h.xStar h.ε ∧
        A (k + 1) ∈ Metric.ball h.xStar h.ε := by
  have hBall :
      ∀ᶠ k in atTop, A k ∈ Metric.ball h.xStar h.ε := by
    -- Convergence puts the current iterate in the local source ball eventually.
    exact hA.eventually (Metric.ball_mem_nhds h.xStar h.ε_pos)
  have hBallShift :
      ∀ᶠ k in atTop, A (k + 1) ∈ Metric.ball h.xStar h.ε := by
    -- The same holds for the one-step shift of the iterate sequence.
    exact (hA.comp (Filter.tendsto_add_atTop_nat 1)).eventually
      (Metric.ball_mem_nhds h.xStar h.ε_pos)
  filter_upwards [hBall, hBallShift] with k hk hk1
  exact ⟨hk, hk1⟩

/-- Helper for Chapter05 Theorem 5.4.23: eventual source-ball control plus vanishing same-index
iterate differences turns the corresponding same-index gradient differences to `0` by the local
gradient Lipschitz bound. -/
theorem restrictedBroyden_currentNextGradientDifference_tendstoZero_of_ballPair_local
    (f : Point n → ℝ) (D : Set (Point n))
    (h : HasRestrictedBroydenLocalSuperlinearAssumptions D f)
    (A : RestrictedBroydenMethod D f)
    {s : ℕ → ℕ}
    (hBall :
      ∀ᶠ i in atTop,
        A (s i) ∈ Metric.ball h.xStar h.ε ∧
          A (s i + 1) ∈ Metric.ball h.xStar h.ε)
    (hStepZero : Tendsto (fun i ↦ A (s i + 1) - A (s i)) atTop (nhds 0)) :
    Tendsto (fun i ↦ A.g (s i + 1) - A.g (s i)) atTop (nhds 0) := by
  obtain ⟨L, hLip⟩ := restrictedBroyden_gradientLipschitzOnBall_local f D h
  have hMajor :
      ∀ᶠ i in atTop,
        ‖A.g (s i + 1) - A.g (s i)‖ ≤ (L : ℝ) * ‖A (s i + 1) - A (s i)‖ := by
    filter_upwards [hBall] with i hi
    rcases hi with ⟨hiCur, hiNext⟩
    have hGradCur : gradient f (A (s i)) = A.g (s i) := by
      simpa using (A.hasGradientAt (s i)).gradient
    have hGradNext : gradient f (A (s i + 1)) = A.g (s i + 1) := by
      simpa using (A.hasGradientAt (s i + 1)).gradient
    -- Apply the source-ball Lipschitz estimate at the current and shifted subsequence terms.
    simpa [dist_eq_norm, hGradCur, hGradNext] using
      hLip.dist_le_mul (A (s i + 1)) hiNext (A (s i)) hiCur
  have hStepNormZero :
      Tendsto (fun i ↦ ‖A (s i + 1) - A (s i)‖) atTop (nhds 0) := by
    -- Norm continuity turns the vanishing iterate difference into a scalar majorant.
    simpa using hStepZero.norm
  have hMajorZero :
      Tendsto (fun i ↦ (L : ℝ) * ‖A (s i + 1) - A (s i)‖) atTop (nhds 0) := by
    -- Fixed scalar multiples preserve the same-index step-difference limit.
    simpa [mul_comm] using
      ((tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (L : ℝ)) atTop (nhds (L : ℝ))).mul
        hStepNormZero)
  have hGradNormZero :
      Tendsto (fun i ↦ ‖A.g (s i + 1) - A.g (s i)‖) atTop (nhds 0) := by
    -- Squeeze the gradient-difference norm below the vanishing Lipschitz majorant.
    exact
      squeeze_zero'
        (Eventually.of_forall fun i ↦ norm_nonneg _)
        hMajor
        hMajorZero
  -- Vanishing norm is exactly convergence of the gradient difference to the zero vector.
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa using hGradNormZero

/-- Helper for Chapter05 Theorem 5.4.23: on real Euclidean space, `dotProduct` is the inner
product with reversed arguments. -/
lemma dotProduct_eq_inner_support (u v : Point n) :
    dotProduct u v = inner ℝ v u := by
  -- Rewrite the coordinate `dotProduct` once so Wolfe curvature matches the inner-product
  -- formulas used by the directional-ratio estimates.
  simpa using (EuclideanSpace.inner_eq_star_dotProduct v u).symm

/-- Helper for Chapter05 Theorem 5.4.23: once a same-index restricted-Broyden subsequence and its
one-step shift both stay inside the source ball and the realized steps tend to `0`, the Wolfe
curvature inequality forces the normalized directional derivative to tend to `0`. -/
theorem RestrictedBroydenMethod.directionalRatio_tendsto_zero_of_ballPair_stepZero
    (f : Point n → ℝ) (D : Set (Point n))
    (h : HasRestrictedBroydenLocalSuperlinearAssumptions D f)
    (A : RestrictedBroydenMethod D f)
    (hB0_posDef : A.B0.PosDef)
    {s : ℕ → ℕ}
    (hBallPair :
      ∀ᶠ i in atTop,
        A (s i) ∈ Metric.ball h.xStar h.ε ∧
          A (s i + 1) ∈ Metric.ball h.xStar h.ε)
    (hStepZero : Tendsto (fun i ↦ RestrictedBroydenMethod.step A (s i)) atTop (nhds 0)) :
    Tendsto (fun i ↦ inner ℝ (gradient f (A (s i))) (A.d (s i)) / ‖A.d (s i)‖) atTop (nhds 0) := by
  have hB_posDef : ∀ k : ℕ, (A.B k).PosDef :=
    A.matrices_posDef_of_initial_posDef hB0_posDef
  have hStepVecZero :
      Tendsto (fun i ↦ A (s i + 1) - A (s i)) atTop (nhds 0) := by
    -- Rewrite the realized step back to the literal same-index iterate difference.
    simpa [RestrictedBroydenMethod.step] using hStepZero
  have hDiffZero :
      Tendsto (fun i ↦ A.g (s i + 1) - A.g (s i)) atTop (nhds 0) :=
    restrictedBroyden_currentNextGradientDifference_tendstoZero_of_ballPair_local
      f D h A hBallPair hStepVecZero
  rcases wolfePowellParameters_iff.mp (inferInstance : WolfePowellParameters A.rho A.sigma) with
    ⟨_, _, hSigma_lt_one⟩
  have hOneSubSigmaPos : 0 < 1 - A.sigma := by
    linarith
  have hMajor :
      ∀ᶠ i in atTop,
        -(inner ℝ (gradient f (A (s i))) (A.d (s i)) / ‖A.d (s i)‖) ≤
          (1 / (1 - A.sigma)) * ‖A.g (s i + 1) - A.g (s i)‖ := by
    filter_upwards [] with i
    have hDescent :
        inner ℝ (gradient f (A (s i))) (A.d (s i)) < 0 := by
      -- Positive definiteness keeps the localized search direction a strict descent direction.
      simpa [isDescentDirectionAt_iff, (A.hasGradientAt (s i)).gradient] using
        A.direction_isDescentDirectionAt (hB_posDef (s i))
    have hdPos : 0 < ‖A.d (s i)‖ := by
      exact norm_pos_iff.mpr <| by
        intro hdZero
        simpa [hdZero] using hDescent
    have hCurv :
        A.sigma * inner ℝ (gradient f (A (s i))) (A.d (s i)) ≤
          inner ℝ (gradient f (A (s i + 1))) (A.d (s i)) := by
      simpa [dotProduct_eq_inner_support, real_inner_comm,
        (A.hasGradientAt (s i)).gradient, (A.hasGradientAt (s i + 1)).gradient] using
        A.curvature (s i)
    have hDiffLower :
        (1 - A.sigma) * (-(inner ℝ (gradient f (A (s i))) (A.d (s i)))) ≤
          inner ℝ (A.g (s i + 1) - A.g (s i)) (A.d (s i)) := by
      have hDiffEq :
          inner ℝ (A.g (s i + 1) - A.g (s i)) (A.d (s i)) =
            inner ℝ (gradient f (A (s i + 1))) (A.d (s i)) -
              inner ℝ (gradient f (A (s i))) (A.d (s i)) := by
        rw [inner_sub_left, (A.hasGradientAt (s i + 1)).gradient, (A.hasGradientAt (s i)).gradient]
      rw [hDiffEq]
      linarith
    have hDiffNorm :
        inner ℝ (A.g (s i + 1) - A.g (s i)) (A.d (s i)) ≤
          ‖A.g (s i + 1) - A.g (s i)‖ * ‖A.d (s i)‖ :=
      real_inner_le_norm _ _
    have hBoundRaw :
        (1 - A.sigma) * (-(inner ℝ (gradient f (A (s i))) (A.d (s i)))) ≤
          ‖A.g (s i + 1) - A.g (s i)‖ * ‖A.d (s i)‖ :=
      le_trans hDiffLower hDiffNorm
    have hDiv :
        -(inner ℝ (gradient f (A (s i))) (A.d (s i)) / ‖A.d (s i)‖) ≤
          ‖A.g (s i + 1) - A.g (s i)‖ / (1 - A.sigma) := by
      have hMul :
          (1 - A.sigma) * (-(inner ℝ (gradient f (A (s i))) (A.d (s i)) / ‖A.d (s i)‖)) ≤
            ‖A.g (s i + 1) - A.g (s i)‖ := by
        have hScaled :
            ((1 - A.sigma) * (-(inner ℝ (gradient f (A (s i))) (A.d (s i))))) /
                ‖A.d (s i)‖ ≤
              ‖A.g (s i + 1) - A.g (s i)‖ := by
          exact (div_le_iff₀ hdPos).2 <| by
            simpa [mul_assoc, mul_left_comm, mul_comm] using hBoundRaw
        simpa [neg_div, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hScaled
      exact (le_div_iff₀ hOneSubSigmaPos).2 <| by simpa [mul_comm] using hMul
    simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hDiv
  have hDiffNormZero :
      Tendsto (fun i ↦ ‖A.g (s i + 1) - A.g (s i)‖) atTop (nhds 0) := by
    -- Norm continuity turns the gradient-difference limit into a scalar majorant.
    simpa using hDiffZero.norm
  have hMajorZero :
      Tendsto (fun i ↦ (1 / (1 - A.sigma)) * ‖A.g (s i + 1) - A.g (s i)‖) atTop (nhds 0) := by
    -- Fixed scalar multiples preserve the same-index gradient-difference limit.
    simpa [mul_comm] using
      ((tendsto_const_nhds :
        Tendsto (fun _ : ℕ ↦ (1 / (1 - A.sigma))) atTop (nhds (1 / (1 - A.sigma)))).mul
        hDiffNormZero)
  have hRatioNegZero :
      Tendsto
        (fun i ↦ -(inner ℝ (gradient f (A (s i))) (A.d (s i)) / ‖A.d (s i)‖))
        atTop
        (nhds 0) := by
    have hNonneg :
        ∀ᶠ i in atTop,
          0 ≤ -(inner ℝ (gradient f (A (s i))) (A.d (s i)) / ‖A.d (s i)‖) := by
      filter_upwards [] with i
      have hDescent :
          inner ℝ (gradient f (A (s i))) (A.d (s i)) < 0 := by
        -- Positive definiteness keeps the localized search direction a strict descent direction.
        simpa [isDescentDirectionAt_iff, (A.hasGradientAt (s i)).gradient] using
          A.direction_isDescentDirectionAt (hB_posDef (s i))
      have hdPos : 0 < ‖A.d (s i)‖ := by
        exact norm_pos_iff.mpr <| by
          intro hdZero
          simpa [hdZero] using hDescent
      have hDivNeg :
          inner ℝ (gradient f (A (s i))) (A.d (s i)) / ‖A.d (s i)‖ < 0 :=
        div_neg_of_neg_of_pos hDescent hdPos
      linarith
    -- Squeeze the normalized directional derivative between `0` and the vanishing curvature
    -- majorant on the localized ball pair.
    exact squeeze_zero' hNonneg hMajor hMajorZero
  -- Negating the normalized directional derivative recovers the textbook quantity itself.
  simpa using hRatioNegZero.neg

/-- Helper for Chapter05 Theorem 5.4.23: the Wolfe-Powell restricted-Broyden objective trace is
antitone because each Armijo step decreases the objective along a strict descent direction. -/
theorem restrictedBroyden_objective_antitone_of_localWolfe_support
    (f : Point n → ℝ) {D : Set (Point n)}
    (A : RestrictedBroydenMethod D f)
    (hB0_posDef : A.B0.PosDef) :
    Antitone (fun k ↦ f (A k)) := by
  have hB_posDef : ∀ k : ℕ, (A.B k).PosDef :=
    A.matrices_posDef_of_initial_posDef hB0_posDef
  refine antitone_nat_of_succ_le ?_
  intro k
  have hDescent : IsDescentDirectionAt f (A k) (A.d k) :=
    A.direction_isDescentDirectionAt (hB_posDef k)
  have hgk : gradient f (A k) = A.g k := by
    simpa using (A.hasGradientAt k).gradient
  rcases A.stepSpec k with ⟨_, hα, _, _, _, _, _, hParams, hArmijo, _⟩
  rcases wolfePowellParameters_iff.mp hParams with ⟨hρ, _, _⟩
  have hDirNeg : dotProduct (A.g k) (A.d k) < 0 := by
    -- Positive definiteness keeps the accepted search direction strictly descending.
    simpa [isDescentDirectionAt_iff, hgk, dotProduct, PiLp.inner_apply, mul_comm] using hDescent
  have hArmijoTerm_nonpos :
      A.rho * A.α k * dotProduct (A.g k) (A.d k) ≤ 0 := by
    have hscale_pos : 0 < A.rho * A.α k := by
      positivity
    have hArmijoTerm_neg :
        A.rho * A.α k * dotProduct (A.g k) (A.d k) < 0 := by
      nlinarith [hscale_pos, hDirNeg]
    linarith
  -- Combine Armijo decrease with negativity of the directional derivative.
  calc
    f (A (k + 1))
        ≤ f (A k) + A.rho * A.α k * dotProduct (A.g k) (A.d k) := by
            simpa [dotProduct, PiLp.inner_apply, mul_comm] using hArmijo
    _ ≤ f (A k) := by
          linarith

/-- Helper for Chapter05 Theorem 5.4.23: once the Wolfe-Powell objective trace is antitone,
every iterate stays in the anchored lower level set at `A 0`. -/
theorem restrictedBroyden_iterates_mem_lowerLevelSetOn_start_support
    (f : Point n → ℝ) {D : Set (Point n)}
    (A : RestrictedBroydenMethod D f)
    (hObjAntitone : Antitone (fun k ↦ f (A k))) :
    ∀ k : ℕ, A k ∈ lowerLevelSetOn D f (A 0) := by
  intro k
  -- Pair domain membership with objective monotonicity along the run.
  rw [mem_lowerLevelSetOn]
  exact ⟨A.iterates_mem k, hObjAntitone (Nat.zero_le k)⟩

/-- Helper for Chapter05 Theorem 5.4.23: a strict quadratic start-gap witness traps the anchored
lower level set in a closed ball around `h.xStar`. This support-local spelling keeps the
ambient-cluster localization route available without depending on the later aggregate file. -/
theorem HasRestrictedBroydenLocalSuperlinearAssumptions.lowerLevelSetOn_subset_closedBall_of_gap_support
    {f : Point n → ℝ} {D : Set (Point n)}
    (h : HasRestrictedBroydenLocalSuperlinearAssumptions D f)
    {x0 : Point n} {c R : ℝ}
    (hc_pos : 0 < c)
    (hR_nonneg : 0 ≤ R)
    (hSubopt : ∀ x ∈ D, c * ‖x - h.xStar‖ ^ (2 : ℕ) ≤ f x - f h.xStar)
    (hx0_gap : f x0 - f h.xStar < c * R ^ (2 : ℕ)) :
    ∀ ⦃x : Point n⦄, x ∈ lowerLevelSetOn D f x0 → x ∈ Metric.closedBall h.xStar R := by
  intro x hx
  rcases hx with ⟨hxD, hxLevel⟩
  rw [Metric.mem_closedBall]
  have hUpperGap : f x - f h.xStar ≤ f x0 - f h.xStar := by
    -- The anchored lower-level-set condition compares the current objective value to the start.
    linarith
  have hBarrier :
      c * ‖x - h.xStar‖ ^ (2 : ℕ) < c * R ^ (2 : ℕ) := by
    -- Combine the domain quadratic barrier with the strict start-gap witness once.
    exact lt_of_le_of_lt (hSubopt x hxD) (lt_of_le_of_lt hUpperGap hx0_gap)
  have hSq :
      ‖x - h.xStar‖ ^ (2 : ℕ) < R ^ (2 : ℕ) := by
    -- Cancel the positive quadratic coefficient to expose the distance bound.
    nlinarith [hBarrier, hc_pos]
  have hSqLe : ‖x - h.xStar‖ ^ (2 : ℕ) ≤ R ^ (2 : ℕ) :=
    le_of_lt hSq
  have hNormLe : ‖x - h.xStar‖ ≤ R := by
    -- Nonnegativity of both radii upgrades the squared estimate to the metric estimate.
    exact (sq_le_sq₀ (norm_nonneg _) hR_nonneg).1 <| by
      simpa [pow_two] using hSqLe
  simpa [dist_eq_norm] using hNormLe

/-- Helper for Chapter05 Theorem 5.4.23: the same strict quadratic start-gap witness upgrades the
anchored lower-level-set localization to an open ball. -/
theorem HasRestrictedBroydenLocalSuperlinearAssumptions.lowerLevelSetOn_subset_ball_of_gap_support
    {f : Point n → ℝ} {D : Set (Point n)}
    (h : HasRestrictedBroydenLocalSuperlinearAssumptions D f)
    {x0 : Point n} {c R : ℝ}
    (hc_pos : 0 < c)
    (hR_pos : 0 < R)
    (hSubopt : ∀ x ∈ D, c * ‖x - h.xStar‖ ^ (2 : ℕ) ≤ f x - f h.xStar)
    (hx0_gap : f x0 - f h.xStar < c * R ^ (2 : ℕ)) :
    ∀ ⦃x : Point n⦄, x ∈ lowerLevelSetOn D f x0 → x ∈ Metric.ball h.xStar R := by
  intro x hx
  rcases hx with ⟨hxD, hxLevel⟩
  rw [Metric.mem_ball, dist_eq_norm]
  have hUpperGap : f x - f h.xStar ≤ f x0 - f h.xStar := by
    -- The same anchored lower-level-set comparison feeds the open-ball upgrade.
    linarith
  have hBarrier :
      c * ‖x - h.xStar‖ ^ (2 : ℕ) < c * R ^ (2 : ℕ) := by
    -- Use the strict start-gap witness against the domain quadratic barrier.
    exact lt_of_le_of_lt (hSubopt x hxD) (lt_of_le_of_lt hUpperGap hx0_gap)
  by_contra hNotBall
  have hRLe : R ≤ ‖x - h.xStar‖ := le_of_not_gt hNotBall
  have hPowLt : ‖x - h.xStar‖ ^ (2 : ℕ) < R ^ (2 : ℕ) := by
    nlinarith [hBarrier, hc_pos]
  have hPowGe : R ^ (2 : ℕ) ≤ ‖x - h.xStar‖ ^ (2 : ℕ) := by
    -- A failure of the strict radius estimate contradicts the strict squared-radius bound.
    nlinarith [hRLe, hR_pos, norm_nonneg (x - h.xStar)]
  exact (not_le.mpr hPowLt) hPowGe

/-- Helper for Chapter05 Theorem 5.4.23: under the anchored local-Wolfe start condition, the
entire restricted-Broyden run stays inside the source ball. -/
theorem restrictedBroyden_iterates_mem_ball_of_localWolfe_support
    (f : Point n → ℝ) (D : Set (Point n))
    (h : HasRestrictedBroydenLocalSuperlinearAssumptions D f)
    (A : RestrictedBroydenMethod D f)
    (hB0_posDef : A.B0.PosDef)
    (hStartLevel_local :
      lowerLevelSetOn D f (A 0) ⊆ Metric.ball h.xStar h.ε) :
    ∀ k : ℕ, A k ∈ Metric.ball h.xStar h.ε := by
  have hObjAntitone :
      Antitone (fun k ↦ f (A k)) :=
    restrictedBroyden_objective_antitone_of_localWolfe_support f A hB0_posDef
  intro k
  -- The anchored lower-level-set localization turns the antitone objective trace into ball
  -- membership for every iterate.
  exact
    hStartLevel_local <|
      restrictedBroyden_iterates_mem_lowerLevelSetOn_start_support f A hObjAntitone k

/-- Helper for Chapter05 Theorem 5.4.23: a strict start-gap witness already puts every ambient
cluster of a local-Wolfe subsequence back into the open source ball. This support-local owner is
the closed-ball-to-ball bridge needed whenever the contradiction route wants ambient-cluster
gradient continuity. -/
theorem restrictedBroyden_ambientCluster_memBall_of_gap_localWolfe_support
    (f : Point n → ℝ) (D : Set (Point n))
    (h : HasRestrictedBroydenLocalSuperlinearAssumptions D f)
    (A : RestrictedBroydenMethod D f)
    (hB0_posDef : A.B0.PosDef)
    {c R : ℝ}
    (hc_pos : 0 < c)
    (hR_nonneg : 0 ≤ R)
    (hR_lt : R < h.ε)
    (hSubopt : ∀ x ∈ D, c * ‖x - h.xStar‖ ^ (2 : ℕ) ≤ f x - f h.xStar)
    (hStartGap : f (A 0) - f h.xStar < c * R ^ (2 : ℕ))
    {xBar : Point n} {s : ℕ → ℕ}
    (hsTendsto : Tendsto (fun i ↦ A (s i)) atTop (nhds xBar)) :
    xBar ∈ Metric.ball h.xStar h.ε := by
  have hObjAntitone : Antitone (fun k ↦ f (A k)) :=
    restrictedBroyden_objective_antitone_of_localWolfe_support f A hB0_posDef
  have hClosed : IsClosed (Metric.closedBall h.xStar R) :=
    Metric.isClosed_closedBall
  have hEventuallyClosedBall :
      ∀ᶠ i in atTop, A (s i) ∈ Metric.closedBall h.xStar R := by
    filter_upwards [] with i
    -- Every subsequence term stays in the anchored lower level set, so the strict start-gap
    -- localization places it inside the same closed ball.
    exact
      h.lowerLevelSetOn_subset_closedBall_of_gap_support hc_pos hR_nonneg hSubopt hStartGap <|
        restrictedBroyden_iterates_mem_lowerLevelSetOn_start_support f A hObjAntitone (s i)
  have hxBarClosed : xBar ∈ Metric.closedBall h.xStar R :=
    hClosed.mem_of_tendsto hsTendsto hEventuallyClosedBall
  have hxBarLe : dist xBar h.xStar ≤ R := by
    simpa [Metric.mem_closedBall] using hxBarClosed
  -- Upgrade the closed-ball radius bound to the requested source-ball membership using `R < ε`.
  exact lt_of_le_of_lt hxBarLe hR_lt

/-- Helper for Chapter05 Theorem 5.4.23: the localized Wolfe-Powell objective drops already tend
to `0` because the objective trace is antitone and bounded below by `f h.xStar`. -/
lemma restrictedBroyden_objectiveDrop_tendstoZero_of_localWolfe_support
    (f : Point n → ℝ) (D : Set (Point n))
    (h : HasRestrictedBroydenLocalSuperlinearAssumptions D f)
    (A : RestrictedBroydenMethod D f)
    (hB0_posDef : A.B0.PosDef) :
    Tendsto (fun k ↦ f (A k) - f (A (k + 1))) atTop (nhds 0) := by
  have hLower : ∀ k : ℕ, f h.xStar ≤ f (A k) := by
    intro k
    -- Global domain suboptimality already puts `f h.xStar` below every realized objective value.
    exact sub_nonneg.mp <|
      restrictedBroyden_suboptimality_nonneg_onDomain f D h (A k) (A.iterates_mem k)
  have hObjAntitone :
      Antitone (fun k ↦ f (A k)) :=
    restrictedBroyden_objective_antitone_of_localWolfe_support f A hB0_posDef
  rcases tendsto_atTop_of_antitone hObjAntitone with hObjAtBot | ⟨l, hl⟩
  · exfalso
    have hEventuallyBelow : ∀ᶠ k in atTop, f (A k) < f h.xStar :=
      hObjAtBot.eventually (Iio_mem_atBot (f h.xStar))
    rcases Filter.eventually_atTop.1 hEventuallyBelow with ⟨N, hN⟩
    -- The global lower bound rules out the `-∞` branch for the antitone objective trace.
    exact (not_lt.mpr (hLower N) (hN N le_rfl)).elim
  · have hlShift : Tendsto (fun k ↦ f (A (k + 1))) atTop (nhds l) :=
      hl.comp (tendsto_add_atTop_nat 1)
    -- Subtract the shifted limit from the original limit to isolate the one-step drop.
    simpa using hl.sub hlShift

/-- Helper for Chapter05 Theorem 5.4.23: along any strict-mono restricted-Broyden subsequence
whose gradient norms and search-direction cosines stay uniformly away from `0`, the realized
steps tend to `0` because Armijo turns each step into a positive fraction of the vanishing
one-step objective drop. This theorem-local owner is the support-file version used by the
ambient-cluster contradiction route. -/
theorem restrictedBroyden_stepTendsto_zero_of_gradientCosLowerSubsequence_local
    (f : Point n → ℝ) (D : Set (Point n))
    (h : HasRestrictedBroydenLocalSuperlinearAssumptions D f)
    (A : RestrictedBroydenMethod D f)
    (hB0_posDef : A.B0.PosDef)
    {s : ℕ → ℕ}
    (hsMono : StrictMono s)
    {εg cCos : ℝ}
    (hεg : 0 < εg)
    (hcCos : 0 < cCos)
    (hsLarge : ∀ i : ℕ, εg ≤ ‖A.g (s i)‖)
    (hsCos :
      ∀ i : ℕ, cCos ≤ Real.cos (InnerProductGeometry.angle (A.d (s i)) (-A.g (s i)))) :
    Tendsto (fun i ↦ RestrictedBroydenMethod.step A (s i)) atTop (nhds 0) := by
  have hB_posDef : ∀ k : ℕ, (A.B k).PosDef :=
    A.matrices_posDef_of_initial_posDef hB0_posDef
  have hDropZeroSub :
      Tendsto (fun i ↦ f (A (s i)) - f (A (s i + 1))) atTop (nhds 0) := by
    -- Reindex the global local-Wolfe objective-drop decay to the contradiction subsequence.
    convert
      (restrictedBroyden_objectiveDrop_tendstoZero_of_localWolfe_support
        f D h A hB0_posDef).comp hsMono.tendsto_atTop using 1
    ext i
    rfl
  rcases wolfePowellParameters_iff.mp (inferInstance : WolfePowellParameters A.rho A.sigma) with
    ⟨hRhoPos, _, _⟩
  let C : ℝ := A.rho * εg * cCos
  have hC_pos : 0 < C := by
    -- The Armijo coefficient, gradient lower bound, and cosine lower bound are all positive.
    dsimp [C]
    positivity
  have hStepBound :
      ∀ i : ℕ,
        C * ‖RestrictedBroydenMethod.step A (s i)‖ ≤
          f (A (s i)) - f (A (s i + 1)) := by
    intro i
    rcases A.stepSpec (s i) with
      ⟨_, hα, hStep, _, _, _, _, hParams, hArmijo, _⟩
    have hDescent :
        inner ℝ (gradient f (A (s i))) (A.d (s i)) < 0 := by
      -- Positive definiteness keeps the realized restricted-Broyden direction strictly
      -- descending on the extracted stage.
      simpa [isDescentDirectionAt_iff, (A.hasGradientAt (s i)).gradient] using
        A.direction_isDescentDirectionAt (hB_posDef (s i))
    have hd_ne : A.d (s i) ≠ 0 := by
      intro hd_zero
      simpa [hd_zero] using hDescent
    have hd_norm_pos : 0 < ‖A.d (s i)‖ := norm_pos_iff.mpr hd_ne
    have hCosId :
        ‖A.g (s i)‖ * Real.cos (InnerProductGeometry.angle (A.d (s i)) (-A.g (s i))) =
          -(inner ℝ (A.g (s i)) (A.d (s i)) / ‖A.d (s i)‖) := by
      -- Rewrite the cosine observable through the normalized directional derivative.
      simpa [(A.hasGradientAt (s i)).gradient] using
        gradientNorm_mul_cos_angle_searchDirection_negGradient_eq_neg_gradientInner_div_norm
          f (A (s i)) (A.d (s i))
    have hDirLower :
        εg * cCos * ‖A.d (s i)‖ ≤ -(inner ℝ (A.g (s i)) (A.d (s i))) := by
      have hCosLower :
          εg * cCos ≤
            ‖A.g (s i)‖ * Real.cos (InnerProductGeometry.angle (A.d (s i)) (-A.g (s i))) := by
        calc
          εg * cCos ≤ ‖A.g (s i)‖ * cCos := by
            exact mul_le_mul_of_nonneg_right (hsLarge i) hcCos.le
          _ ≤ ‖A.g (s i)‖ *
                Real.cos (InnerProductGeometry.angle (A.d (s i)) (-A.g (s i))) := by
                exact mul_le_mul_of_nonneg_left (hsCos i) (norm_nonneg _)
      have hScaled :=
        mul_le_mul_of_nonneg_right
          (show
            εg * cCos ≤ -(inner ℝ (A.g (s i)) (A.d (s i)) / ‖A.d (s i)‖) by
              simpa [hCosId] using hCosLower)
          (norm_nonneg (A.d (s i)))
      have hDivCancel :
          (-(inner ℝ (A.g (s i)) (A.d (s i)) / ‖A.d (s i)‖)) * ‖A.d (s i)‖ =
            -(inner ℝ (A.g (s i)) (A.d (s i))) := by
        field_simp [hd_norm_pos.ne']
      simpa [mul_assoc, hDivCancel] using hScaled
    have hDropLower :
        C * ‖RestrictedBroydenMethod.step A (s i)‖ ≤
          f (A (s i)) - f (A (s i + 1)) := by
      have hArmijoRearranged :
          A.rho * A.α (s i) * (-(inner ℝ (A.g (s i)) (A.d (s i)))) ≤
            f (A (s i)) - f (A (s i + 1)) := by
        -- Rearrange the stored Armijo decrease to isolate the positive objective drop.
        have hArmijo' :
            -(A.rho * A.α (s i) * dotProduct (A.g (s i)) (A.d (s i))) ≤
              f (A (s i)) - f (A (s i + 1)) := by
          simpa [dotProduct_eq_inner_support, real_inner_comm, mul_comm] using hArmijo
        simpa [dotProduct_eq_inner_support, real_inner_comm, mul_comm, mul_left_comm, mul_assoc]
          using hArmijo'
      have hScaleNonneg : 0 ≤ A.rho * A.α (s i) := by
        have hRhoPos' : 0 < A.rho := (wolfePowellParameters_iff.mp hParams).1
        positivity
      have hStepNorm :
          ‖RestrictedBroydenMethod.step A (s i)‖ = A.α (s i) * ‖A.d (s i)‖ := by
        calc
          ‖RestrictedBroydenMethod.step A (s i)‖ = ‖A.α (s i) • A.d (s i)‖ := by
            rw [RestrictedBroydenMethod.step_eq_smul_direction]
          _ = A.α (s i) * ‖A.d (s i)‖ := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos hα]
      have hScaledLower :
          A.rho * A.α (s i) * (εg * cCos * ‖A.d (s i)‖) ≤
            A.rho * A.α (s i) * (-(inner ℝ (A.g (s i)) (A.d (s i)))) := by
        exact mul_le_mul_of_nonneg_left hDirLower hScaleNonneg
      calc
        C * ‖RestrictedBroydenMethod.step A (s i)‖
            = A.rho * A.α (s i) * (εg * cCos * ‖A.d (s i)‖) := by
                dsimp [C]
                rw [hStepNorm]
                ring
        _ ≤ A.rho * A.α (s i) * (-(inner ℝ (A.g (s i)) (A.d (s i)))) := hScaledLower
        _ ≤ f (A (s i)) - f (A (s i + 1)) := hArmijoRearranged
    exact hDropLower
  have hStepNormBound :
      ∀ᶠ i in atTop,
        ‖RestrictedBroydenMethod.step A (s i)‖ ≤
          (1 / C) * (f (A (s i)) - f (A (s i + 1))) := by
    filter_upwards [] with i
    have hStepBound' :
        ‖RestrictedBroydenMethod.step A (s i)‖ * C ≤
          f (A (s i)) - f (A (s i + 1)) := by
      calc
        ‖RestrictedBroydenMethod.step A (s i)‖ * C
            = C * ‖RestrictedBroydenMethod.step A (s i)‖ := by ring
        _ ≤ f (A (s i)) - f (A (s i + 1)) := hStepBound i
    have hDiv :
        ‖RestrictedBroydenMethod.step A (s i)‖ ≤
          (f (A (s i)) - f (A (s i + 1))) / C :=
      (le_div_iff₀ hC_pos).2 hStepBound'
    simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hDiv
  have hScaledDropZero :
      Tendsto (fun i ↦ (1 / C) * (f (A (s i)) - f (A (s i + 1)))) atTop (nhds 0) := by
    -- Fixed positive rescaling preserves the reindexed objective-drop limit.
    simpa [C, mul_comm] using
      ((tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ 1 / C) atTop (nhds (1 / C))).mul
        hDropZeroSub)
  have hStepNormZero :
      Tendsto (fun i ↦ ‖RestrictedBroydenMethod.step A (s i)‖) atTop (nhds 0) := by
    -- Squeeze the step norms below the rescaled vanishing objective drops.
    exact
      squeeze_zero'
        (Eventually.of_forall fun i ↦ norm_nonneg _)
        hStepNormBound
        hScaledDropZero
  -- Vanishing norms are exactly convergence of the step vectors to the zero vector.
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa using hStepNormZero

/-- Helper for Chapter05 Theorem 5.4.23: on the source ball, uniform positive lower bounds on
the current gradient norm and the search-direction cosine force a fixed positive lower bound on
every corresponding restricted-Broyden objective drop. -/
theorem restrictedBroyden_objectiveDropLowerBoundConstant_onBall_support
    (f : Point n → ℝ) (D : Set (Point n))
    (h : HasRestrictedBroydenLocalSuperlinearAssumptions D f)
    (A : RestrictedBroydenMethod D f)
    {εg cCos : ℝ}
    (hεg : 0 < εg)
    (hcCos : 0 < cCos) :
    ∃ C > 0,
      ∀ {k : ℕ},
        (A.B k).PosDef →
        A k ∈ Metric.ball h.xStar h.ε →
        A (k + 1) ∈ Metric.ball h.xStar h.ε →
        εg ≤ ‖A.g k‖ →
        cCos ≤ Real.cos (InnerProductGeometry.angle (A.d k) (-A.g k)) →
        C ≤ f (A k) - f (A (k + 1)) := by
  obtain ⟨L, hLip⟩ := restrictedBroyden_gradientLipschitzOnBall_local f D h
  let M : ℝ := max (L : ℝ) 1
  have hM_pos : 0 < M := by
    -- Enlarge the local Lipschitz constant by `1` so the denominator stays positive.
    exact lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) (by simpa [M] using le_max_right (L : ℝ) 1)
  have hParams : WolfePowellParameters A.rho A.sigma := inferInstance
  have hRhoPos : 0 < A.rho := (wolfePowellParameters_iff.mp hParams).1
  have hSigmaLtOne : A.sigma < 1 := (wolfePowellParameters_iff.mp hParams).2.2
  let C : ℝ := ((A.rho * (1 - A.sigma)) / M) * εg ^ (2 : ℕ) * cCos ^ (2 : ℕ)
  have hCoeff_nonneg : 0 ≤ (A.rho * (1 - A.sigma)) / M := by
    have hOneSigmaPos : 0 < 1 - A.sigma := by
      linarith
    positivity
  have hC_pos : 0 < C := by
    -- Every factor in the explicit drop constant is positive.
    dsimp [C]
    have hOneSigmaPos : 0 < 1 - A.sigma := by
      linarith
    positivity
  refine ⟨C, hC_pos, ?_⟩
  intro k hBk_pos hxk hxk1 hGrad hCos
  rcases A.stepSpec k with ⟨_, hα, hStep, _, _, _, _, hParamsStep, hArmijo, hCurv⟩
  have hHasGradient :
      ∀ y ∈ Metric.ball h.xStar h.ε, HasGradientAt f (gradient f y) y := by
    intro y hy
    have hC1 : ContDiffOn ℝ 1 f (Metric.ball h.xStar h.ε) :=
      (h.contDiffOn.mono h.ball_subset_domain).of_le (by norm_num)
    have hC1y : ContDiffAt ℝ 1 f y := hC1.contDiffAt (Metric.isOpen_ball.mem_nhds hy)
    -- The local `C²` package gives the genuine gradient witness on the whole source ball.
    exact hC1y.differentiableAt_one.hasGradientAt
  have hLipM :
      LipschitzOnWith ⟨M, hM_pos.le⟩ (gradient f) (Metric.ball h.xStar h.ε) := by
    rw [lipschitzOnWith_iff_norm_sub_le]
    intro x hx y hy
    have hxy : ‖gradient f x - gradient f y‖ ≤ (L : ℝ) * ‖x - y‖ := by
      simpa [dist_eq_norm] using hLip.dist_le_mul x hx y hy
    change ‖gradient f x - gradient f y‖ ≤ M * ‖x - y‖
    exact le_trans hxy <|
      mul_le_mul_of_nonneg_right
        (by simpa [M] using le_max_left (L : ℝ) 1)
        (norm_nonneg _)
  have hDescent : inner ℝ (gradient f (A k)) (A.d k) < 0 := by
    -- Positive definiteness makes the stored search direction a genuine descent direction.
    simpa [isDescentDirectionAt_iff, (A.hasGradientAt k).gradient] using
      A.direction_isDescentDirectionAt hBk_pos
  have hWolfe :
      WolfePowellCondition
        (LineSearch.profile f (A k) (A.d k))
        (fun α ↦ inner ℝ (gradient f (A k + α • A.d k)) (A.d k))
        A.rho A.sigma (A.α k) := by
    refine (wolfePowellCondition_iff).2 ?_
    refine ⟨hParamsStep, hα, ?_, ?_⟩
    · -- Rewrite the stored Armijo clause on the Chapter 2 line-search profile.
      simpa [LineSearch.profile_apply, LineSearch.profile_zero, zero_smul, hStep,
        dotProduct_eq_inner_support, real_inner_comm, (A.hasGradientAt k).gradient] using hArmijo
    · -- Rewrite the stored curvature clause at the accepted trial point `A (k + 1)`.
      have hGradStep :
          HasGradientAt f (A.g (k + 1)) (A.x k + A.α k • A.d k) := by
        simpa [hStep] using A.hasGradientAt (k + 1)
      have hGradStepEq :
          gradient f (A.x k + A.α k • A.d k) = A.g (k + 1) := by
        simpa using hGradStep.gradient
      calc
        A.sigma * inner ℝ (gradient f (A.x k + (0 : ℝ) • A.d k)) (A.d k)
            = A.sigma * inner ℝ (A.g k) (A.d k) := by
                simp [zero_smul, (A.hasGradientAt k).gradient]
        _ ≤ inner ℝ (A.g (k + 1)) (A.d k) := by
              simpa [dotProduct_eq_inner_support, real_inner_comm] using hCurv
        _ = inner ℝ (gradient f (A.x k + A.α k • A.d k)) (A.d k) := by
              rw [hGradStepEq]
  have hDropCore :
      ((A.rho * (1 - A.sigma)) / M) * ‖A.g k‖ ^ (2 : ℕ) *
          (Real.cos (InnerProductGeometry.angle (A.d k) (-A.g k))) ^ (2 : ℕ) ≤
        f (A k) - f (A (k + 1)) := by
    -- Specialize the Chapter 2 Wolfe decrease theorem with one fixed local Lipschitz constant.
    simpa [hStep, (A.hasGradientAt k).gradient] using
      wolfePowellDecrease_ge_gradientNormSq_mul_cosSq
        (Metric.ball h.xStar h.ε) f
        (A k) (A.d k) (A.α k) A.rho A.sigma M
        hxk
        (by simpa [A.update k] using hxk1)
        hM_pos
        hHasGradient
        hLipM
        hDescent
        hWolfe
  have hGradSq : εg ^ (2 : ℕ) ≤ ‖A.g k‖ ^ (2 : ℕ) := by
    -- The uniform gradient lower bound strengthens after squaring.
    nlinarith
  have hCosSq :
      cCos ^ (2 : ℕ) ≤
        (Real.cos (InnerProductGeometry.angle (A.d k) (-A.g k))) ^ (2 : ℕ) := by
    -- The positive cosine lower bound behaves the same way after squaring.
    nlinarith [hcCos, hCos]
  have hLowered :
      C ≤
        ((A.rho * (1 - A.sigma)) / M) * ‖A.g k‖ ^ (2 : ℕ) *
          (Real.cos (InnerProductGeometry.angle (A.d k) (-A.g k))) ^ (2 : ℕ) := by
    dsimp [C]
    have hGradScaled :
        ((A.rho * (1 - A.sigma)) / M) * εg ^ (2 : ℕ) ≤
          ((A.rho * (1 - A.sigma)) / M) * ‖A.g k‖ ^ (2 : ℕ) := by
      exact mul_le_mul_of_nonneg_left hGradSq hCoeff_nonneg
    have hGradCoeff_nonneg :
        0 ≤ ((A.rho * (1 - A.sigma)) / M) * ‖A.g k‖ ^ (2 : ℕ) := by
      positivity
    calc
      ((A.rho * (1 - A.sigma)) / M) * εg ^ (2 : ℕ) * cCos ^ (2 : ℕ)
          ≤ (((A.rho * (1 - A.sigma)) / M) * ‖A.g k‖ ^ (2 : ℕ)) * cCos ^ (2 : ℕ) := by
              exact mul_le_mul_of_nonneg_right hGradScaled (by positivity)
      _ ≤ (((A.rho * (1 - A.sigma)) / M) * ‖A.g k‖ ^ (2 : ℕ)) *
            (Real.cos (InnerProductGeometry.angle (A.d k) (-A.g k))) ^ (2 : ℕ) := by
              exact mul_le_mul_of_nonneg_left hCosSq hGradCoeff_nonneg
      _ = ((A.rho * (1 - A.sigma)) / M) * ‖A.g k‖ ^ (2 : ℕ) *
            (Real.cos (InnerProductGeometry.angle (A.d k) (-A.g k))) ^ (2 : ℕ) := by
              ring
  exact le_trans hLowered hDropCore

/-- Helper for Chapter05 Theorem 5.4.23: positive-definite restricted-Broyden stages make the
search direction form an acute angle with the negative recorded gradient. This is the support-file
version of the cosine-positivity bridge used to remove absolute values from extracted subsequences.
-/
theorem restrictedBroyden_directionCos_posLocal
    {D : Set (Point n)} {f : Point n → ℝ}
    (A : RestrictedBroydenMethod D f)
    (hB_posDef : ∀ k : ℕ, (A.B k).PosDef) :
    ∀ k : ℕ, 0 < Real.cos (InnerProductGeometry.angle (A.d k) (-A.g k)) := by
  intro k
  have hg_norm : 0 < ‖A.g k‖ := by
    exact norm_pos_iff.mpr (A.gradient_ne k)
  have hDescent :
      inner ℝ (gradient f (A k)) (A.d k) < 0 := by
    -- Positive definiteness of `B k` makes the realized Newton direction a descent direction.
    simpa [isDescentDirectionAt_iff, (A.hasGradientAt k).gradient] using
      A.direction_isDescentDirectionAt (hB_posDef k)
  have hd_ne : A.d k ≠ 0 := by
    intro hd
    simpa [hd] using hDescent
  have hd_norm : 0 < ‖A.d k‖ := norm_pos_iff.mpr hd_ne
  have hCosId :
      ‖A.g k‖ * Real.cos (InnerProductGeometry.angle (A.d k) (-A.g k)) =
        -(inner ℝ (A.g k) (A.d k) / ‖A.d k‖) := by
    -- Rewrite the source cosine factor through the normalized directional derivative.
    simpa [(A.hasGradientAt k).gradient] using
      gradientNorm_mul_cos_angle_searchDirection_negGradient_eq_neg_gradientInner_div_norm
        f (A k) (A.d k)
  have hRhsPos : 0 < -(inner ℝ (A.g k) (A.d k) / ‖A.d k‖) := by
    have hDivNeg : inner ℝ (A.g k) (A.d k) / ‖A.d k‖ < 0 := by
      simpa [(A.hasGradientAt k).gradient] using div_neg_of_neg_of_pos hDescent hd_norm
    linarith
  have hProdPos :
      0 < ‖A.g k‖ * Real.cos (InnerProductGeometry.angle (A.d k) (-A.g k)) := by
    rw [hCosId]
    exact hRhsPos
  -- The cosine factor is positive because the gradient norm is already positive.
  nlinarith

/-- Helper for Chapter05 Theorem 5.4.23: if the restricted-Broyden cosine factor does not tend
to `0`, a monotone subsequence stays uniformly away from `0`. This support-file version is kept
local so the remaining closing core can reuse it without depending on later aggregate owners. -/
theorem restrictedBroyden_directionCosLowerBoundSubsequenceLocal
    {D : Set (Point n)} {f : Point n → ℝ}
    (A : RestrictedBroydenMethod D f)
    (hB_posDef : ∀ k : ℕ, (A.B k).PosDef)
    (hNot :
      ¬ Tendsto
        (fun k ↦ Real.cos (InnerProductGeometry.angle (A.d k) (-A.g k)))
        atTop
        (nhds 0)) :
    ∃ cCos > 0, ∃ t : ℕ → ℕ, StrictMono t ∧
      ∀ i : ℕ, cCos ≤ Real.cos (InnerProductGeometry.angle (A.d (t i)) (-A.g (t i))) := by
  obtain ⟨cCos, hcCos, hFreq⟩ :=
    frequentlyNormGe_of_not_tendsto_zero
      (fun k ↦ Real.cos (InnerProductGeometry.angle (A.d k) (-A.g k)))
      hNot
  obtain ⟨t, htMono, htLarge⟩ := Filter.extraction_of_frequently_atTop hFreq
  refine ⟨cCos, hcCos, t, htMono, ?_⟩
  intro i
  have hAbs :
      cCos ≤ |Real.cos (InnerProductGeometry.angle (A.d (t i)) (-A.g (t i)))| := by
    simpa using htLarge i
  -- Positivity from the restricted-Broyden descent direction removes the absolute value.
  simpa [abs_of_pos (restrictedBroyden_directionCos_posLocal A hB_posDef (t i))] using hAbs

namespace RestrictedBroydenMethod

/-- Helper for Chapter05 Theorem 5.4.23: if the cosine observable along a large-gradient
subsequence does not tend to `0`, a strictly increasing subsubsequence stays uniformly away from
`0`. This theorem-local support version keeps the contradiction surface on the same extracted
indices used by the remaining local-Wolfe core. -/
theorem exists_directionCosLowerBoundSubseq_of_gradNormLowerBoundLocal
    {D : Set (Point n)} {f : Point n → ℝ}
    (A : RestrictedBroydenMethod D f)
    (hB_posDef : ∀ k : ℕ, (A.B k).PosDef)
    {εg : ℝ} (hεg : 0 < εg)
    {s : ℕ → ℕ}
    (hsLarge : ∀ i : ℕ, εg ≤ ‖A.g (s i)‖)
    (hNot :
      ¬ Tendsto
        (fun i ↦ Real.cos (InnerProductGeometry.angle (A.d (s i)) (-A.g (s i))))
        atTop
        (nhds 0)) :
    ∃ cCos > 0, ∃ t : ℕ → ℕ, StrictMono t ∧
      ∀ i : ℕ, cCos ≤ Real.cos (InnerProductGeometry.angle (A.d (s (t i))) (-A.g (s (t i)))) := by
  obtain ⟨cCos, hcCos, hFreq⟩ :=
    frequentlyNormGe_of_not_tendsto_zero
      (fun i ↦ Real.cos (InnerProductGeometry.angle (A.d (s i)) (-A.g (s i))))
      hNot
  obtain ⟨t, htMono, htLarge⟩ := Filter.extraction_of_frequently_atTop hFreq
  refine ⟨cCos, hcCos, t, htMono, ?_⟩
  intro i
  have hAbs :
      cCos ≤ |Real.cos (InnerProductGeometry.angle (A.d (s (t i))) (-A.g (s (t i))))| := by
    simpa using htLarge i
  have hPos :
      0 < Real.cos (InnerProductGeometry.angle (A.d (s (t i))) (-A.g (s (t i)))) := by
    exact restrictedBroyden_directionCos_posLocal A hB_posDef (s (t i))
  -- Positivity of the cosine along realized restricted-Broyden directions removes the absolute
  -- value on the extracted subsubsequence.
  simpa [abs_of_pos hPos] using hAbs

/-- Helper for Chapter05 Theorem 5.4.23: once a subsequence keeps the gradient norms uniformly
away from `0`, the source-ball objective-drop barrier forces the corresponding cosine observable
to tend to `0`. This support-level theorem closes the old “positive cosine on a large-gradient
tail” branch without depending on later aggregate-file declarations. -/
theorem directionCos_tendsto_zero_of_gradNormLowerSubseqLocal
    (f : Point n → ℝ) (D : Set (Point n))
    (h : HasRestrictedBroydenLocalSuperlinearAssumptions D f)
    (A : RestrictedBroydenMethod D f)
    (hB0_posDef : A.B0.PosDef)
    (hStartLevel_local : lowerLevelSetOn D f (A 0) ⊆ Metric.ball h.xStar h.ε)
    {s : ℕ → ℕ}
    (hsMono : StrictMono s)
    {εg : ℝ} (hεg : 0 < εg)
    (hsLarge : ∀ i : ℕ, εg ≤ ‖A.g (s i)‖) :
    Tendsto
      (fun i ↦ Real.cos (InnerProductGeometry.angle (A.d (s i)) (-A.g (s i))))
      atTop
      (nhds 0) := by
  have hB_posDef : ∀ k : ℕ, (A.B k).PosDef :=
    A.matrices_posDef_of_initial_posDef hB0_posDef
  have hBall : ∀ k : ℕ, A k ∈ Metric.ball h.xStar h.ε :=
    restrictedBroyden_iterates_mem_ball_of_localWolfe_support
      f D h A hB0_posDef hStartLevel_local
  have hDropZero :
      Tendsto (fun k ↦ f (A k) - f (A (k + 1))) atTop (nhds 0) :=
    restrictedBroyden_objectiveDrop_tendstoZero_of_localWolfe_support
      f D h A hB0_posDef
  by_contra hCosZero
  obtain ⟨cCos, hcCos, t, htMono, htCos⟩ :=
    exists_directionCosLowerBoundSubseq_of_gradNormLowerBoundLocal
      A hB_posDef hεg hsLarge hCosZero
  have hDropZeroSub :
      Tendsto (fun i ↦ f (A (s (t i))) - f (A (s (t i) + 1))) atTop (nhds 0) := by
    -- Reindex the vanishing one-step objective drop to the contradiction subsubsequence.
    convert hDropZero.comp (hsMono.comp htMono).tendsto_atTop using 1
    ext i
    rfl
  obtain ⟨C, hC_pos, hCbound⟩ :=
    restrictedBroyden_objectiveDropLowerBoundConstant_onBall_support
      f D h A hεg hcCos
  have hEventuallyGe :
      ∀ᶠ i in atTop, C ≤ f (A (s (t i))) - f (A (s (t i) + 1)) := by
    filter_upwards [] with i
    -- The full-run ball localization feeds the ball-local drop lower bound at each extracted
    -- contradiction index.
    exact
      hCbound
        (hB_posDef (s (t i)))
        (hBall (s (t i)))
        (hBall (s (t i) + 1))
        (hsLarge (t i))
        (htCos i)
  have hEventuallyLt :
      ∀ᶠ i in atTop, f (A (s (t i))) - f (A (s (t i) + 1)) < C :=
    hDropZeroSub.eventually (Iio_mem_nhds hC_pos)
  rcases Filter.eventually_atTop.1 hEventuallyGe with ⟨Nge, hNge⟩
  rcases Filter.eventually_atTop.1 hEventuallyLt with ⟨Nlt, hNlt⟩
  let N : ℕ := max Nge Nlt
  have hGe : C ≤ f (A (s (t N))) - f (A (s (t N) + 1)) :=
    hNge N (le_max_left _ _)
  have hLt : f (A (s (t N))) - f (A (s (t N) + 1)) < C :=
    hNlt N (le_max_right _ _)
  exact (not_lt_of_ge hGe) hLt

end RestrictedBroydenMethod

/-- Helper for Chapter05 Theorem 5.4.23: convergence of the restricted-Broyden iterates already
forces the recorded gradient vector sequence to converge to `0`. -/
theorem restrictedBroyden_gradient_tendsto_zero_of_tendsto_support
    (f : Point n → ℝ) (D : Set (Point n))
    (h : HasRestrictedBroydenLocalSuperlinearAssumptions D f)
    (A : RestrictedBroydenMethod D f)
    (hA : Tendsto A atTop (nhds h.xStar)) :
    Tendsto A.g atTop (nhds 0) := by
  have hGradAt : ContinuousAt (gradient f) h.xStar := by
    -- The packaged Hessian derivative makes `gradient f` continuous at the distinguished root.
    exact (h.hessian_hasFDerivAt h.xStar h.xStar_mem).continuousAt
  have hGradTendsto :
      Tendsto A.g atTop (nhds (gradient f h.xStar)) := by
    -- Rewrite the stored gradients through the ambient gradient field before composing limits.
    convert hGradAt.tendsto.comp hA using 1
    funext k
    simpa using (A.hasGradientAt k).gradient.symm
  have hGradStarZero : gradient f h.xStar = 0 := by
    -- The local minimizer `h.xStar` is stationary.
    rw [gradient, IsLocalMin.fderiv_eq_zero h.isLocalMin, map_zero]
  simpa [hGradStarZero] using hGradTendsto

/-- Helper for Chapter05 Theorem 5.4.23: convergence of the restricted-Broyden iterates forces
the recorded gradient norms to vanish. -/
theorem restrictedBroyden_gradientNorm_tendsto_zero_of_tendsto_support
    (f : Point n → ℝ) (D : Set (Point n))
    (h : HasRestrictedBroydenLocalSuperlinearAssumptions D f)
    (A : RestrictedBroydenMethod D f)
    (hA : Tendsto A atTop (nhds h.xStar)) :
    Tendsto (fun k ↦ ‖A.g k‖) atTop (nhds 0) := by
  -- Apply norm continuity to the vector convergence from the previous support-level owner.
  simpa using
    (restrictedBroyden_gradient_tendsto_zero_of_tendsto_support f D h A hA).norm

/-- Helper for Chapter05 Theorem 5.4.23: if the recorded gradient norms vanish along a
restricted-Broyden subsequence, then the subsequence already converges to `h.xStar` by the
domain-level distance estimate. -/
theorem restrictedBroyden_subsequence_tendstoXStar_of_gradientNorm_tendsto_zero_local
    (f : Point n → ℝ) (D : Set (Point n))
    (h : HasRestrictedBroydenLocalSuperlinearAssumptions D f)
    (A : RestrictedBroydenMethod D f)
    {s : ℕ → ℕ}
    (hGradZero : Tendsto (fun i ↦ ‖A.g (s i)‖) atTop (nhds 0)) :
    Tendsto (fun i ↦ A (s i)) atTop (nhds h.xStar) := by
  have hdistBound :
      ∀ᶠ i in atTop, ‖A (s i) - h.xStar‖ ≤ (1 / h.m) * ‖A.g (s i)‖ := by
    filter_upwards [] with i
    have hgsi : gradient f (A (s i)) = A.g (s i) := by
      simpa using (A.hasGradientAt (s i)).gradient
    -- Rewrite the domain-level distance estimate through the stored gradients on the
    -- subsequence.
    simpa [hgsi] using
      restrictedBroyden_distance_le_invMulGradientOnDomain
        f D h (A (s i)) (A.iterates_mem (s i))
  have hmajor :
      Tendsto (fun i ↦ (1 / h.m) * ‖A.g (s i)‖) atTop (nhds 0) := by
    -- Fixed scalar multiples preserve the subsequence gradient limit.
    simpa [mul_comm] using
      ((tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ 1 / h.m) atTop (nhds (1 / h.m))).mul
        hGradZero)
  have hdistZero :
      Tendsto (fun i ↦ ‖A (s i) - h.xStar‖) atTop (nhds 0) := by
    -- Squeeze the subsequence distances between `0` and the vanishing gradient majorant.
    exact squeeze_zero' (Eventually.of_forall fun i ↦ norm_nonneg _) hdistBound hmajor
  -- Vanishing distance to `h.xStar` is exactly convergence of the subsequence.
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa using hdistZero

/-- Helper for Chapter05 Theorem 5.4.23: once a strict-mono restricted-Broyden subsequence keeps
the source cosine observable uniformly away from `0`, the corresponding gradient norms must
vanish and the subsequence converges to `h.xStar`. This keeps the support file independent from
the later aggregate theorem of the same mathematical content. -/
theorem restrictedBroyden_tendstoXStar_of_directionCosLowerSubsequence_local
    (f : Point n → ℝ) (D : Set (Point n))
    (h : HasRestrictedBroydenLocalSuperlinearAssumptions D f)
    (A : RestrictedBroydenMethod D f)
    (hB0_posDef : A.B0.PosDef)
    (hStartLevel_local : lowerLevelSetOn D f (A 0) ⊆ Metric.ball h.xStar h.ε)
    {s : ℕ → ℕ}
    (hsMono : StrictMono s)
    {cCos : ℝ}
    (hcCos : 0 < cCos)
    (hsCos :
      ∀ i : ℕ, cCos ≤ Real.cos (InnerProductGeometry.angle (A.d (s i)) (-A.g (s i)))) :
    Tendsto (fun i ↦ A (s i)) atTop (nhds h.xStar) := by
  have hGradZero :
      Tendsto (fun i ↦ ‖A.g (s i)‖) atTop (nhds 0) := by
    by_contra hNotGradZero
    have hNotGradient :
        ¬ Tendsto (fun i ↦ A.g (s i)) atTop (nhds (0 : Point n)) := by
      intro hGradientZero
      exact hNotGradZero <| by simpa using hGradientZero.norm
    obtain ⟨εg, hεg, hFreq⟩ :=
      frequentlyNormGe_of_not_tendsto_zero (fun i ↦ A.g (s i)) hNotGradient
    obtain ⟨t, htMono, htLarge⟩ := Filter.extraction_of_frequently_atTop hFreq
    have hCosZero :
        Tendsto
          (fun i ↦ Real.cos (InnerProductGeometry.angle (A.d (s (t i))) (-A.g (s (t i)))))
          atTop
          (nhds 0) :=
      RestrictedBroydenMethod.directionCos_tendsto_zero_of_gradNormLowerSubseqLocal
        f D h A hB0_posDef hStartLevel_local (hsMono.comp htMono) hεg htLarge
    have hEventuallyLt :
        ∀ᶠ i in atTop,
          Real.cos (InnerProductGeometry.angle (A.d (s (t i))) (-A.g (s (t i)))) < cCos :=
      hCosZero.eventually (Iio_mem_nhds hcCos)
    rcases Filter.eventually_atTop.1 hEventuallyLt with ⟨N, hN⟩
    exact (not_lt_of_ge (hsCos (t N))) (hN N le_rfl)
  -- Once the subsequence gradient norms vanish, the domain-level distance estimate closes the
  -- localized convergence to `h.xStar`.
  exact
    restrictedBroyden_subsequence_tendstoXStar_of_gradientNorm_tendsto_zero_local
      f D h A hGradZero

/-- Helper for Chapter05 Theorem 5.4.23: once the whole restricted-Broyden run stays in the
source ball, the secant denominator is uniformly bounded below by strong monotonicity and the
secant ratio `‖yₖ‖² / ⟪sₖ, yₖ⟫` is uniformly bounded by the ball Lipschitz constant. -/
theorem restrictedBroyden_secantRatioBounds_onBall
    (f : Point n → ℝ) (D : Set (Point n))
    (h : HasRestrictedBroydenLocalSuperlinearAssumptions D f)
    (A : RestrictedBroydenMethod D f)
    (hB0_posDef : A.B0.PosDef)
    (hStartLevel_local :
      lowerLevelSetOn D f (A 0) ⊆ Metric.ball h.xStar h.ε) :
    ∃ Msec > 0, ∀ k : ℕ,
      h.m * ‖RestrictedBroydenMethod.step A k‖ ^ (2 : ℕ) ≤
          dotProduct (RestrictedBroydenMethod.step A k) (A.g (k + 1) - A.g k) ∧
        ‖A.g (k + 1) - A.g k‖ ^ (2 : ℕ) /
            dotProduct (RestrictedBroydenMethod.step A k) (A.g (k + 1) - A.g k) ≤
          Msec := by
  have hBall : ∀ k : ℕ, A k ∈ Metric.ball h.xStar h.ε :=
    restrictedBroyden_iterates_mem_ball_of_localWolfe_support
      f D h A hB0_posDef hStartLevel_local
  obtain ⟨L, hLip⟩ := restrictedBroyden_gradientLipschitzOnBall_local f D h
  let M : ℝ := max (L : ℝ) 1
  let Msec : ℝ := M ^ (2 : ℕ) / h.m
  have hM_pos : 0 < M := by
    -- Enlarge the local Lipschitz constant by `1` so the secant-ratio budget is strictly
    -- positive and easy to divide by.
    dsimp [M]
    exact lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) (by simp)
  have hMsec_pos : 0 < Msec := by
    -- The uniform secant-ratio budget is a positive square divided by `h.m > 0`.
    dsimp [Msec]
    exact div_pos (sq_pos_of_pos hM_pos) h.m_pos
  refine ⟨Msec, hMsec_pos, ?_⟩
  intro k
  let s : Point n := RestrictedBroydenMethod.step A k
  let y : Point n := A.g (k + 1) - A.g k
  have hLower :
      h.m * ‖s‖ ^ (2 : ℕ) ≤ dotProduct s y := by
    -- Apply strong monotonicity to the actual chord `A k → A (k + 1)` and rewrite the endpoint
    -- gradients through the stored `A.g`.
    simpa [s, y, RestrictedBroydenMethod.step, dotProduct_comm,
      (A.hasGradientAt k).gradient, (A.hasGradientAt (k + 1)).gradient] using
      restrictedBroyden_gradientStrongMonotoneAlongChordOnDomain
        (f := f) (D := D) h (A.iterates_mem k) (A.iterates_mem (k + 1))
  have hLipStep :
      ‖y‖ ≤ M * ‖s‖ := by
    have hLipCore :
        ‖gradient f (A (k + 1)) - gradient f (A k)‖ ≤
          (L : ℝ) * ‖A (k + 1) - A k‖ := by
      simpa [dist_eq_norm, sub_eq_add_neg, norm_sub_rev] using
        hLip.dist_le_mul (A (k + 1)) (hBall (k + 1)) (A k) (hBall k)
    -- Upgrade the source Lipschitz constant to the enlarged scalar `M`.
    calc
      ‖y‖ = ‖gradient f (A (k + 1)) - gradient f (A k)‖ := by
        simp [y, (A.hasGradientAt k).gradient, (A.hasGradientAt (k + 1)).gradient]
      _ ≤ (L : ℝ) * ‖A (k + 1) - A k‖ := hLipCore
      _ ≤ M * ‖A (k + 1) - A k‖ := by
        exact mul_le_mul_of_nonneg_right (by simpa [M] using le_max_left (L : ℝ) 1)
          (norm_nonneg _)
      _ = M * ‖s‖ := by simp [s, RestrictedBroydenMethod.step]
  have hs_ne : s ≠ 0 := by
    rcases A.stepSpec k with ⟨_, _, _, _, _, hquad, _, _, _, _⟩
    have hquadStep :
        0 < dotProduct (RestrictedBroydenMethod.step A k)
          (Matrix.toEuclideanLin (A.B k) (RestrictedBroydenMethod.step A k)) := by
      simpa [RestrictedBroydenMethod.step] using hquad
    intro hs_zero
    -- The recorded positive quadratic form on the realized step forbids a zero step.
    simpa [s, hs_zero] using hquadStep
  have hs_norm_pos : 0 < ‖s‖ := norm_pos_iff.mpr hs_ne
  have hRatioNumerator :
      ‖y‖ ^ (2 : ℕ) ≤ M ^ (2 : ℕ) * ‖s‖ ^ (2 : ℕ) := by
    -- Square the local Lipschitz control to move from the secant norm to the secant ratio.
    nlinarith [hLipStep, hM_pos.le, norm_nonneg y, norm_nonneg s]
  have hRatio :
      ‖y‖ ^ (2 : ℕ) / dotProduct s y ≤ Msec := by
    have hDenPos : 0 < dotProduct s y := by
      exact lt_of_lt_of_le (mul_pos h.m_pos (pow_pos hs_norm_pos 2)) hLower
    have hFirst :
        ‖y‖ ^ (2 : ℕ) / dotProduct s y ≤
          (M ^ (2 : ℕ) * ‖s‖ ^ (2 : ℕ)) / dotProduct s y := by
      exact div_le_div_of_nonneg_right hRatioNumerator hDenPos.le
    have hSecond :
        (M ^ (2 : ℕ) * ‖s‖ ^ (2 : ℕ)) / dotProduct s y ≤
          (M ^ (2 : ℕ) * ‖s‖ ^ (2 : ℕ)) / (h.m * ‖s‖ ^ (2 : ℕ)) := by
      exact div_le_div_of_nonneg_left (by positivity)
        (mul_pos h.m_pos (pow_pos hs_norm_pos 2))
        hLower
    have hCancel :
        (M ^ (2 : ℕ) * ‖s‖ ^ (2 : ℕ)) / (h.m * ‖s‖ ^ (2 : ℕ)) = Msec := by
      dsimp [Msec]
      field_simp [h.m_pos.ne', hs_norm_pos.ne']
    exact le_trans hFirst (hCancel ▸ hSecond)
  exact ⟨hLower, hRatio⟩

/-- Helper for Chapter05 Theorem 5.4.23: a convergent same-index subsequence and its convergent
one-step shift are eventually simultaneously inside the local source ball. -/
theorem restrictedBroyden_eventually_mem_ball_pair_of_subseq_tendsto_local
    (f : Point n → ℝ) (D : Set (Point n))
    (h : HasRestrictedBroydenLocalSuperlinearAssumptions D f)
    (A : RestrictedBroydenMethod D f)
    {s : ℕ → ℕ}
    (hsTendsto : Tendsto (fun i ↦ A (s i)) atTop (nhds h.xStar))
    (hShiftTendsto : Tendsto (fun i ↦ A (s i + 1)) atTop (nhds h.xStar)) :
    ∀ᶠ i in atTop,
      A (s i) ∈ Metric.ball h.xStar h.ε ∧
        A (s i + 1) ∈ Metric.ball h.xStar h.ε := by
  have hBallSub :
      ∀ᶠ i in atTop, A (s i) ∈ Metric.ball h.xStar h.ε := by
    -- Convergence of the subsequence puts the current stage inside the local source ball
    -- eventually.
    exact hsTendsto.eventually (Metric.ball_mem_nhds h.xStar h.ε_pos)
  have hBallShift :
      ∀ᶠ i in atTop, A (s i + 1) ∈ Metric.ball h.xStar h.ε := by
    -- The same neighborhood argument applies to the one-step shifted subsequence.
    exact hShiftTendsto.eventually (Metric.ball_mem_nhds h.xStar h.ε_pos)
  filter_upwards [hBallSub, hBallShift] with i hiCur hiNext
  exact ⟨hiCur, hiNext⟩

/-- Helper for Chapter05 Theorem 5.4.23: once the one-step shifted subsequence converges to
`h.xStar`, the corresponding shifted recorded gradient norms vanish. -/
theorem restrictedBroyden_shiftedGradientNorm_tendsto_zero_of_tendsto_local
    (f : Point n → ℝ) (D : Set (Point n))
    (h : HasRestrictedBroydenLocalSuperlinearAssumptions D f)
    (A : RestrictedBroydenMethod D f)
    {s : ℕ → ℕ}
    (hShiftTendsto : Tendsto (fun i ↦ A (s i + 1)) atTop (nhds h.xStar)) :
    Tendsto (fun i ↦ ‖A.g (s i + 1)‖) atTop (nhds 0) := by
  have hGradAt : ContinuousAt (gradient f) h.xStar := by
    -- The source Hessian package again supplies continuity of `gradient f` at the distinguished
    -- limit.
    exact (h.hessian_hasFDerivAt h.xStar h.xStar_mem).continuousAt
  have hShiftGradTendsto :
      Tendsto (fun i ↦ A.g (s i + 1)) atTop (nhds (gradient f h.xStar)) := by
    have hAmbient :
        Tendsto (fun i ↦ gradient f (A (s i + 1))) atTop (nhds (gradient f h.xStar)) :=
      hGradAt.tendsto.comp hShiftTendsto
    have hEq :
        ∀ᶠ i in atTop, gradient f (A (s i + 1)) = A.g (s i + 1) := by
      filter_upwards [] with i
      simpa using (A.hasGradientAt (s i + 1)).gradient
    -- Rewrite the ambient shifted gradient back to the stored restricted-Broyden gradient.
    exact hAmbient.congr' hEq
  have hGradStarZero : gradient f h.xStar = 0 := by
    -- The local minimizer `h.xStar` is stationary.
    rw [gradient, IsLocalMin.fderiv_eq_zero h.isLocalMin, map_zero]
  -- Apply norm continuity at the stationary gradient value on the shifted subsequence.
  simpa [hGradStarZero] using hShiftGradTendsto.norm

/-- Helper for Chapter05 Theorem 5.4.23: every realized restricted-Broyden step is controlled by
the sum of the current and next gradient norms through the domain-level distance estimate to the
local minimizer. This packages the exact step-vs-gradient transport still needed in the bad-tail
quotient branch. -/
lemma restrictedBroyden_stepNorm_le_invMul_nextGradient_add_currentGradientLocal
    (f : Point n → ℝ) (D : Set (Point n))
    (h : HasRestrictedBroydenLocalSuperlinearAssumptions D f)
    (A : RestrictedBroydenMethod D f) (k : ℕ) :
    ‖RestrictedBroydenMethod.step A k‖ ≤
      (1 / h.m) * (‖A.g (k + 1)‖ + ‖A.g k‖) := by
  have hdistk :
      ‖A k - h.xStar‖ ≤ (1 / h.m) * ‖A.g k‖ := by
    have hgk : gradient f (A k) = A.g k := by
      simpa using (A.hasGradientAt k).gradient
    -- Rewrite the domain distance estimate through the stored current gradient.
    simpa [hgk] using
      restrictedBroyden_distance_le_invMulGradientOnDomain
        f D h (A k) (A.iterates_mem k)
  have hdistk1 :
      ‖A (k + 1) - h.xStar‖ ≤ (1 / h.m) * ‖A.g (k + 1)‖ := by
    have hgk1 : gradient f (A (k + 1)) = A.g (k + 1) := by
      simpa using (A.hasGradientAt (k + 1)).gradient
    -- Apply the same domain distance estimate at the next realized stage.
    simpa [hgk1] using
      restrictedBroyden_distance_le_invMulGradientOnDomain
        f D h (A (k + 1)) (A.iterates_mem (k + 1))
  have hstep_le_error :
      ‖RestrictedBroydenMethod.step A k‖ ≤
        ‖A (k + 1) - h.xStar‖ + ‖A k - h.xStar‖ := by
    -- Split the realized step as the difference of two consecutive errors to `h.xStar`.
    calc
      ‖RestrictedBroydenMethod.step A k‖
          = ‖(A (k + 1) - h.xStar) - (A k - h.xStar)‖ := by
              simp [RestrictedBroydenMethod.step, sub_eq_add_neg]
      _ ≤ ‖A (k + 1) - h.xStar‖ + ‖A k - h.xStar‖ := by
            exact norm_sub_le _ _
  -- Push the consecutive error bound through the two domain-level gradient controls.
  calc
    ‖RestrictedBroydenMethod.step A k‖
        ≤ ‖A (k + 1) - h.xStar‖ + ‖A k - h.xStar‖ := hstep_le_error
    _ ≤ (1 / h.m) * ‖A.g (k + 1)‖ + (1 / h.m) * ‖A.g k‖ := by
          gcongr
    _ = (1 / h.m) * (‖A.g (k + 1)‖ + ‖A.g k‖) := by
          ring

/-- Helper for Chapter05 Theorem 5.4.23: the domain-level strong monotonicity bound and Cauchy
already control each realized step norm by the current gradient-difference norm. This isolates a
numerator-only estimate that is useful before any later quotient normalization by `‖A.g k‖`. -/
lemma restrictedBroyden_stepNorm_le_invMul_gradientDiffLocal
    (f : Point n → ℝ) (D : Set (Point n))
    (h : HasRestrictedBroydenLocalSuperlinearAssumptions D f)
    (A : RestrictedBroydenMethod D f) (k : ℕ) :
    ‖RestrictedBroydenMethod.step A k‖ ≤
      (1 / h.m) * ‖A.g (k + 1) - A.g k‖ := by
  let s : Point n := RestrictedBroydenMethod.step A k
  let y : Point n := A.g (k + 1) - A.g k
  have hLower :
      h.m * ‖s‖ ^ (2 : ℕ) ≤ dotProduct s y := by
    -- Apply strong monotonicity directly on the realized chord and keep the exact `step/diff`
    -- spelling for later bad-tail uses.
    simpa [s, y, RestrictedBroydenMethod.step, dotProduct_comm,
      (A.hasGradientAt k).gradient, (A.hasGradientAt (k + 1)).gradient] using
      restrictedBroyden_gradientStrongMonotoneAlongChordOnDomain
        (f := f) (D := D) h (A.iterates_mem k) (A.iterates_mem (k + 1))
  have hUpper :
      dotProduct s y ≤ ‖s‖ * ‖y‖ := by
    -- Cauchy bounds the same secant pairing from above by the product of the two norms.
    simpa [dotProduct_eq_inner_support, mul_comm] using real_inner_le_norm y s
  have hCombined :
      h.m * ‖s‖ ^ (2 : ℕ) ≤ ‖s‖ * ‖y‖ :=
    le_trans hLower hUpper
  by_cases hs_zero : ‖s‖ = 0
  · -- A zero step already satisfies the claimed estimate.
    have hNonneg : 0 ≤ (1 / h.m) * ‖A.g (k + 1) - A.g k‖ := by
      exact mul_nonneg (one_div_nonneg.mpr h.m_pos.le) (norm_nonneg _)
    simpa [s, hs_zero] using hNonneg
  · have hs_pos : 0 < ‖s‖ := by
      have hs_ne : 0 ≠ ‖s‖ := by
        simpa [eq_comm] using hs_zero
      exact lt_of_le_of_ne (norm_nonneg s) hs_ne
    have hLinear : h.m * ‖s‖ ≤ ‖y‖ := by
      nlinarith [hCombined, h.m_pos, hs_pos, norm_nonneg y]
    have hScaled : ‖s‖ ≤ ‖y‖ / h.m := by
      exact (le_div_iff₀ h.m_pos).2 <| by
        simpa [mul_comm] using hLinear
    simpa [s, y, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hScaled

/-- Helper for Chapter05 Theorem 5.4.23: a bounded large-gradient subsequence of a
restricted-Broyden run admits a further iterate cluster together with convergent normalized
search-direction and normalized-gradient traces. -/
theorem restrictedBroyden_largeGradientSubsequence_hasAmbientClusterLimitsLocal
    {D : Set (Point n)} {f : Point n → ℝ}
    (A : RestrictedBroydenMethod D f)
    {xStar : Point n}
    (hBounded : ∃ R > 0, ∀ k : ℕ, A k ∈ Metric.closedBall xStar R)
    (hB_posDef : ∀ k : ℕ, (A.B k).PosDef)
    {εg : ℝ} (hεg : 0 < εg)
    {t : ℕ → ℕ} (htMono : StrictMono t)
    (htLarge : ∀ i : ℕ, εg ≤ ‖A.g (t i)‖) :
    ∃ xBar uBar vBar : Point n, ∃ s : ℕ → ℕ,
      StrictMono s ∧
      Tendsto (fun i ↦ A (s i)) atTop (nhds xBar) ∧
      Tendsto (fun i ↦ (‖A.d (s i)‖)⁻¹ • A.d (s i)) atTop (nhds uBar) ∧
      Tendsto (fun i ↦ (‖A.g (s i)‖)⁻¹ • A.g (s i)) atTop (nhds vBar) ∧
      ∀ i : ℕ, εg ≤ ‖A.g (s i)‖ := by
  rcases hBounded with ⟨R, hR_pos, hRangeBall⟩
  obtain ⟨xBar, _hxBar, φ, hφMono, hφTendsto⟩ :
      ∃ xBar ∈ Metric.closedBall xStar R, ∃ φ : ℕ → ℕ, StrictMono φ ∧
        Tendsto (fun i ↦ A (t (φ i))) atTop (nhds xBar) := by
    have hMem : ∀ i : ℕ, A (t i) ∈ Metric.closedBall xStar R := by
      intro i
      exact hRangeBall (t i)
    -- Extract a convergent iterate subsubsequence inside the compact enclosing closed ball.
    exact IsCompact.tendsto_subseq (isCompact_closedBall _ _) hMem
  have hd_ne : ∀ i : ℕ, A.d (t (φ i)) ≠ 0 := by
    intro i hd_zero
    have hDescent :
        inner ℝ (gradient f (A (t (φ i)))) (A.d (t (φ i))) < 0 := by
      -- Positive definiteness makes each realized search direction a strict descent direction.
      simpa [isDescentDirectionAt_iff, (A.hasGradientAt (t (φ i))).gradient] using
        A.direction_isDescentDirectionAt (hB_posDef (t (φ i)))
    exact (lt_irrefl (0 : ℝ)) <| by simpa [hd_zero] using hDescent
  obtain ⟨uBar, _huBar, ψ, hψMono, hψTendsto⟩ :
      ∃ uBar ∈ Metric.closedBall (0 : Point n) 1, ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
        Tendsto
          (fun i ↦ (‖A.d (t (φ (ψ i)))‖)⁻¹ • A.d (t (φ (ψ i))))
          atTop
          (nhds uBar) := by
    have hUnitBall :
        ∀ i : ℕ,
          (‖A.d (t (φ i))‖)⁻¹ • A.d (t (φ i)) ∈ Metric.closedBall (0 : Point n) 1 := by
      intro i
      rw [Metric.mem_closedBall, dist_zero_right]
      have hd_norm_pos : 0 < ‖A.d (t (φ i))‖ := norm_pos_iff.mpr (hd_ne i)
      have hnorm :
          ‖(‖A.d (t (φ i))‖)⁻¹ • A.d (t (φ i))‖ = 1 := by
        calc
          ‖(‖A.d (t (φ i))‖)⁻¹ • A.d (t (φ i))‖
              = ‖(‖A.d (t (φ i))‖)⁻¹‖ * ‖A.d (t (φ i))‖ := norm_smul _ _
          _ = 1 := by
                rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hd_norm_pos)]
                rw [inv_mul_cancel₀ hd_norm_pos.ne']
      simpa [hnorm]
    -- Normalize the search directions onto the compact unit closed ball.
    exact IsCompact.tendsto_subseq (isCompact_closedBall (0 : Point n) 1) hUnitBall
  have hg_ne : ∀ i : ℕ, A.g (t (φ (ψ i))) ≠ 0 := by
    intro i
    exact norm_pos_iff.mp (lt_of_lt_of_le hεg (htLarge (φ (ψ i))))
  obtain ⟨vBar, _hvBar, χ, hχMono, hχTendsto⟩ :
      ∃ vBar ∈ Metric.closedBall (0 : Point n) 1, ∃ χ : ℕ → ℕ, StrictMono χ ∧
        Tendsto
          (fun i ↦ (‖A.g (t (φ (ψ (χ i))))‖)⁻¹ • A.g (t (φ (ψ (χ i)))))
          atTop
          (nhds vBar) := by
    have hUnitBall :
        ∀ i : ℕ,
          (‖A.g (t (φ (ψ i)))‖)⁻¹ • A.g (t (φ (ψ i))) ∈ Metric.closedBall (0 : Point n) 1 := by
      intro i
      rw [Metric.mem_closedBall, dist_zero_right]
      have hg_norm_pos : 0 < ‖A.g (t (φ (ψ i)))‖ := norm_pos_iff.mpr (hg_ne i)
      have hnorm :
          ‖(‖A.g (t (φ (ψ i)))‖)⁻¹ • A.g (t (φ (ψ i)))‖ = 1 := by
        calc
          ‖(‖A.g (t (φ (ψ i)))‖)⁻¹ • A.g (t (φ (ψ i)))‖
              = ‖(‖A.g (t (φ (ψ i)))‖)⁻¹‖ * ‖A.g (t (φ (ψ i)))‖ := norm_smul _ _
          _ = 1 := by
                rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hg_norm_pos)]
                rw [inv_mul_cancel₀ hg_norm_pos.ne']
      simpa [hnorm]
    -- Normalize the gradient subsequence onto the same compact unit closed ball.
    exact IsCompact.tendsto_subseq (isCompact_closedBall (0 : Point n) 1) hUnitBall
  refine ⟨xBar, uBar, vBar, fun i ↦ t (φ (ψ (χ i))), htMono.comp (hφMono.comp (hψMono.comp hχMono)),
    ?_, ?_, ?_, ?_⟩
  · -- Reindex the iterate cluster along the final monotone extraction.
    exact hφTendsto.comp (hψMono.comp hχMono).tendsto_atTop
  · -- The normalized-direction limit survives the last extraction unchanged.
    exact hψTendsto.comp hχMono.tendsto_atTop
  · -- The normalized-gradient limit is exactly the final compactness extraction.
    simpa using hχTendsto
  · intro i
    -- Every final index still inherits the original uniform gradient lower bound.
    exact htLarge (φ (ψ (χ i)))

/-- Helper for Chapter05 Theorem 5.4.23: once a restricted-Broyden iterate subsequence converges
to a domain-valued cluster point, the recorded gradients converge to the ambient gradient at that
cluster point. -/
theorem restrictedBroyden_gradientSubsequence_tendsto_gradientAtClusterLocal
    (f : Point n → ℝ) (D : Set (Point n))
    (h : HasRestrictedBroydenLocalSuperlinearAssumptions D f)
    (A : RestrictedBroydenMethod D f)
    {xBar : D} {s : ℕ → ℕ}
    (hsTendsto : Tendsto (fun i ↦ A (s i)) atTop (nhds (xBar : Point n))) :
    Tendsto (fun i ↦ A.g (s i)) atTop (nhds (gradient f xBar)) := by
  have hGradTendsto :
      Tendsto (fun i ↦ gradient f (A (s i))) atTop (nhds (gradient f xBar)) := by
    -- Continuity of `gradient f` at the domain-owned cluster transports the iterate limit.
    exact (h.hessian_hasFDerivAt xBar xBar.property).continuousAt.tendsto.comp hsTendsto
  have hGradEq :
      (fun i ↦ A.g (s i)) = fun i ↦ gradient f (A (s i)) := by
    funext i
    -- Rewrite each stored gradient through the ambient `HasGradientAt` witness.
    symm
    simpa using (A.hasGradientAt (s i)).gradient
  rw [hGradEq]
  exact hGradTendsto

/-- Helper for Chapter05 Theorem 5.4.23: if both the current and one-step-shifted subsequences
converge to the same domain point, then the corresponding same-index gradient differences
converge to `0`. This support-local owner keeps the ambient-cluster gradient-difference transport
available without depending on the later aggregate file. -/
theorem RestrictedBroydenMethod.ambientGradientDiff_tendsto_zero_atClusterLocal
    (f : Point n → ℝ) (D : Set (Point n))
    (h : HasRestrictedBroydenLocalSuperlinearAssumptions D f)
    (A : RestrictedBroydenMethod D f)
    {xBar : D} {s : ℕ → ℕ}
    (hsTendsto : Tendsto (fun i ↦ A (s i)) atTop (nhds (xBar : Point n)))
    (hsShiftTendsto : Tendsto (fun i ↦ A (s i + 1)) atTop (nhds (xBar : Point n))) :
    Tendsto (fun i ↦ A.g (s i + 1) - A.g (s i)) atTop (nhds 0) := by
  have hGradTendsto :
      Tendsto (fun i ↦ A.g (s i)) atTop (nhds (gradient f xBar)) :=
    restrictedBroyden_gradientSubsequence_tendsto_gradientAtClusterLocal
      f D h A hsTendsto
  have hShiftGradTendsto :
      Tendsto (fun i ↦ A.g (s i + 1)) atTop (nhds (gradient f xBar)) :=
    restrictedBroyden_gradientSubsequence_tendsto_gradientAtClusterLocal
      f D h A hsShiftTendsto
  -- Equal current and shifted gradient limits force the same-index difference to vanish.
  simpa using hShiftGradTendsto.sub hGradTendsto

/-- Helper for Chapter05 Theorem 5.4.23: a domain-valued cluster carrying a uniform positive
lower bound on the recorded gradient norms cannot be stationary. -/
theorem restrictedBroyden_clusterGradient_ne_zero_of_gradNormLowerBoundLocal
    (f : Point n → ℝ) (D : Set (Point n))
    (h : HasRestrictedBroydenLocalSuperlinearAssumptions D f)
    (A : RestrictedBroydenMethod D f)
    {xBar : D} {s : ℕ → ℕ} {εg : ℝ}
    (hεg : 0 < εg)
    (hsTendsto : Tendsto (fun i ↦ A (s i)) atTop (nhds (xBar : Point n)))
    (hsLarge : ∀ i : ℕ, εg ≤ ‖A.g (s i)‖) :
    gradient f (xBar : Point n) ≠ 0 := by
  intro hGradZero
  have hGradTendsto :
      Tendsto (fun i ↦ A.g (s i)) atTop (nhds (gradient f (xBar : Point n))) :=
    restrictedBroyden_gradientSubsequence_tendsto_gradientAtClusterLocal f D h A hsTendsto
  have hNormZero :
      Tendsto (fun i ↦ ‖A.g (s i)‖) atTop (nhds 0) := by
    -- A stationary cluster would force the same subsequence of recorded gradient norms to vanish.
    simpa [hGradZero] using hGradTendsto.norm
  have hEventuallySmall :
      ∀ᶠ i in atTop, ‖A.g (s i)‖ < εg :=
    hNormZero.eventually (Iio_mem_nhds hεg)
  rcases Filter.eventually_atTop.1 hEventuallySmall with ⟨N, hN⟩
  exact (not_lt_of_ge (hsLarge N)) (hN N le_rfl)

/-- Helper for Chapter05 Theorem 5.4.23: once an ambient cluster point is already known to lie in
the open source ball, the domain-valued nonstationarity lemma applies without changing the
cluster or the gradient lower-bound data. -/
theorem restrictedBroyden_clusterGradient_ne_zero_of_gradNormLowerBound_atAmbientBallClusterLocal
    (f : Point n → ℝ) (D : Set (Point n))
    (h : HasRestrictedBroydenLocalSuperlinearAssumptions D f)
    (A : RestrictedBroydenMethod D f)
    {xBar : Point n} {s : ℕ → ℕ} {εg : ℝ}
    (hxBarBall : xBar ∈ Metric.ball h.xStar h.ε)
    (hεg : 0 < εg)
    (hsTendsto : Tendsto (fun i ↦ A (s i)) atTop (nhds xBar))
    (hsLarge : ∀ i : ℕ, εg ≤ ‖A.g (s i)‖) :
    gradient f xBar ≠ 0 := by
  let xBarD : D := ⟨xBar, h.ball_subset_domain hxBarBall⟩
  -- Repackage the ambient ball cluster as a domain-owned cluster and reuse the canonical
  -- nonstationarity lemma.
  simpa [xBarD] using
    restrictedBroyden_clusterGradient_ne_zero_of_gradNormLowerBoundLocal
      f D h A hεg (xBar := xBarD) hsTendsto hsLarge

/-- Helper for Chapter05 Theorem 5.4.23: under the localized Wolfe-Powell start condition, every
large-gradient subsequence has a further cluster subsequence whose iterate limit lies in the
closed source ball and whose normalized direction and gradient traces still converge. -/
theorem restrictedBroyden_largeGradientSubsequence_hasClosedBallClusterDataLocal
    (f : Point n → ℝ) (D : Set (Point n))
    (h : HasRestrictedBroydenLocalSuperlinearAssumptions D f)
    (A : RestrictedBroydenMethod D f)
    (hB0_posDef : A.B0.PosDef)
    (hStartLevel_local :
      lowerLevelSetOn D f (A 0) ⊆ Metric.ball h.xStar h.ε)
    {εg : ℝ} (hεg : 0 < εg)
    {s : ℕ → ℕ} (hsMono : StrictMono s)
    (hsLarge : ∀ i : ℕ, εg ≤ ‖A.g (s i)‖) :
    ∃ xBar uBar vBar : Point n, ∃ t : ℕ → ℕ,
      StrictMono t ∧
      xBar ∈ Metric.closedBall h.xStar h.ε ∧
      Tendsto (fun i ↦ A (t i)) atTop (nhds xBar) ∧
      Tendsto (fun i ↦ (‖A.d (t i)‖)⁻¹ • A.d (t i)) atTop (nhds uBar) ∧
      Tendsto (fun i ↦ (‖A.g (t i)‖)⁻¹ • A.g (t i)) atTop (nhds vBar) ∧
      ∀ i : ℕ, εg ≤ ‖A.g (t i)‖ := by
  have hB_posDef : ∀ k : ℕ, (A.B k).PosDef :=
    A.matrices_posDef_of_initial_posDef hB0_posDef
  have hBall : ∀ k : ℕ, A k ∈ Metric.ball h.xStar h.ε :=
    restrictedBroyden_iterates_mem_ball_of_localWolfe_support
      f D h A hB0_posDef hStartLevel_local
  have hBounded : ∃ R > 0, ∀ k : ℕ, A k ∈ Metric.closedBall h.xStar R := by
    refine ⟨h.ε, h.ε_pos, ?_⟩
    intro k
    -- The global ball localization supplies the compact closed-ball witness demanded by the
    -- ambient extractor.
    exact Metric.mem_closedBall.mpr <| le_of_lt <| by
      simpa [Metric.mem_ball] using hBall k
  obtain ⟨xBar, uBar, vBar, t, htMono, htTendsto, huTendsto, hvTendsto, htLarge⟩ :=
    restrictedBroyden_largeGradientSubsequence_hasAmbientClusterLimitsLocal
      A hBounded hB_posDef hεg hsMono hsLarge
  have hClosed : IsClosed (Metric.closedBall h.xStar h.ε) :=
    Metric.isClosed_closedBall
  have hEventuallyClosed :
      ∀ᶠ i in atTop, A (t i) ∈ Metric.closedBall h.xStar h.ε := by
    filter_upwards [] with i
    -- Every term of the extracted subsequence still lies in the original open source ball.
    exact Metric.mem_closedBall.mpr <| le_of_lt <| by
      simpa [Metric.mem_ball] using hBall (t i)
  have hxBarClosed : xBar ∈ Metric.closedBall h.xStar h.ε :=
    hClosed.mem_of_tendsto htTendsto hEventuallyClosed
  exact ⟨xBar, uBar, vBar, t, htMono, hxBarClosed, htTendsto, huTendsto, hvTendsto, htLarge⟩

/-- Helper for Chapter05 Theorem 5.4.23: the closed-ball compactness package can be strengthened
with an actual gradient limit on the extracted actual indices, and the uniform gradient lower
bound keeps that limit nonzero. -/
theorem restrictedBroyden_largeGradientSubsequence_hasClosedBallClusterWithGradientLimitLocal
    (f : Point n → ℝ) (D : Set (Point n))
    (h : HasRestrictedBroydenLocalSuperlinearAssumptions D f)
    (A : RestrictedBroydenMethod D f)
    (hB0_posDef : A.B0.PosDef)
    (hStartLevel_local :
      lowerLevelSetOn D f (A 0) ⊆ Metric.ball h.xStar h.ε)
    {εg : ℝ} (hεg : 0 < εg)
    {s : ℕ → ℕ} (hsMono : StrictMono s)
    (hsLarge : ∀ i : ℕ, εg ≤ ‖A.g (s i)‖) :
    ∃ xBar uBar vBar gBar : Point n, ∃ t : ℕ → ℕ,
      StrictMono t ∧
      xBar ∈ Metric.closedBall h.xStar h.ε ∧
      Tendsto (fun i ↦ A (t i)) atTop (nhds xBar) ∧
      Tendsto (fun i ↦ (‖A.d (t i)‖)⁻¹ • A.d (t i)) atTop (nhds uBar) ∧
      Tendsto (fun i ↦ (‖A.g (t i)‖)⁻¹ • A.g (t i)) atTop (nhds vBar) ∧
      Tendsto (fun i ↦ A.g (t i)) atTop (nhds gBar) ∧
      gBar ≠ 0 ∧
      ∀ i : ℕ, εg ≤ ‖A.g (t i)‖ := by
  obtain ⟨xBar, uBar, vBar, t, htMono, hxBarClosed, htTendsto, huTendsto, hvTendsto, htLarge⟩ :=
    restrictedBroyden_largeGradientSubsequence_hasClosedBallClusterDataLocal
      f D h A hB0_posDef hStartLevel_local hεg hsMono hsLarge
  have hBall : ∀ k : ℕ, A k ∈ Metric.ball h.xStar h.ε :=
    restrictedBroyden_iterates_mem_ball_of_localWolfe_support
      f D h A hB0_posDef hStartLevel_local
  obtain ⟨L, hLip⟩ := restrictedBroyden_gradientLipschitzOnBall_local f D h
  have hGradCauchy : CauchySeq (fun i ↦ A.g (t i)) := by
    have hIterateCauchy : CauchySeq (fun i ↦ A (t i)) :=
      htTendsto.cauchySeq
    have hGradEq :
        (fun i ↦ A.g (t i)) = fun i ↦ gradient f (A (t i)) := by
      funext i
      simpa using (A.hasGradientAt (t i)).gradient.symm
    -- The source-ball Lipschitz bound transports the iterate Cauchy sequence to the gradient
    -- sequence because every extracted iterate still lies in the same ball.
    rw [hGradEq]
    exact hLip.cauchySeq_comp hIterateCauchy <| by
      intro y hy
      rcases hy with ⟨i, rfl⟩
      exact hBall (t i)
  obtain ⟨gBar, hgBarTendsto⟩ := cauchySeq_tendsto_of_complete hGradCauchy
  have hgBar_ne : gBar ≠ 0 := by
    intro hgBar
    have hEventuallySmall :
        ∀ᶠ i in atTop, ‖A.g (t i)‖ < εg := by
      have hNormZero :
          Tendsto (fun i ↦ ‖A.g (t i)‖) atTop (nhds 0) := by
        simpa [hgBar] using hgBarTendsto.norm
      exact hNormZero.eventually (Iio_mem_nhds hεg)
    rcases Filter.eventually_atTop.1 hEventuallySmall with ⟨N, hN⟩
    exact (not_lt_of_ge (htLarge N)) (hN N le_rfl)
  exact
    ⟨xBar, uBar, vBar, gBar, t, htMono, hxBarClosed, htTendsto, huTendsto, hvTendsto,
      hgBarTendsto, hgBar_ne, htLarge⟩

/-- Helper for Chapter05 Theorem 5.4.23: a positive-definite Euclidean matrix admits a trace-based
quadratic window with strictly positive lower and upper constants. This is the local support
version of the trace estimate later used to control inverse-Hessian packet limits. -/
theorem posDefQuadraticWindow_of_trace_local
    (B : MatrixN n) (hB : B.PosDef) :
    ∃ mB > 0, ∃ MB > 0, ∀ u : Point n,
      mB * ‖u‖ ^ (2 : ℕ) ≤ dotProduct u (Matrix.toEuclideanLin B u) ∧
        dotProduct u (Matrix.toEuclideanLin B u) ≤ MB * ‖u‖ ^ (2 : ℕ) := by
  let mB : ℝ := (max (Matrix.trace B⁻¹) 1)⁻¹
  let MB : ℝ := max (Matrix.trace B) 1
  have hmB_pos : 0 < mB := by
    -- The enlarged inverse-trace denominator is at least `1`, so its reciprocal is positive.
    dsimp [mB]
    positivity
  have hMB_pos : 0 < MB := by
    -- The enlarged trace constant is at least `1`, hence strictly positive.
    dsimp [MB]
    positivity
  refine ⟨mB, hmB_pos, MB, hMB_pos, ?_⟩
  intro u
  constructor
  · have hBase :
        ‖u‖ ^ (2 : ℕ) ≤
          Matrix.trace B⁻¹ * dotProduct u (Matrix.toEuclideanLin B u) := by
      have hDet : IsUnit B.det := isUnit_iff_ne_zero.mpr (ne_of_gt hB.det_pos)
      have hInvInv : (B⁻¹)⁻¹ = B := Matrix.nonsing_inv_nonsing_inv (A := B) hDet
      -- Rewrite the lower bound through `(B⁻¹)⁻¹ = B` once so the quadratic form stays on `B`.
      simpa [hInvInv] using
        normSq_le_trace_mul_inverseQuadratic_of_posDef
          (B := B⁻¹)
          hB.inv
          u
    have hEnlarged :
        ‖u‖ ^ (2 : ℕ) ≤
          max (Matrix.trace B⁻¹) 1 * dotProduct u (Matrix.toEuclideanLin B u) := by
      -- Enlarging the trace coefficient preserves the same lower quadratic bound.
      have hQuadNonneg :
          0 ≤ dotProduct u (Matrix.toEuclideanLin B u) := by
        exact hB.posSemidef.dotProduct_mulVec_nonneg u
      exact le_trans hBase <|
        mul_le_mul_of_nonneg_right
          (le_max_left (Matrix.trace B⁻¹) 1)
          hQuadNonneg
    have hDiv :
        ‖u‖ ^ (2 : ℕ) / max (Matrix.trace B⁻¹) 1 ≤
          dotProduct u (Matrix.toEuclideanLin B u) := by
      exact (div_le_iff₀ (show 0 < max (Matrix.trace B⁻¹) 1 by positivity)).2 <| by
        simpa [mul_comm, mul_left_comm, mul_assoc] using hEnlarged
    -- Replace the reciprocal coefficient by the named lower-window constant `mB`.
    simpa [mB, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hDiv
  · have hBase :
        dotProduct u (Matrix.toEuclideanLin B u) ≤ Matrix.trace B * ‖u‖ ^ (2 : ℕ) :=
      quadraticForm_le_trace_mul_normSq_of_posDefEuclidean B hB u
    -- Enlarging the trace coefficient preserves the same upper quadratic window.
    exact le_trans hBase <| by
      gcongr
      exact le_max_left (Matrix.trace B) 1

/-- Helper for Chapter05 Theorem 5.4.23: the trace-window argument is most useful later in the
explicit coefficient form. This records the same lower and upper quadratic bounds using the
canonical constants `max (trace B⁻¹) 1` and `max (trace B) 1` directly. -/
theorem posDefQuadraticWindow_explicit_of_trace_local
    (B : MatrixN n) (hB : B.PosDef) (u : Point n) :
    ‖u‖ ^ (2 : ℕ) / max (Matrix.trace B⁻¹) 1 ≤
        dotProduct u (Matrix.toEuclideanLin B u) ∧
      dotProduct u (Matrix.toEuclideanLin B u) ≤
        max (Matrix.trace B) 1 * ‖u‖ ^ (2 : ℕ) := by
  have hBaseLower :
      ‖u‖ ^ (2 : ℕ) ≤
        Matrix.trace B⁻¹ * dotProduct u (Matrix.toEuclideanLin B u) := by
    have hDet : IsUnit B.det := isUnit_iff_ne_zero.mpr (ne_of_gt hB.det_pos)
    have hInvInv : (B⁻¹)⁻¹ = B := Matrix.nonsing_inv_nonsing_inv (A := B) hDet
    -- Rewrite the standard inverse-quadratic estimate onto the ambient `B` spelling once.
    simpa [hInvInv] using
      normSq_le_trace_mul_inverseQuadratic_of_posDef
        (B := B⁻¹)
        hB.inv
        u
  have hLowerScaled :
      ‖u‖ ^ (2 : ℕ) ≤
        max (Matrix.trace B⁻¹) 1 * dotProduct u (Matrix.toEuclideanLin B u) := by
    -- Enlarging the inverse-trace coefficient preserves the same lower quadratic estimate.
    have hQuadNonneg :
        0 ≤ dotProduct u (Matrix.toEuclideanLin B u) := by
      exact hB.posSemidef.dotProduct_mulVec_nonneg u
    exact le_trans hBaseLower <|
      mul_le_mul_of_nonneg_right
        (le_max_left (Matrix.trace B⁻¹) 1)
        hQuadNonneg
  have hLower :
      ‖u‖ ^ (2 : ℕ) / max (Matrix.trace B⁻¹) 1 ≤
        dotProduct u (Matrix.toEuclideanLin B u) := by
    exact (div_le_iff₀ (show 0 < max (Matrix.trace B⁻¹) 1 by positivity)).2 <| by
      simpa [mul_comm, mul_left_comm, mul_assoc] using hLowerScaled
  have hUpper :
      dotProduct u (Matrix.toEuclideanLin B u) ≤
        max (Matrix.trace B) 1 * ‖u‖ ^ (2 : ℕ) := by
    have hBaseUpper :
        dotProduct u (Matrix.toEuclideanLin B u) ≤
          Matrix.trace B * ‖u‖ ^ (2 : ℕ) :=
      quadraticForm_le_trace_mul_normSq_of_posDefEuclidean B hB u
    -- Enlarging the trace coefficient preserves the same upper quadratic estimate.
    exact le_trans hBaseUpper <| by
      gcongr
      exact le_max_left (Matrix.trace B) 1
  -- Package the two explicit inequalities in the exact coefficient spelling consumed later.
  exact ⟨hLower, hUpper⟩

/-- Helper for Chapter05 Theorem 5.4.23: a nonzero limit of recorded gradients determines the
limit of the corresponding normalized gradient trace. -/
theorem restrictedBroyden_normalizedGradient_tendsto_of_tendsto_nonzero_local
    {D : Set (Point n)} {f : Point n → ℝ}
    (A : RestrictedBroydenMethod D f)
    {s : ℕ → ℕ} {gBar : Point n}
    (hgTendsto : Tendsto (fun i ↦ A.g (s i)) atTop (nhds gBar))
    (hgBar_ne : gBar ≠ 0) :
    Tendsto
      (fun i ↦ (‖A.g (s i)‖)⁻¹ • A.g (s i))
      atTop
      (nhds ((‖gBar‖)⁻¹ • gBar)) := by
  have hNormNe : ‖gBar‖ ≠ 0 := norm_ne_zero_iff.mpr hgBar_ne
  have hInvNorm :
      ContinuousAt (fun g : Point n ↦ (‖g‖)⁻¹) gBar := by
    have hNorm : ContinuousAt (fun g : Point n ↦ ‖g‖) gBar :=
      continuous_norm.continuousAt
    simpa [one_div] using! hNorm.inv₀ hNormNe
  have hNormalize :
      ContinuousAt (fun g : Point n ↦ (‖g‖)⁻¹ • g) gBar :=
    hInvNorm.smul continuous_id.continuousAt
  -- Normalize the gradient limit at a point where the norm does not vanish.
  convert hNormalize.tendsto.comp hgTendsto using 1
  ext i
  rfl

/-- Helper for Chapter05 Theorem 5.4.23: if the normalized search directions and normalized
gradients converge along a restricted-Broyden subsequence, then the corresponding cosine
observable converges to the negative inner product of those two limiting normalized vectors. -/
theorem restrictedBroyden_directionCos_tendsto_of_normalizedSubseq_local
    {D : Set (Point n)} (f : Point n → ℝ)
    (A : RestrictedBroydenMethod D f)
    (hB_posDef : ∀ k : ℕ, (A.B k).PosDef)
    {s : ℕ → ℕ} {uBar vBar : Point n}
    (huTendsto :
      Tendsto (fun i ↦ (‖A.d (s i)‖)⁻¹ • A.d (s i)) atTop (nhds uBar))
    (hvTendsto :
      Tendsto (fun i ↦ (‖A.g (s i)‖)⁻¹ • A.g (s i)) atTop (nhds vBar)) :
    Tendsto
      (fun i ↦ Real.cos (InnerProductGeometry.angle (A.d (s i)) (-A.g (s i))))
      atTop
      (nhds (-inner ℝ vBar uBar)) := by
  have hPointwise :
      (fun i ↦ Real.cos (InnerProductGeometry.angle (A.d (s i)) (-A.g (s i)))) =
        fun i ↦ -inner ℝ ((‖A.g (s i)‖)⁻¹ • A.g (s i)) ((‖A.d (s i)‖)⁻¹ • A.d (s i)) := by
    funext i
    have hgPos : 0 < ‖A.g (s i)‖ := norm_pos_iff.mpr (A.gradient_ne (s i))
    have hDescent :
        inner ℝ (gradient f (A (s i))) (A.d (s i)) < 0 := by
      -- Positive definiteness keeps the realized search direction strictly descending.
      simpa [isDescentDirectionAt_iff, (A.hasGradientAt (s i)).gradient] using
        A.direction_isDescentDirectionAt (hB_posDef (s i))
    have hdPos : 0 < ‖A.d (s i)‖ := by
      exact norm_pos_iff.mpr <| by
        intro hdZero
        simpa [hdZero] using hDescent
    have hBase :
        ‖A.g (s i)‖ * Real.cos (InnerProductGeometry.angle (A.d (s i)) (-A.g (s i))) =
          -(inner ℝ (A.g (s i)) (A.d (s i)) / ‖A.d (s i)‖) := by
      -- Rewrite the cosine observable through the normalized directional derivative.
      simpa [(A.hasGradientAt (s i)).gradient] using
        gradientNorm_mul_cos_angle_searchDirection_negGradient_eq_neg_gradientInner_div_norm
          f
          (A (s i))
          (A.d (s i))
    have hDiv :
        Real.cos (InnerProductGeometry.angle (A.d (s i)) (-A.g (s i))) =
          (-(inner ℝ (A.g (s i)) (A.d (s i)) / ‖A.d (s i)‖)) / ‖A.g (s i)‖ := by
      exact (eq_div_iff hgPos.ne').2 <| by
        simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hBase
    have hInner :
        (-(inner ℝ (A.g (s i)) (A.d (s i)) / ‖A.d (s i)‖)) / ‖A.g (s i)‖ =
          -inner ℝ ((‖A.g (s i)‖)⁻¹ • A.g (s i)) ((‖A.d (s i)‖)⁻¹ • A.d (s i)) := by
      calc
        (-(inner ℝ (A.g (s i)) (A.d (s i)) / ‖A.d (s i)‖)) / ‖A.g (s i)‖
            = -((inner ℝ (A.g (s i)) (A.d (s i))) / (‖A.d (s i)‖ * ‖A.g (s i)‖)) := by
                field_simp [hgPos.ne', hdPos.ne']
        _ = -((‖A.g (s i)‖)⁻¹ * ((‖A.d (s i)‖)⁻¹ * inner ℝ (A.g (s i)) (A.d (s i)))) := by
              field_simp [hgPos.ne', hdPos.ne']
        _ = -inner ℝ ((‖A.g (s i)‖)⁻¹ • A.g (s i)) ((‖A.d (s i)‖)⁻¹ • A.d (s i)) := by
              simp [real_inner_smul_left, inner_smul_right, mul_comm, mul_left_comm, mul_assoc]
    exact hDiv.trans hInner
  have hInnerTendsto :
      Tendsto
        (fun i ↦ inner ℝ ((‖A.g (s i)‖)⁻¹ • A.g (s i)) ((‖A.d (s i)‖)⁻¹ • A.d (s i)))
        atTop
        (nhds (inner ℝ vBar uBar)) :=
    hvTendsto.inner huTendsto
  -- Apply continuity of negation after rewriting the cosine observable pointwise.
  simpa [hPointwise] using hInnerTendsto.neg

namespace RestrictedBroydenMethod

/-- Helper for Chapter05 Theorem 5.4.23: once an ambient iterate cluster already lies in the
local source ball and the corresponding realized steps tend to `0`, the Wolfe curvature
inequality plus ambient gradient continuity force the normalized directional derivative to tend
to `0` along that subsequence. This is the theorem-local support version of the ambient-cluster
ratio decay used by the repaired first-half contradiction route. -/
theorem directionalRatio_tendsto_zero_atAmbientClusterLocal
    (f : Point n → ℝ) (D : Set (Point n))
    (h : HasRestrictedBroydenLocalSuperlinearAssumptions D f)
    (A : RestrictedBroydenMethod D f)
    (hB0_posDef : A.B0.PosDef)
    {xBar : Point n} {s : ℕ → ℕ}
    (hxBarBall : xBar ∈ Metric.ball h.xStar h.ε)
    (hsTendsto : Tendsto (fun i ↦ A (s i)) atTop (nhds xBar))
    (hStepZero : Tendsto (fun i ↦ RestrictedBroydenMethod.step A (s i)) atTop (nhds 0)) :
    Tendsto (fun i ↦ inner ℝ (gradient f (A (s i))) (A.d (s i)) / ‖A.d (s i)‖) atTop (nhds 0) := by
  let xBarD : D := ⟨xBar, h.ball_subset_domain hxBarBall⟩
  have hB_posDef : ∀ k : ℕ, (A.B k).PosDef :=
    A.matrices_posDef_of_initial_posDef hB0_posDef
  have hShiftTendsto :
      Tendsto (fun i ↦ A (s i + 1)) atTop (nhds xBar) :=
    RestrictedBroydenMethod.shiftedSubsequence_tendsto_of_step_tendsto_zero_local
      A hsTendsto hStepZero
  have hDiffZero :
      Tendsto (fun i ↦ A.g (s i + 1) - A.g (s i)) atTop (nhds 0) := by
    -- Route correction: use the ambient-cluster gradient-difference bridge directly instead of
    -- rebuilding an `xStar`-specialized ball-pair argument.
    have hsTendstoD :
        Tendsto (fun i ↦ A (s i)) atTop (nhds (xBarD : Point n)) := by
      simpa [xBarD] using hsTendsto
    have hShiftTendstoD :
        Tendsto (fun i ↦ A (s i + 1)) atTop (nhds (xBarD : Point n)) := by
      simpa [xBarD] using hShiftTendsto
    exact
      RestrictedBroydenMethod.ambientGradientDiff_tendsto_zero_atClusterLocal
        f D h A hsTendstoD hShiftTendstoD
  rcases wolfePowellParameters_iff.mp (inferInstance : WolfePowellParameters A.rho A.sigma) with
    ⟨_, _, hSigma_lt_one⟩
  have hOneSubSigmaPos : 0 < 1 - A.sigma := by
    linarith
  have hMajor :
      ∀ᶠ i in atTop,
        -(inner ℝ (gradient f (A (s i))) (A.d (s i)) / ‖A.d (s i)‖) ≤
          (1 / (1 - A.sigma)) * ‖A.g (s i + 1) - A.g (s i)‖ := by
    filter_upwards [] with i
    have hDescent :
        inner ℝ (gradient f (A (s i))) (A.d (s i)) < 0 := by
      -- Positive definiteness keeps the localized search direction a strict descent direction.
      simpa [isDescentDirectionAt_iff, (A.hasGradientAt (s i)).gradient] using
        A.direction_isDescentDirectionAt (hB_posDef (s i))
    have hdPos : 0 < ‖A.d (s i)‖ := by
      exact norm_pos_iff.mpr <| by
        intro hdZero
        simpa [hdZero] using hDescent
    have hCurv :
        A.sigma * inner ℝ (gradient f (A (s i))) (A.d (s i)) ≤
          inner ℝ (gradient f (A (s i + 1))) (A.d (s i)) := by
      simpa [dotProduct_eq_inner_support, real_inner_comm,
        (A.hasGradientAt (s i)).gradient, (A.hasGradientAt (s i + 1)).gradient] using
        A.curvature (s i)
    have hDiffLower :
        (1 - A.sigma) * (-(inner ℝ (gradient f (A (s i))) (A.d (s i)))) ≤
          inner ℝ (A.g (s i + 1) - A.g (s i)) (A.d (s i)) := by
      have hDiffEq :
          inner ℝ (A.g (s i + 1) - A.g (s i)) (A.d (s i)) =
            inner ℝ (gradient f (A (s i + 1))) (A.d (s i)) -
              inner ℝ (gradient f (A (s i))) (A.d (s i)) := by
        rw [inner_sub_left, (A.hasGradientAt (s i + 1)).gradient, (A.hasGradientAt (s i)).gradient]
      rw [hDiffEq]
      linarith
    have hDiffNorm :
        inner ℝ (A.g (s i + 1) - A.g (s i)) (A.d (s i)) ≤
          ‖A.g (s i + 1) - A.g (s i)‖ * ‖A.d (s i)‖ :=
      real_inner_le_norm _ _
    have hBoundRaw :
        (1 - A.sigma) * (-(inner ℝ (gradient f (A (s i))) (A.d (s i)))) ≤
          ‖A.g (s i + 1) - A.g (s i)‖ * ‖A.d (s i)‖ :=
      le_trans hDiffLower hDiffNorm
    have hDiv :
        -(inner ℝ (gradient f (A (s i))) (A.d (s i)) / ‖A.d (s i)‖) ≤
          ‖A.g (s i + 1) - A.g (s i)‖ / (1 - A.sigma) := by
      have hMul :
          (1 - A.sigma) * (-(inner ℝ (gradient f (A (s i))) (A.d (s i)) / ‖A.d (s i)‖)) ≤
            ‖A.g (s i + 1) - A.g (s i)‖ := by
        have hScaled :
            ((1 - A.sigma) * (-(inner ℝ (gradient f (A (s i))) (A.d (s i))))) /
                ‖A.d (s i)‖ ≤
              ‖A.g (s i + 1) - A.g (s i)‖ := by
          exact (div_le_iff₀ hdPos).2 <| by
            simpa [mul_assoc, mul_left_comm, mul_comm] using hBoundRaw
        simpa [neg_div, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hScaled
      exact (le_div_iff₀ hOneSubSigmaPos).2 <| by simpa [mul_comm] using hMul
    simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hDiv
  have hDiffNormZero :
      Tendsto (fun i ↦ ‖A.g (s i + 1) - A.g (s i)‖) atTop (nhds 0) := by
    -- Norm continuity turns the ambient gradient-difference limit into a scalar majorant.
    simpa using hDiffZero.norm
  have hMajorZero :
      Tendsto (fun i ↦ (1 / (1 - A.sigma)) * ‖A.g (s i + 1) - A.g (s i)‖) atTop (nhds 0) := by
    -- Fixed scalar multiples preserve the same-index ambient gradient-difference limit.
    simpa [mul_comm] using
      ((tendsto_const_nhds :
        Tendsto (fun _ : ℕ ↦ (1 / (1 - A.sigma))) atTop (nhds (1 / (1 - A.sigma)))).mul
        hDiffNormZero)
  have hRatioNegZero :
      Tendsto
        (fun i ↦ -(inner ℝ (gradient f (A (s i))) (A.d (s i)) / ‖A.d (s i)‖))
        atTop
        (nhds 0) := by
    have hNonneg :
        ∀ᶠ i in atTop,
          0 ≤ -(inner ℝ (gradient f (A (s i))) (A.d (s i)) / ‖A.d (s i)‖) := by
      filter_upwards [] with i
      have hDescent :
          inner ℝ (gradient f (A (s i))) (A.d (s i)) < 0 := by
        -- Positive definiteness keeps the localized search direction a strict descent direction.
        simpa [isDescentDirectionAt_iff, (A.hasGradientAt (s i)).gradient] using
          A.direction_isDescentDirectionAt (hB_posDef (s i))
      have hdPos : 0 < ‖A.d (s i)‖ := by
        exact norm_pos_iff.mpr <| by
          intro hdZero
          simpa [hdZero] using hDescent
      have hDivNeg :
          inner ℝ (gradient f (A (s i))) (A.d (s i)) / ‖A.d (s i)‖ < 0 :=
        div_neg_of_neg_of_pos hDescent hdPos
      linarith
    -- Squeeze the normalized directional derivative between `0` and the vanishing curvature
    -- majorant at the ambient cluster.
    exact squeeze_zero' hNonneg hMajor hMajorZero
  -- Negating the ratio recovers the textbook normalized directional derivative itself.
  simpa using hRatioNegZero.neg

/-- Helper for Chapter05 Theorem 5.4.23: once a same-index restricted-Broyden subsequence and its
one-step shift both stay inside the source ball and the realized steps tend to `0`, the cosine
observable also tends to `0` on that same subsequence. This support-local owner restores the
ball-subsequence contradiction surface without reopening the ambient-cluster route. -/
theorem directionCos_tendsto_zero_of_ballPair_stepZeroLocal
    (f : Point n → ℝ) (D : Set (Point n))
    (h : HasRestrictedBroydenLocalSuperlinearAssumptions D f)
    (A : RestrictedBroydenMethod D f)
    (hB0_posDef : A.B0.PosDef)
    {s : ℕ → ℕ}
    (hBallPair :
      ∀ᶠ i in atTop,
        A (s i) ∈ Metric.ball h.xStar h.ε ∧
          A (s i + 1) ∈ Metric.ball h.xStar h.ε)
    (hStepZero : Tendsto (fun i ↦ RestrictedBroydenMethod.step A (s i)) atTop (nhds 0))
    {εg : ℝ}
    (hεg : 0 < εg)
    (hsLarge : ∀ i : ℕ, εg ≤ ‖A.g (s i)‖) :
    Tendsto
      (fun i ↦ Real.cos (InnerProductGeometry.angle (A.d (s i)) (-A.g (s i))))
      atTop
      (nhds 0) := by
  have hB_posDef : ∀ k : ℕ, (A.B k).PosDef :=
    A.matrices_posDef_of_initial_posDef hB0_posDef
  have hRatioZero :
      Tendsto
        (fun i ↦ inner ℝ (gradient f (A (s i))) (A.d (s i)) / ‖A.d (s i)‖)
        atTop
        (nhds 0) :=
    RestrictedBroydenMethod.directionalRatio_tendsto_zero_of_ballPair_stepZero
      f D h A hB0_posDef hBallPair hStepZero
  have hRatioNegZero :
      Tendsto
        (fun i ↦ -(inner ℝ (gradient f (A (s i))) (A.d (s i)) / ‖A.d (s i)‖))
        atTop
        (nhds 0) := by
    -- Negating the normalized directional derivative keeps the same vanishing limit.
    simpa using hRatioZero.neg
  have hMajor :
      ∀ᶠ i in atTop,
        Real.cos (InnerProductGeometry.angle (A.d (s i)) (-A.g (s i))) ≤
          (1 / εg) * (-(inner ℝ (gradient f (A (s i))) (A.d (s i)) / ‖A.d (s i)‖)) := by
    filter_upwards [] with i
    have hCosPos :
        0 < Real.cos (InnerProductGeometry.angle (A.d (s i)) (-A.g (s i))) :=
      restrictedBroyden_directionCos_posLocal A hB_posDef (s i)
    have hCosId :
        ‖A.g (s i)‖ * Real.cos (InnerProductGeometry.angle (A.d (s i)) (-A.g (s i))) =
          -(inner ℝ (A.g (s i)) (A.d (s i)) / ‖A.d (s i)‖) := by
      -- Rewrite the cosine factor through the normalized directional derivative.
      simpa [(A.hasGradientAt (s i)).gradient] using
        gradientNorm_mul_cos_angle_searchDirection_negGradient_eq_neg_gradientInner_div_norm
          f (A (s i)) (A.d (s i))
    have hScaled :
        εg * Real.cos (InnerProductGeometry.angle (A.d (s i)) (-A.g (s i))) ≤
          -(inner ℝ (A.g (s i)) (A.d (s i)) / ‖A.d (s i)‖) := by
      calc
        εg * Real.cos (InnerProductGeometry.angle (A.d (s i)) (-A.g (s i)))
            ≤ ‖A.g (s i)‖ *
                Real.cos (InnerProductGeometry.angle (A.d (s i)) (-A.g (s i))) := by
                  exact mul_le_mul_of_nonneg_right (hsLarge i) (le_of_lt hCosPos)
        _ = -(inner ℝ (A.g (s i)) (A.d (s i)) / ‖A.d (s i)‖) := hCosId
    have hDiv :=
      (le_div_iff₀ hεg).2 <| by simpa [mul_comm, mul_left_comm, mul_assoc] using hScaled
    simpa [(A.hasGradientAt (s i)).gradient, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc]
      using hDiv
  have hMajorZero :
      Tendsto
        (fun i ↦ (1 / εg) * (-(inner ℝ (gradient f (A (s i))) (A.d (s i)) / ‖A.d (s i)‖)))
        atTop
        (nhds 0) := by
    -- Fixed scalar multiples preserve the ball-pair ratio limit.
    simpa [mul_comm] using
      ((tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ 1 / εg) atTop (nhds (1 / εg))).mul
        hRatioNegZero)
  have hCosZero :
      Tendsto
        (fun i ↦ Real.cos (InnerProductGeometry.angle (A.d (s i)) (-A.g (s i))))
        atTop
        (nhds 0) := by
    have hNonneg :
        ∀ᶠ i in atTop,
          0 ≤ Real.cos (InnerProductGeometry.angle (A.d (s i)) (-A.g (s i))) := by
      filter_upwards [] with i
      exact (restrictedBroyden_directionCos_posLocal A hB_posDef (s i)).le
    -- Squeeze the cosine observable between `0` and the vanishing ratio majorant.
    exact squeeze_zero' hNonneg hMajor hMajorZero
  simpa using hCosZero

/-- Helper for Chapter05 Theorem 5.4.23: once an ambient iterate cluster already lies in the
local source ball, a same-index large-gradient subsequence with vanishing realized steps has
its cosine observable tending to `0`. This is the support-file ambient-cluster decay theorem
needed by the repaired first-half contradiction route. -/
theorem directionCos_tendsto_zero_atAmbientClusterLocal
    (f : Point n → ℝ) (D : Set (Point n))
    (h : HasRestrictedBroydenLocalSuperlinearAssumptions D f)
    (A : RestrictedBroydenMethod D f)
    (hB0_posDef : A.B0.PosDef)
    {xBar : Point n} {s : ℕ → ℕ}
    (hxBarBall : xBar ∈ Metric.ball h.xStar h.ε)
    (hsTendsto : Tendsto (fun i ↦ A (s i)) atTop (nhds xBar))
    (hStepZero : Tendsto (fun i ↦ RestrictedBroydenMethod.step A (s i)) atTop (nhds 0))
    {εg : ℝ}
    (hεg : 0 < εg)
    (hsLarge : ∀ i : ℕ, εg ≤ ‖A.g (s i)‖) :
    Tendsto
      (fun i ↦ Real.cos (InnerProductGeometry.angle (A.d (s i)) (-A.g (s i))))
      atTop
      (nhds 0) := by
  have hB_posDef : ∀ k : ℕ, (A.B k).PosDef :=
    A.matrices_posDef_of_initial_posDef hB0_posDef
  have hRatioZero :
      Tendsto
        (fun i ↦ inner ℝ (gradient f (A (s i))) (A.d (s i)) / ‖A.d (s i)‖)
        atTop
        (nhds 0) :=
    RestrictedBroydenMethod.directionalRatio_tendsto_zero_atAmbientClusterLocal
      f D h A hB0_posDef hxBarBall hsTendsto hStepZero
  have hRatioNegZero :
      Tendsto
        (fun i ↦ -(inner ℝ (gradient f (A (s i))) (A.d (s i)) / ‖A.d (s i)‖))
        atTop
        (nhds 0) := by
    -- Negating the normalized directional derivative keeps the same vanishing limit.
    simpa using hRatioZero.neg
  have hMajor :
      ∀ᶠ i in atTop,
        Real.cos (InnerProductGeometry.angle (A.d (s i)) (-A.g (s i))) ≤
          (1 / εg) * (-(inner ℝ (gradient f (A (s i))) (A.d (s i)) / ‖A.d (s i)‖)) := by
    filter_upwards [] with i
    have hCosPos :
        0 < Real.cos (InnerProductGeometry.angle (A.d (s i)) (-A.g (s i))) :=
      restrictedBroyden_directionCos_posLocal A hB_posDef (s i)
    have hCosId :
        ‖A.g (s i)‖ * Real.cos (InnerProductGeometry.angle (A.d (s i)) (-A.g (s i))) =
          -(inner ℝ (A.g (s i)) (A.d (s i)) / ‖A.d (s i)‖) := by
      -- Rewrite the cosine factor through the normalized directional derivative.
      simpa [(A.hasGradientAt (s i)).gradient] using
        gradientNorm_mul_cos_angle_searchDirection_negGradient_eq_neg_gradientInner_div_norm
          f (A (s i)) (A.d (s i))
    have hScaled :
        εg * Real.cos (InnerProductGeometry.angle (A.d (s i)) (-A.g (s i))) ≤
          -(inner ℝ (A.g (s i)) (A.d (s i)) / ‖A.d (s i)‖) := by
      calc
        εg * Real.cos (InnerProductGeometry.angle (A.d (s i)) (-A.g (s i)))
            ≤ ‖A.g (s i)‖ *
                Real.cos (InnerProductGeometry.angle (A.d (s i)) (-A.g (s i))) := by
                  exact mul_le_mul_of_nonneg_right (hsLarge i) (le_of_lt hCosPos)
        _ = -(inner ℝ (A.g (s i)) (A.d (s i)) / ‖A.d (s i)‖) := hCosId
    have hDiv :=
      (le_div_iff₀ hεg).2 <| by simpa [mul_comm, mul_left_comm, mul_assoc] using hScaled
    simpa [(A.hasGradientAt (s i)).gradient, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc]
      using hDiv
  have hMajorZero :
      Tendsto
        (fun i ↦ (1 / εg) * (-(inner ℝ (gradient f (A (s i))) (A.d (s i)) / ‖A.d (s i)‖)))
        atTop
        (nhds 0) := by
    -- Fixed scalar multiples preserve the ambient-cluster ratio limit.
    simpa [mul_comm] using
      ((tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ 1 / εg) atTop (nhds (1 / εg))).mul
        hRatioNegZero)
  have hCosZero :
      Tendsto
        (fun i ↦ Real.cos (InnerProductGeometry.angle (A.d (s i)) (-A.g (s i))))
        atTop
        (nhds 0) := by
    have hNonneg :
        ∀ᶠ i in atTop,
          0 ≤ Real.cos (InnerProductGeometry.angle (A.d (s i)) (-A.g (s i))) := by
      filter_upwards [] with i
      exact (restrictedBroyden_directionCos_posLocal A hB_posDef (s i)).le
    -- Squeeze the cosine observable between `0` and the vanishing ratio majorant.
    exact squeeze_zero' hNonneg hMajor hMajorZero
  simpa using hCosZero

end RestrictedBroydenMethod

/-- Helper for Chapter05 Theorem 5.4.23: once a large-gradient subsequence with a uniform cosine
lower bound already converges to an ambient cluster inside the local source ball, the
ambient-cluster cosine-decay theorem contradicts that fixed positive lower cosine barrier. This
support-file owner is the direct consumer for the future packet contradiction. -/
theorem restrictedBroyden_false_of_gradientCosLower_atAmbientClusterLocal
    (f : Point n → ℝ) (D : Set (Point n))
    (h : HasRestrictedBroydenLocalSuperlinearAssumptions D f)
    (A : RestrictedBroydenMethod D f)
    (hB0_posDef : A.B0.PosDef)
    {xBar : Point n} {s : ℕ → ℕ}
    (hxBarBall : xBar ∈ Metric.ball h.xStar h.ε)
    (hsMono : StrictMono s)
    (hsTendsto : Tendsto (fun i ↦ A (s i)) atTop (nhds xBar))
    {εg cCos : ℝ}
    (hεg : 0 < εg)
    (hcCos : 0 < cCos)
    (hsLarge : ∀ i : ℕ, εg ≤ ‖A.g (s i)‖)
    (hsCos :
      ∀ i : ℕ, cCos ≤ Real.cos (InnerProductGeometry.angle (A.d (s i)) (-A.g (s i)))) :
    False := by
  have hStepZero :
      Tendsto (fun i ↦ RestrictedBroydenMethod.step A (s i)) atTop (nhds 0) :=
    restrictedBroyden_stepTendsto_zero_of_gradientCosLowerSubsequence_local
      f D h A hB0_posDef hsMono hεg hcCos hsLarge hsCos
  have hCosZero :
      Tendsto
        (fun i ↦ Real.cos (InnerProductGeometry.angle (A.d (s i)) (-A.g (s i))))
        atTop
        (nhds 0) :=
    RestrictedBroydenMethod.directionCos_tendsto_zero_atAmbientClusterLocal
      f D h A hB0_posDef hxBarBall hsTendsto hStepZero hεg hsLarge
  have hEventuallyLt :
      ∀ᶠ i in atTop,
        Real.cos (InnerProductGeometry.angle (A.d (s i)) (-A.g (s i))) < cCos :=
    hCosZero.eventually (Iio_mem_nhds hcCos)
  rcases Filter.eventually_atTop.1 hEventuallyLt with ⟨N, hN⟩
  -- The fixed positive cosine lower bound contradicts the ambient-cluster cosine decay.
  exact (not_lt_of_ge (hsCos N)) (hN N le_rfl)

/-- Helper for Chapter05 Theorem 5.4.23: if a same-index large-gradient subsequence stays inside
the source ball and keeps the cosine observable uniformly away from `0`, then the ball-local
cosine-decay theorem gives an immediate contradiction. This restores the direct contradiction
surface used after extracting a packet tail with a fixed cosine floor. -/
theorem restrictedBroyden_false_of_gradientCosLower_onBallSubsequenceLocal
    (f : Point n → ℝ) (D : Set (Point n))
    (h : HasRestrictedBroydenLocalSuperlinearAssumptions D f)
    (A : RestrictedBroydenMethod D f)
    (hB0_posDef : A.B0.PosDef)
    (hBall : ∀ k : ℕ, A k ∈ Metric.ball h.xStar h.ε)
    {s : ℕ → ℕ}
    (hsMono : StrictMono s)
    {εg cCos : ℝ}
    (hεg : 0 < εg)
    (hcCos : 0 < cCos)
    (hsLarge : ∀ i : ℕ, εg ≤ ‖A.g (s i)‖)
    (hsCos :
      ∀ i : ℕ, cCos ≤ Real.cos (InnerProductGeometry.angle (A.d (s i)) (-A.g (s i)))) :
    False := by
  have hStepZero :
      Tendsto (fun i ↦ RestrictedBroydenMethod.step A (s i)) atTop (nhds 0) :=
    restrictedBroyden_stepTendsto_zero_of_gradientCosLowerSubsequence_local
      f D h A hB0_posDef hsMono hεg hcCos hsLarge hsCos
  have hBallPair :
      ∀ᶠ i in atTop,
        A (s i) ∈ Metric.ball h.xStar h.ε ∧
          A (s i + 1) ∈ Metric.ball h.xStar h.ε := by
    filter_upwards [] with i
    exact ⟨hBall (s i), hBall (s i + 1)⟩
  have hCosZero :
      Tendsto
        (fun i ↦ Real.cos (InnerProductGeometry.angle (A.d (s i)) (-A.g (s i))))
        atTop
        (nhds 0) :=
    RestrictedBroydenMethod.directionCos_tendsto_zero_of_ballPair_stepZeroLocal
      f D h A hB0_posDef hBallPair hStepZero hεg hsLarge
  have hEventuallyLt :
      ∀ᶠ i in atTop,
        Real.cos (InnerProductGeometry.angle (A.d (s i)) (-A.g (s i))) < cCos :=
    hCosZero.eventually (Iio_mem_nhds hcCos)
  rcases Filter.eventually_atTop.1 hEventuallyLt with ⟨N, hN⟩
  -- The fixed positive cosine lower bound contradicts the ball-local cosine decay.
  exact (not_lt_of_ge (hsCos N)) (hN N le_rfl)

/-- Helper for Chapter05 Theorem 5.4.23: rewriting the normalized gradient-limit endpoint through
the nonzero packet gradient does not change whether the limiting cosine endpoint vanishes. -/
lemma restrictedBroyden_packetNormalizedGradientEndpointEqLocal
    {D : Set (Point n)} {f : Point n → ℝ}
    (A : RestrictedBroydenMethod D f)
    {s : ℕ → ℕ} {vBar gBar : Point n}
    (hvTendsto :
      Tendsto (fun i ↦ (‖A.g (s i)‖)⁻¹ • A.g (s i)) atTop (nhds vBar))
    (hgBarTendsto : Tendsto (fun i ↦ A.g (s i)) atTop (nhds gBar))
    (hgBar_ne : gBar ≠ 0) :
    vBar = (‖gBar‖)⁻¹ • gBar := by
  have hNormalizedTendsto :
      Tendsto
        (fun i ↦ (‖A.g (s i)‖)⁻¹ • A.g (s i))
        atTop
        (nhds ((‖gBar‖)⁻¹ • gBar)) :=
    restrictedBroyden_normalizedGradient_tendsto_of_tendsto_nonzero_local
      A hgBarTendsto hgBar_ne
  -- Compare the two normalized-gradient limits on the same packet trace.
  exact tendsto_nhds_unique hvTendsto hNormalizedTendsto

/-- Helper for Chapter05 Theorem 5.4.23: rewriting the normalized gradient-limit endpoint through
the nonzero packet gradient does not change whether the limiting cosine endpoint vanishes. -/
lemma restrictedBroyden_packetEndpointNonzero_of_gradientEndpointNonzero_local
    {uBar vBar gBar : Point n}
    (hvBarEq : vBar = (‖gBar‖)⁻¹ • gBar)
    (hgBar_ne : gBar ≠ 0)
    (hEndpoint : -inner ℝ gBar uBar ≠ 0) :
    -inner ℝ vBar uBar ≠ 0 := by
  intro hZero
  have hNormNe : (‖gBar‖ : ℝ) ≠ 0 := norm_ne_zero_iff.mpr hgBar_ne
  have hScaled :
      (‖gBar‖)⁻¹ * (-inner ℝ gBar uBar) = 0 := by
    -- Normalize the packet endpoint once so the nonvanishing scalar factor can be canceled.
    simpa [hvBarEq, real_inner_smul_left, mul_comm, mul_left_comm, mul_assoc] using hZero
  have hEndpointZero : -inner ℝ gBar uBar = 0 := by
    exact (mul_eq_zero.mp hScaled).resolve_left (inv_ne_zero hNormNe)
  exact hEndpoint hEndpointZero

/-- Helper for Chapter05 Theorem 5.4.23: the exact packet endpoint observable is the inverse
quadratic form of the recorded gradient divided by the realized direction norm. This freezes the
first remaining hole onto one stable matrix-normal form before any trace-window lower bound is
applied. -/
lemma restrictedBroyden_packetEndpointObservable_eq_inverseQuadraticLocal
    {D : Set (Point n)} {f : Point n → ℝ}
    (A : RestrictedBroydenMethod D f)
    {s : ℕ → ℕ} (i : ℕ) :
    -inner ℝ (A.g (s i)) ((‖A.d (s i)‖)⁻¹ • A.d (s i)) =
      inner ℝ (A.g (s i))
        (Matrix.toEuclideanLin ((A.B (s i))⁻¹) (A.g (s i))) / ‖A.d (s i)‖ := by
  have hDir :
      A.d (s i) = -Matrix.toEuclideanLin ((A.B (s i))⁻¹) (A.g (s i)) :=
    (A.stepSpec (s i)).1
  -- Rewrite the normalized packet direction once through the inverse-Hessian action.
  calc
    -inner ℝ (A.g (s i)) ((‖A.d (s i)‖)⁻¹ • A.d (s i))
        = -((‖A.d (s i)‖)⁻¹ * inner ℝ (A.g (s i)) (A.d (s i))) := by
            simp [inner_smul_right]
    _ = inner ℝ (A.g (s i))
          (Matrix.toEuclideanLin ((A.B (s i))⁻¹) (A.g (s i))) / ‖A.d (s i)‖ := by
          rw [hDir]
          simp [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc]

/-- Helper for Chapter05 Theorem 5.4.23: once the exact packet endpoint observable stays above a
fixed positive constant eventually, its limit `-inner ℝ gBar uBar` is strictly positive and
hence nonzero. This isolates the final limit step from the still-missing packet trace window. -/
lemma restrictedBroyden_packetGradientEndpointObservableTendstoLocal
    {D : Set (Point n)} {f : Point n → ℝ}
    (A : RestrictedBroydenMethod D f)
    {s : ℕ → ℕ} {gBar uBar : Point n}
    (hgBarTendsto : Tendsto (fun i ↦ A.g (s i)) atTop (nhds gBar))
    (huTendsto :
      Tendsto (fun i ↦ (‖A.d (s i)‖)⁻¹ • A.d (s i)) atTop (nhds uBar)) :
    Tendsto
      (fun i ↦ -(inner ℝ (A.g (s i)) ((‖A.d (s i)‖)⁻¹ • A.d (s i))))
      atTop
      (nhds (-(inner ℝ gBar uBar))) := by
  have hInnerTendsto :
      Tendsto
        (fun i ↦ inner ℝ (A.g (s i)) ((‖A.d (s i)‖)⁻¹ • A.d (s i)))
        atTop
        (nhds (inner ℝ gBar uBar)) :=
    hgBarTendsto.inner huTendsto
  -- Keep the observable in the explicit `-(inner ...)` normal form so the negation transport
  -- does not rely on the fragile `-inner` notation.
  exact hInnerTendsto.neg

/-- Helper for Chapter05 Theorem 5.4.23: once the exact packet endpoint observable stays above a
fixed positive constant eventually, its limit `-inner ℝ gBar uBar` is strictly positive and
hence nonzero. This isolates the final limit step from the still-missing packet trace window. -/
lemma restrictedBroyden_packetGradientEndpointNonzero_of_eventuallyLowerBoundLocal
    {D : Set (Point n)} {f : Point n → ℝ}
    (A : RestrictedBroydenMethod D f)
    {s : ℕ → ℕ} {gBar uBar : Point n} {c : ℝ}
    (hc : 0 < c)
    (hObsTendsto :
      Tendsto
        (fun i ↦ -inner ℝ (A.g (s i)) ((‖A.d (s i)‖)⁻¹ • A.d (s i)))
        atTop
        (nhds (-inner ℝ gBar uBar)))
    (hEventually :
      ∀ᶠ i in atTop, c ≤ -inner ℝ (A.g (s i)) ((‖A.d (s i)‖)⁻¹ • A.d (s i))) :
    -inner ℝ gBar uBar ≠ 0 := by
  have hLimitGe : c ≤ -inner ℝ gBar uBar := by
    by_contra hLimitLt
    have hEventuallyLt :
        ∀ᶠ i in atTop,
          -inner ℝ (A.g (s i)) ((‖A.d (s i)‖)⁻¹ • A.d (s i)) < c :=
      hObsTendsto.eventually (Iio_mem_nhds (not_le.mp hLimitLt))
    rcases Filter.eventually_atTop.1 (hEventually.and hEventuallyLt) with ⟨N, hN⟩
    exact (not_lt_of_ge (hN N le_rfl).1) (hN N le_rfl).2
  have hLimitPos : 0 < -inner ℝ gBar uBar :=
    lt_of_lt_of_le hc hLimitGe
  exact ne_of_gt hLimitPos

/-- Helper for Chapter05 Theorem 5.4.23: a large-gradient restricted-Broyden subsequence cannot
already converge to `h.xStar`, because gradient continuity at the stationary minimizer would force
the same recorded gradient norms to vanish. This support-visible owner isolates the easy
`xBar = h.xStar` branch of the remaining local-Wolfe core. -/
theorem restrictedBroyden_false_of_largeGradientSubsequence_tendstoXStar_local
    (f : Point n → ℝ) (D : Set (Point n))
    (h : HasRestrictedBroydenLocalSuperlinearAssumptions D f)
    (A : RestrictedBroydenMethod D f)
    {εg : ℝ} (hεg : 0 < εg)
    {s : ℕ → ℕ}
    (hsTendsto : Tendsto (fun i ↦ A (s i)) atTop (nhds h.xStar))
    (hsLarge : ∀ i : ℕ, εg ≤ ‖A.g (s i)‖) :
    False := by
  let xStarD : D := ⟨h.xStar, h.xStar_mem⟩
  have hGradStarZero : gradient f h.xStar = 0 := by
    -- The distinguished local minimizer is stationary for the ambient gradient field.
    rw [gradient, IsLocalMin.fderiv_eq_zero h.isLocalMin, map_zero]
  have hGradTendsto :
      Tendsto (fun i ↦ A.g (s i)) atTop (nhds (gradient f xStarD)) := by
    -- Rewrite the limit point as a domain-owned cluster so the local gradient-continuity owner
    -- applies directly on this subsequence.
    have hsTendstoD :
        Tendsto (fun i ↦ A (s i)) atTop (nhds (xStarD : Point n)) := by
      simpa [xStarD] using hsTendsto
    simpa [xStarD] using
      restrictedBroyden_gradientSubsequence_tendsto_gradientAtClusterLocal
        f D h A hsTendstoD
  have hNormZero :
      Tendsto (fun i ↦ ‖A.g (s i)‖) atTop (nhds 0) := by
    -- Route correction: once the subsequence limit is `h.xStar`, the contradiction surface is
    -- the scalar gradient norm, not a new cosine observable.
    simpa [xStarD, hGradStarZero] using hGradTendsto.norm
  have hEventuallySmall :
      ∀ᶠ i in atTop, ‖A.g (s i)‖ < εg :=
    hNormZero.eventually (Iio_mem_nhds hεg)
  rcases Filter.eventually_atTop.1 hEventuallySmall with ⟨N, hN⟩
  exact (not_lt_of_ge (hsLarge N)) (hN N le_rfl)

/-- Helper for Chapter05 Theorem 5.4.23: if the extracted packet converges to a limit point
`xBar ≠ h.xStar`, then the domain-level quadratic suboptimality barrier already gives a fixed
positive lower bound for the packet objective gap above `f h.xStar`. This keeps the later
trace-window route on the actual packet `t` instead of reopening an ambient continuity
argument at a boundary cluster point. -/
lemma packetGapFloor_of_nonxStarLocal
    (f : Point n → ℝ) (D : Set (Point n))
    (h : HasRestrictedBroydenLocalSuperlinearAssumptions D f)
    (A : RestrictedBroydenMethod D f)
    {xBar : Point n} {t : ℕ → ℕ}
    (hxBarEq : xBar ≠ h.xStar)
    (htTendsto : Tendsto (fun i ↦ A (t i)) atTop (nhds xBar)) :
    ∃ cGap > 0, ∀ᶠ i in atTop, cGap ≤ f (A (t i)) - f h.xStar := by
  obtain ⟨cSub, hcSub, hSubopt⟩ := exists_pos_mul_distSq_le_suboptimality_onDomain f D h
  let r : ℝ := ‖xBar - h.xStar‖ / 2
  have hDistPos : 0 < ‖xBar - h.xStar‖ := by
    exact norm_pos_iff.mpr (sub_ne_zero.mpr hxBarEq)
  have hr_pos : 0 < r := by
    dsimp [r]
    positivity
  have hNearZero :
      Tendsto (fun i ↦ ‖A (t i) - xBar‖) atTop (nhds 0) := by
    have hDiffZero :
        Tendsto (fun i ↦ A (t i) - xBar) atTop (nhds (0 : Point n)) := by
      -- Subtract the constant limit point so the packet displacement is centered at `0`.
      simpa using
        htTendsto.sub (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ xBar) atTop (nhds xBar))
    -- Norm continuity turns the centered packet displacement into a scalar limit.
    simpa using hDiffZero.norm
  have hEventuallyFar :
      ∀ᶠ i in atTop, r ≤ ‖A (t i) - h.xStar‖ := by
    have hEventuallyNear :
        ∀ᶠ i in atTop, ‖A (t i) - xBar‖ < r :=
      hNearZero.eventually (Iio_mem_nhds hr_pos)
    filter_upwards [hEventuallyNear] with i hi
    have hTriangle :
        ‖xBar - h.xStar‖ ≤ ‖A (t i) - xBar‖ + ‖A (t i) - h.xStar‖ := by
      calc
        ‖xBar - h.xStar‖ = ‖(xBar - A (t i)) + (A (t i) - h.xStar)‖ := by
            abel_nf
        _ ≤ ‖xBar - A (t i)‖ + ‖A (t i) - h.xStar‖ := norm_add_le _ _
        _ = ‖A (t i) - xBar‖ + ‖A (t i) - h.xStar‖ := by
            rw [norm_sub_rev]
    by_contra hFar
    have hltFar : ‖A (t i) - h.xStar‖ < r := not_le.mp hFar
    have hltSum :
        ‖A (t i) - xBar‖ + ‖A (t i) - h.xStar‖ < ‖xBar - h.xStar‖ := by
      dsimp [r] at hi hltFar
      linarith
    exact (not_lt_of_ge hTriangle) hltSum
  refine ⟨cSub * r ^ (2 : ℕ), by positivity, ?_⟩
  filter_upwards [hEventuallyFar] with i hi
  have hGap :
      cSub * ‖A (t i) - h.xStar‖ ^ (2 : ℕ) ≤ f (A (t i)) - f h.xStar :=
    hSubopt (A (t i)) (A.iterates_mem (t i))
  have hRadiusSq :
      r ^ (2 : ℕ) ≤ ‖A (t i) - h.xStar‖ ^ (2 : ℕ) := by
    nlinarith [hi, norm_nonneg (A (t i) - h.xStar)]
  have hScaled :
      cSub * r ^ (2 : ℕ) ≤ cSub * ‖A (t i) - h.xStar‖ ^ (2 : ℕ) := by
    gcongr
  -- Push the fixed packet distance floor through the global suboptimality barrier.
  exact le_trans hScaled hGap

/-- Helper for Chapter05 Theorem 5.4.23: the domain-level uniform-convexity package controls the
suboptimality gap above `f h.xStar` by the current gradient norm squared on the whole domain.
This is the source-facing scalar bridge needed before the packet contradiction can talk to the
actual restricted-Broyden gradient trace. -/
theorem restrictedBroyden_suboptimality_le_invMulGradientSq_onDomainLocal
    (f : Point n → ℝ) (D : Set (Point n))
    (h : HasRestrictedBroydenLocalSuperlinearAssumptions D f) :
    ∀ x ∈ D, f x - f h.xStar ≤ (1 / h.m) * ‖gradient f x‖ ^ (2 : ℕ) := by
  let S : Set (Point n) := interior D
  have hxStar_memS : h.xStar ∈ S := by
    -- The packaged source ball sits inside `D`, so `h.xStar` is an interior point of the
    -- domain.
    rw [mem_interior_iff_mem_nhds]
    exact Filter.mem_of_superset (Metric.ball_mem_nhds h.xStar h.ε_pos) h.ball_subset_domain
  have hS_open : IsOpen S := isOpen_interior
  have hS_convex : Convex ℝ S := h.convex_domain.interior
  have hC2S : ContDiffOn ℝ 2 f S := h.contDiffOn.mono interior_subset
  have hDiffS : DifferentiableOn ℝ f S := hC2S.differentiableOn (by norm_num)
  have hStrongS : StrongConvexOn S h.m f := by
    -- Rebuild the interior strong-convexity owner locally so this support file does not depend on
    -- a later aggregate theorem-local projection.
    refine
      (strongConvexOn_iff_iteratedFDeriv_lower_bound hS_open hS_convex hC2S h.m).2 ?_
    intro z hz u
    have hC2z : ContDiffAt ℝ 2 f z := hC2S.contDiffAt (hS_open.mem_nhds hz)
    calc
      h.m * ‖u‖ ^ (2 : ℕ) ≤ dotProduct u (Matrix.toEuclideanLin (h.hessian z) u) :=
        h.uniform_convex z (interior_subset hz) u
      _ = (iteratedFDeriv ℝ 2 f z) ![u, u] := by
          rw [iteratedFDerivDiag_eq_inner_fderivGradient_local hC2z]
          rw [(h.hessian_hasFDerivAt z (interior_subset hz)).fderiv]
          simpa using (Matrix.inner_toEuclideanCLM (h.hessian z) u u).symm
  obtain ⟨c, hc, hSupport⟩ :=
    (exists_strongConvexOn_iff_ge_gradient_inner_sub_add_sq
      hS_open hS_convex hDiffS).1 ⟨h.m, h.m_pos, hStrongS⟩
  intro x hx
  let u : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  let z : ℕ → Point n := fun n ↦ AffineMap.lineMap x h.xStar (u n)
  let g : ℝ → ℝ := fun t ↦ f (AffineMap.lineMap x h.xStar t)
  have hLineCont : Continuous (fun t : ℝ ↦ AffineMap.lineMap x h.xStar t) := by
    simpa using
      ((AffineMap.contDiff_lineMap x h.xStar :
        ContDiff ℝ 1 (fun t : ℝ ↦ AffineMap.lineMap x h.xStar t)).continuous)
  have hLineMaps :
      Set.MapsTo (fun t : ℝ ↦ AffineMap.lineMap x h.xStar t) (Set.Icc (0 : ℝ) 1) D := by
    intro t ht
    simpa [S] using h.convex_domain.lineMap_mem hx h.xStar_mem ht
  have hContG : ContinuousOn g (Set.Icc (0 : ℝ) 1) := by
    intro t ht
    -- Continuity of `f` on `D` transports to the scalar chord from `x` to `h.xStar`.
    exact
      (h.contDiffOn.continuousOn (AffineMap.lineMap x h.xStar t) (hLineMaps ht)).comp
        hLineCont.continuousWithinAt
        hLineMaps
  have hu_mem : ∀ n : ℕ, u n ∈ Set.Icc (0 : ℝ) 1 := by
    intro n
    constructor
    · positivity
    · dsimp [u]
      have hden : (1 : ℝ) ≤ (n : ℝ) + 1 := by
        have hn_nonneg : (0 : ℝ) ≤ n := by
          exact_mod_cast Nat.zero_le n
        nlinarith
      simpa using one_div_le_one_div_of_le (show (0 : ℝ) < 1 by norm_num) hden
  have hu_tendsto : Tendsto u atTop (nhdsWithin (0 : ℝ) (Set.Icc (0 : ℝ) 1)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall hu_mem⟩
    simpa [u] using (tendsto_one_div_add_atTop_nhds_zero_nat : Tendsto u atTop (nhds 0))
  have hu0 : Tendsto u atTop (nhds 0) := by
    simpa [u] using (tendsto_one_div_add_atTop_nhds_zero_nat : Tendsto u atTop (nhds 0))
  have hgu_tendsto : Tendsto (fun n ↦ g (u n)) atTop (nhds (g 0)) := by
    have hG0 : Tendsto g (nhdsWithin (0 : ℝ) (Set.Icc (0 : ℝ) 1)) (nhds (g 0)) :=
      hContG 0 (by simp)
    exact hG0.comp hu_tendsto
  have hz_memS : ∀ n : ℕ, z n ∈ S := by
    intro n
    have hu_ioc : u n ∈ Set.Ioc (0 : ℝ) 1 := by
      refine ⟨?_, ?_⟩
      · positivity
      · dsimp [u]
        have hden : (1 : ℝ) ≤ (n : ℝ) + 1 := by
          have hn_nonneg : (0 : ℝ) ≤ n := by
            exact_mod_cast Nat.zero_le n
          nlinarith
        simpa using one_div_le_one_div_of_le (show (0 : ℝ) < 1 by norm_num) hden
    -- Strictly interior chord points stay in `interior D` once one endpoint is already
    -- interior.
    simpa [u, z, S, AffineMap.lineMap_apply_module', add_comm, add_left_comm, add_assoc] using
      h.convex_domain.add_smul_sub_mem_interior hx hxStar_memS hu_ioc
  have hLineTendsto : Tendsto z atTop (nhds x) := by
    -- Let the chord parameter tend to `0` so the interior support inequality approaches `x`.
    have hLineAt : ContinuousAt (fun t : ℝ ↦ AffineMap.lineMap x h.xStar t) 0 :=
      hLineCont.continuousAt
    convert hLineAt.tendsto.comp hu0 using 1
    · funext n
      simp [z, u, Function.comp]
    · simp [z]
  have hGradTendsto :
      Tendsto (fun n ↦ gradient f (z n)) atTop (nhds (gradient f x)) := by
    have hGradContAt : ContinuousAt (gradient f) x := (h.hessian_hasFDerivAt x hx).continuousAt
    exact hGradContAt.tendsto.comp hLineTendsto
  have hGapAlong :
      ∀ n : ℕ,
        f (z n) - f h.xStar ≤ -inner ℝ (gradient f (z n)) (h.xStar - z n) := by
    intro n
    have hSupportAt :
        f h.xStar ≥
          f (z n) + inner ℝ (gradient f (z n)) (h.xStar - z n) +
            (c / 2) * ‖h.xStar - z n‖ ^ (2 : ℕ) := by
      -- Apply the interior support inequality at the current interior approximation point.
      simpa [S, z, add_assoc, add_left_comm, add_comm] using
        hSupport (z n) (hz_memS n) h.xStar hxStar_memS
    have hQuadNonneg : 0 ≤ (c / 2) * ‖h.xStar - z n‖ ^ (2 : ℕ) := by
      positivity
    linarith
  have hGapTendsto :
      Tendsto (fun n ↦ f (z n) - f h.xStar) atTop (nhds (f x - f h.xStar)) := by
    -- Pass the boundary approximation through the scalar objective gap.
    simpa [g, z, u, AffineMap.lineMap_apply_zero] using hgu_tendsto.sub tendsto_const_nhds
  have hInnerTendsto :
      Tendsto
        (fun n ↦ -inner ℝ (gradient f (z n)) (h.xStar - z n))
        atTop
        (nhds (-inner ℝ (gradient f x) (h.xStar - x))) := by
    -- The same boundary approximation transports the first-order support term.
    exact
      (hGradTendsto.inner (tendsto_const_nhds.sub hLineTendsto)).neg
  have hGapInner :
      f x - f h.xStar ≤ -inner ℝ (gradient f x) (h.xStar - x) := by
    exact le_of_tendsto_of_tendsto' hGapTendsto hInnerTendsto hGapAlong
  have hInnerBound :
      inner ℝ (gradient f x) (x - h.xStar) ≤
        (1 / h.m) * ‖gradient f x‖ ^ (2 : ℕ) := by
    have hDist :
        ‖x - h.xStar‖ ≤ (1 / h.m) * ‖gradient f x‖ :=
      restrictedBroyden_distance_le_invMulGradientOnDomain f D h x hx
    calc
      inner ℝ (gradient f x) (x - h.xStar)
          ≤ ‖gradient f x‖ * ‖x - h.xStar‖ := real_inner_le_norm _ _
      _ ≤ ‖gradient f x‖ * ((1 / h.m) * ‖gradient f x‖) := by
            exact mul_le_mul_of_nonneg_left hDist (norm_nonneg _)
      _ = (1 / h.m) * ‖gradient f x‖ ^ (2 : ℕ) := by
            ring
  -- Combine the domain support inequality with the domain distance-vs-gradient comparison.
  calc
    f x - f h.xStar ≤ -inner ℝ (gradient f x) (h.xStar - x) := hGapInner
    _ = inner ℝ (gradient f x) (x - h.xStar) := by
          rw [inner_sub_right, inner_sub_right]
          ring
    _ ≤ (1 / h.m) * ‖gradient f x‖ ^ (2 : ℕ) := hInnerBound

/-- Helper for Chapter05 Theorem 5.4.23: the packet objective-gap floor on a non-`xStar` packet
limit upgrades to a uniform positive lower bound for the actual recorded gradients. This is the
actual-run invariant needed before any trace-window argument can be applied back on the packet
indices. -/
lemma packetActualGradientLower_of_gapFloorLocal
    (f : Point n → ℝ) (D : Set (Point n))
    (h : HasRestrictedBroydenLocalSuperlinearAssumptions D f)
    (A : RestrictedBroydenMethod D f)
    (hB0_posDef : A.B0.PosDef)
    {xBar : Point n} {t : ℕ → ℕ}
    (htMono : StrictMono t)
    (hxBarEq : xBar ≠ h.xStar)
    (htTendsto : Tendsto (fun i ↦ A (t i)) atTop (nhds xBar)) :
    ∃ δ > 0, ∀ k : ℕ, δ ≤ ‖A.g k‖ := by
  obtain ⟨cGap, hcGap, hGapEventually⟩ :=
    packetGapFloor_of_nonxStarLocal f D h A hxBarEq htTendsto
  rcases Filter.eventually_atTop.1 hGapEventually with ⟨N, hGapTail⟩
  let δ : ℝ := Real.sqrt (cGap * h.m)
  have hArg_pos : 0 < cGap * h.m := by
    exact mul_pos hcGap h.m_pos
  refine ⟨δ, Real.sqrt_pos.2 hArg_pos, ?_⟩
  intro k
  have hObjAntitone :
      Antitone (fun i ↦ f (A i)) :=
    restrictedBroyden_objective_antitone_of_localWolfe_support f A hB0_posDef
  let i : ℕ := max k N
  have hk_le_ti : k ≤ t i := by
    have hk_le_i : k ≤ i := le_max_left _ _
    exact le_trans hk_le_i (htMono.id_le i)
  have hGapActual : cGap ≤ f (A k) - f h.xStar := by
    have hGapStage : cGap ≤ f (A (t i)) - f h.xStar := hGapTail i (le_max_right _ _)
    have hStageLe : f (A (t i)) ≤ f (A k) := hObjAntitone hk_le_ti
    linarith
  have hGapUpper :
      f (A k) - f h.xStar ≤ (1 / h.m) * ‖gradient f (A k)‖ ^ (2 : ℕ) :=
    restrictedBroyden_suboptimality_le_invMulGradientSq_onDomainLocal
      f D h (A k) (A.iterates_mem k)
  have hgEq : gradient f (A k) = A.g k := by
    simpa using (A.hasGradientAt k).gradient
  have hGradSq : cGap * h.m ≤ ‖A.g k‖ ^ (2 : ℕ) := by
    have hScaled :=
      mul_le_mul_of_nonneg_left hGapUpper h.m_pos.le
    have hUpperMul :
        h.m * (f (A k) - f h.xStar) ≤ ‖gradient f (A k)‖ ^ (2 : ℕ) := by
      simpa [div_eq_mul_inv, h.m_pos.ne', mul_assoc, mul_left_comm, mul_comm] using hScaled
    have hLowerMul : cGap * h.m ≤ h.m * (f (A k) - f h.xStar) := by
      nlinarith [hGapActual, h.m_pos]
    have hGradSq' : cGap * h.m ≤ ‖gradient f (A k)‖ ^ (2 : ℕ) :=
      le_trans hLowerMul hUpperMul
    simpa [hgEq] using hGradSq'
  have hδ_sq : δ ^ (2 : ℕ) = cGap * h.m := by
    have hArg_nonneg : 0 ≤ cGap * h.m := le_of_lt hArg_pos
    calc
      δ ^ (2 : ℕ) = δ * δ := by ring
      _ = cGap * h.m := by
            dsimp [δ]
            simpa [pow_two] using Real.sq_sqrt hArg_nonneg
  have hδ_nonneg : 0 ≤ δ := le_of_lt (Real.sqrt_pos.2 hArg_pos)
  have hGradNonneg : 0 ≤ ‖A.g k‖ := norm_nonneg _
  have hδ_le : δ ≤ ‖A.g k‖ := by
    nlinarith [hGradSq, hδ_sq, hδ_nonneg, hGradNonneg]
  exact hδ_le

/-- Helper for Chapter05 Theorem 5.4.23: once a non-`xStar` packet branch supplies the packet
gap floor, the induced actual-run gradient floor keeps every finite prefix of the zero-tolerance
quasi-Newton bridge generated. This packages the exact setup surface needed before any packet
trace-prefix contradiction is assembled. -/
lemma packetGeneratedThrough_of_nonxStarLocal
    (f : Point n → ℝ) (D : Set (Point n))
    (h : HasRestrictedBroydenLocalSuperlinearAssumptions D f)
    (A : RestrictedBroydenMethod D f)
    (hB0_posDef : A.B0.PosDef)
    {xBar : Point n} {t : ℕ → ℕ}
    (htMono : StrictMono t)
    (hxBarEq : xBar ≠ h.xStar)
    (htTendsto : Tendsto (fun i ↦ A (t i)) atTop (nhds xBar)) :
    ∃ δ > 0, (∀ k : ℕ, δ ≤ ‖A.g k‖) ∧
      ∀ N : ℕ,
        (A.toGeneralQuasiNewtonMethod
          (A.matrices_posDef_of_initial_posDef hB0_posDef)).GeneratedThrough (N + 1) := by
  obtain ⟨δ, hδ, hGradLower⟩ :=
    packetActualGradientLower_of_gapFloorLocal
      f D h A hB0_posDef htMono hxBarEq htTendsto
  have hB_posDef : ∀ k : ℕ, (A.B k).PosDef :=
    A.matrices_posDef_of_initial_posDef hB0_posDef
  refine ⟨δ, hδ, hGradLower, ?_⟩
  intro N
  -- The packet-derived actual-run gradient floor is exactly the input required by the canonical
  -- generated-through bridge on the zero-tolerance quasi-Newton owner.
  intro i hi
  have hGradPos : 0 < ‖A.g i‖ := lt_of_lt_of_le hδ (hGradLower i)
  -- Keep the generated-through proof on the concrete inverse-form run owner exposed in `Run.lean`.
  simpa [RestrictedBroydenRun.toGeneralQuasiNewtonMethod] using hGradPos

namespace RestrictedBroydenMethod

/-- Helper for Chapter05 Theorem 5.4.23: each realized inverse quadratic reciprocal is bounded
above by the trace of the matching Hessian approximation. This is the packet-side terminal
reciprocal estimate needed before converting a trace upper bound into a uniform inverse
quadratic lower bound. -/
lemma inverseQuadraticReciprocal_le_traceLocal
    {D : Set (Point n)} {f : Point n → ℝ}
    (A : RestrictedBroydenMethod D f)
    (hB_posDef : ∀ k : ℕ, (A.B k).PosDef)
    (k : ℕ) :
    ‖A.g k‖ ^ (2 : ℕ) /
        inner ℝ (A.g k) (Matrix.toEuclideanLin ((A.B k)⁻¹) (A.g k)) ≤
      Matrix.trace (A.B k) := by
  let q : ℝ :=
    inner ℝ (A.g k) (Matrix.toEuclideanLin ((A.B k)⁻¹) (A.g k))
  have hq_pos : 0 < q := by
    -- Positive definiteness keeps the inverse quadratic denominator strictly positive on the
    -- nonzero recorded gradient.
    have hDotPos :
        0 <
          dotProduct (A.g k) (Matrix.toEuclideanLin ((A.B k)⁻¹) (A.g k)) := by
      have hg_ne' : (A.g k).1 ≠ 0 := by
        simpa using A.gradient_ne k
      simpa using (hB_posDef k).inv.dotProduct_mulVec_pos hg_ne'
    simpa only [q, dotProduct_eq_inner_assumptions, real_inner_comm] using! hDotPos
  have hRayleigh :
      ‖A.g k‖ ^ (2 : ℕ) ≤ Matrix.trace (A.B k) * q := by
    -- Apply the positive-definite trace-versus-inverse-quadratic estimate on the actual
    -- Hessian approximation at stage `k`.
    have hBase :=
      normSq_le_trace_mul_inverseQuadratic_of_posDef
        (B := A.B k) (hB_posDef k) (A.g k)
    simpa only [q, dotProduct_eq_inner_assumptions, real_inner_comm] using! hBase
  exact
    (div_le_iff₀ hq_pos).2 <| by
      simpa [q, mul_comm, mul_left_comm, mul_assoc] using hRayleigh

end RestrictedBroydenMethod

/-- Helper for Chapter05 Theorem 5.4.23: an eventual trace upper bound on the realized Hessian
approximations turns the packet gradient floor into the exact inverse-quadratic lower bound used
by the endpoint observable bridge. -/
lemma packetInverseQuadraticLower_of_traceUpperLocal
    (f : Point n → ℝ) (D : Set (Point n))
    (h : HasRestrictedBroydenLocalSuperlinearAssumptions D f)
    (A : RestrictedBroydenMethod D f)
    (hB0_posDef : A.B0.PosDef)
    {t : ℕ → ℕ} {δ mq : ℝ}
    (hδ : 0 < δ)
    (hmq : 0 < mq)
    (hGradLower : ∀ i : ℕ, δ ≤ ‖A.g (t i)‖)
    (hTraceUpper : ∀ᶠ i in atTop, Matrix.trace (A.B (t i)) ≤ mq⁻¹) :
    ∀ᶠ i in atTop,
      mq * ‖A.g (t i)‖ ^ (2 : ℕ) ≤
        inner ℝ (A.g (t i))
          (Matrix.toEuclideanLin ((A.B (t i))⁻¹) (A.g (t i))) := by
  have hB_posDef : ∀ k : ℕ, (A.B k).PosDef :=
    A.matrices_posDef_of_initial_posDef hB0_posDef
  filter_upwards [hTraceUpper] with i hi
  have hInvQuadLe :
      ‖A.g (t i)‖ ^ (2 : ℕ) /
          inner ℝ (A.g (t i))
            (Matrix.toEuclideanLin ((A.B (t i))⁻¹) (A.g (t i))) ≤
        mq⁻¹ := by
    exact le_trans
      (RestrictedBroydenMethod.inverseQuadraticReciprocal_le_traceLocal A hB_posDef (t i))
      hi
  have hInvQuadPos :
      0 <
        inner ℝ (A.g (t i))
          (Matrix.toEuclideanLin ((A.B (t i))⁻¹) (A.g (t i))) := by
    have hDotPos :
        0 <
          dotProduct (A.g (t i))
            (Matrix.toEuclideanLin ((A.B (t i))⁻¹) (A.g (t i))) := by
      have hg_ne' : (A.g (t i)).1 ≠ 0 := by
        have hgPos : 0 < ‖A.g (t i)‖ := lt_of_lt_of_le hδ (hGradLower i)
        simpa using (norm_pos_iff.mp hgPos)
      simpa using (hB_posDef (t i)).inv.dotProduct_mulVec_pos hg_ne'
    simpa only [dotProduct_eq_inner_assumptions, real_inner_comm] using! hDotPos
  -- Move the reciprocal trace estimate to the exact inverse-quadratic spelling consumed later.
  have hScaled := (div_le_iff₀ hInvQuadPos).mp hInvQuadLe
  rw [← div_eq_inv_mul] at hScaled
  exact (mul_comm _ _).trans_le ((le_div_iff₀ hmq).mp hScaled)

/-- Helper for Chapter05 Theorem 5.4.23: an eventual inverse-trace upper bound controls the
realized search-direction norm by the current recorded gradient norm on the same packet trace.
This is the second quantitative conditioning input consumed by the endpoint observable bridge. -/
lemma packetDirectionNormUpper_of_inverseTraceUpperLocal
    (f : Point n → ℝ) (D : Set (Point n))
    (h : HasRestrictedBroydenLocalSuperlinearAssumptions D f)
    (A : RestrictedBroydenMethod D f)
    (hB0_posDef : A.B0.PosDef)
    {t : ℕ → ℕ} {Md : ℝ}
    (hMd : 0 < Md)
    (hInvTraceUpper : ∀ᶠ i in atTop, Matrix.trace ((A.B (t i))⁻¹) ≤ Md) :
    ∀ᶠ i in atTop, ‖A.d (t i)‖ ≤ Md * ‖A.g (t i)‖ := by
  have hB_posDef : ∀ k : ℕ, (A.B k).PosDef :=
    A.matrices_posDef_of_initial_posDef hB0_posDef
  filter_upwards [hInvTraceUpper] with i hi
  have hInvPosDef : ((A.B (t i))⁻¹).PosDef := (hB_posDef (t i)).inv
  have hqUpper :
      inner ℝ (A.g (t i))
          (Matrix.toEuclideanLin ((A.B (t i))⁻¹) (A.g (t i))) ≤
        Matrix.trace ((A.B (t i))⁻¹) * ‖A.g (t i)‖ ^ (2 : ℕ) := by
    -- First control the inverse quadratic form by the inverse trace on the current gradient.
    have hBase :=
      quadraticForm_le_trace_mul_normSq_of_posDefEuclidean
        ((A.B (t i))⁻¹) hInvPosDef (A.g (t i))
    simpa only [dotProduct_eq_inner_assumptions, real_inner_comm] using! hBase
  have hDirSqLe :
      ‖A.d (t i)‖ ^ (2 : ℕ) ≤
        Matrix.trace ((A.B (t i))⁻¹) *
          inner ℝ (A.g (t i))
            (Matrix.toEuclideanLin ((A.B (t i))⁻¹) (A.g (t i))) := by
    -- Then apply the reciprocal trace bound to the realized direction itself.
    have hBase :=
      normSq_le_trace_mul_inverseQuadratic_of_posDef
        (B := (A.B (t i))⁻¹) hInvPosDef (A.d (t i))
    have hDet : IsUnit (A.B (t i)).det :=
      isUnit_iff_ne_zero.mpr (ne_of_gt (hB_posDef (t i)).det_pos)
    have hDirection :
        A.d (t i) = -Matrix.toEuclideanLin ((A.B (t i))⁻¹) (A.g (t i)) :=
      A.direction_eq (t i)
    have hCurrentQuad :
        dotProduct (A.d (t i)) (Matrix.toEuclideanLin (A.B (t i)) (A.d (t i))) =
          inner ℝ (A.g (t i))
            (Matrix.toEuclideanLin ((A.B (t i))⁻¹) (A.g (t i))) := by
      -- Rewrite the Hessian action on the realized direction back to the current gradient.
      calc
        dotProduct (A.d (t i)) (Matrix.toEuclideanLin (A.B (t i)) (A.d (t i)))
            = dotProduct
                (-Matrix.toEuclideanLin ((A.B (t i))⁻¹) (A.g (t i)))
                (Matrix.toEuclideanLin (A.B (t i))
                  (-Matrix.toEuclideanLin ((A.B (t i))⁻¹) (A.g (t i)))) := by
                    rw [hDirection]
        _ = dotProduct
              (Matrix.toEuclideanLin ((A.B (t i))⁻¹) (A.g (t i)))
              (A.g (t i)) := by
                have hI : Matrix.toEuclideanLin (A.B (t i))
                    (Matrix.toEuclideanLin ((A.B (t i))⁻¹) (A.g (t i))) = A.g (t i) := by
                  apply WithLp.ofLp_injective
                  simp [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hDet]
                rw [map_neg, hI, WithLp.ofLp_neg, WithLp.ofLp_neg,
                  neg_dotProduct, dotProduct_neg, neg_neg]
        _ = inner ℝ (A.g (t i))
              (Matrix.toEuclideanLin ((A.B (t i))⁻¹) (A.g (t i))) := by
                exact dotProduct_eq_inner_assumptions _ _
    simpa only [Matrix.nonsing_inv_nonsing_inv _ hDet, hCurrentQuad] using! hBase
  have hTraceSq :
      ‖A.d (t i)‖ ^ (2 : ℕ) ≤ Md ^ (2 : ℕ) * ‖A.g (t i)‖ ^ (2 : ℕ) := by
    have hTraceMul :
        Matrix.trace ((A.B (t i))⁻¹) *
            inner ℝ (A.g (t i))
              (Matrix.toEuclideanLin ((A.B (t i))⁻¹) (A.g (t i))) ≤
          Md ^ (2 : ℕ) * ‖A.g (t i)‖ ^ (2 : ℕ) := by
      calc
        Matrix.trace ((A.B (t i))⁻¹) *
            inner ℝ (A.g (t i))
              (Matrix.toEuclideanLin ((A.B (t i))⁻¹) (A.g (t i)))
            ≤ Matrix.trace ((A.B (t i))⁻¹) *
                (Matrix.trace ((A.B (t i))⁻¹) * ‖A.g (t i)‖ ^ (2 : ℕ)) := by
                  exact mul_le_mul_of_nonneg_left hqUpper ((hInvPosDef.posSemidef.trace_nonneg))
        _ = (Matrix.trace ((A.B (t i))⁻¹)) ^ (2 : ℕ) * ‖A.g (t i)‖ ^ (2 : ℕ) := by
              ring
        _ ≤ Md ^ (2 : ℕ) * ‖A.g (t i)‖ ^ (2 : ℕ) := by
              exact mul_le_mul_of_nonneg_right
                (pow_le_pow_left₀ hInvPosDef.posSemidef.trace_nonneg hi _) (sq_nonneg _)
    exact le_trans hDirSqLe hTraceMul
  have hDirNonneg : 0 ≤ ‖A.d (t i)‖ := norm_nonneg _
  have hGradNonneg : 0 ≤ ‖A.g (t i)‖ := norm_nonneg _
  have hMdNonneg : 0 ≤ Md := le_of_lt hMd
  -- Take square roots on both sides after packaging the same scalar `Md` on the right.
  apply (sq_le_sq₀ hDirNonneg (mul_nonneg hMdNonneg hGradNonneg)).mp
  rwa [mul_pow]

/-- Helper for Chapter05 Theorem 5.4.23: once the packet-conditioning bridge supplies an
inverse-quadratic lower bound and a direction-norm upper bound, the exact packet endpoint
observable stays uniformly away from `0` on the original packet trace. -/
lemma packetEndpointObservableLower_of_conditioningLocal
    (f : Point n → ℝ) (D : Set (Point n))
    (h : HasRestrictedBroydenLocalSuperlinearAssumptions D f)
    (A : RestrictedBroydenMethod D f)
    (hB0_posDef : A.B0.PosDef)
    {t : ℕ → ℕ} {δ mq Md : ℝ}
    (hδ : 0 < δ)
    (hmq : 0 < mq)
    (hMd : 0 < Md)
    (hGradLower : ∀ i : ℕ, δ ≤ ‖A.g (t i)‖)
    (hConditioning :
      ∀ᶠ i in atTop,
        mq * ‖A.g (t i)‖ ^ (2 : ℕ) ≤
            inner ℝ (A.g (t i))
              (Matrix.toEuclideanLin ((A.B (t i))⁻¹) (A.g (t i))) ∧
          ‖A.d (t i)‖ ≤ Md * ‖A.g (t i)‖) :
    ∃ c > 0,
      ∀ᶠ i in atTop,
        c ≤ -inner ℝ (A.g (t i)) ((‖A.d (t i)‖)⁻¹ • A.d (t i)) := by
  have hB_posDef : ∀ k : ℕ, (A.B k).PosDef :=
    A.matrices_posDef_of_initial_posDef hB0_posDef
  let c : ℝ := mq * δ / Md
  have hc : 0 < c := by
    dsimp [c]
    positivity
  refine ⟨c, hc, ?_⟩
  filter_upwards [hConditioning] with i hi
  rcases hi with ⟨hqLower, hdUpper⟩
  have hgPos : 0 < ‖A.g (t i)‖ := lt_of_lt_of_le hδ (hGradLower i)
  have hDirDescent :
      inner ℝ (gradient f (A (t i))) (A.d (t i)) < 0 := by
    -- Positive definiteness keeps the recorded direction nonzero, so its norm is a legal
    -- denominator in the endpoint normalization below.
    simpa [isDescentDirectionAt_iff, (A.hasGradientAt (t i)).gradient] using
      A.direction_isDescentDirectionAt (hB_posDef (t i))
  have hdPos : 0 < ‖A.d (t i)‖ := by
    exact norm_pos_iff.mpr <| by
      intro hdZero
      simpa [hdZero] using hDirDescent
  have hmq_nonneg : 0 ≤ mq := le_of_lt hmq
  have hScaled :
      c * ‖A.d (t i)‖ ≤
        inner ℝ (A.g (t i))
          (Matrix.toEuclideanLin ((A.B (t i))⁻¹) (A.g (t i))) := by
    calc
      c * ‖A.d (t i)‖ ≤ c * (Md * ‖A.g (t i)‖) := by
            gcongr
      _ = mq * δ * ‖A.g (t i)‖ := by
            dsimp [c]
            field_simp [hMd.ne']
      _ ≤ mq * ‖A.g (t i)‖ * ‖A.g (t i)‖ := by
            have hMul :
                δ * ‖A.g (t i)‖ ≤ ‖A.g (t i)‖ * ‖A.g (t i)‖ := by
              nlinarith [hGradLower i, hgPos.le]
            have hScaledMul := mul_le_mul_of_nonneg_left hMul hmq_nonneg
            simpa [pow_two, mul_assoc, mul_left_comm, mul_comm] using hScaledMul
      _ = mq * ‖A.g (t i)‖ ^ (2 : ℕ) := by
            ring
      _ ≤ inner ℝ (A.g (t i))
            (Matrix.toEuclideanLin ((A.B (t i))⁻¹) (A.g (t i))) := hqLower
  have hDiv :
      c ≤
        inner ℝ (A.g (t i))
          (Matrix.toEuclideanLin ((A.B (t i))⁻¹) (A.g (t i))) / ‖A.d (t i)‖ := by
    exact (le_div_iff₀ hdPos).2 <| by
      simpa [mul_comm, mul_left_comm, mul_assoc] using hScaled
  -- Rewrite once to the exact endpoint observable consumed by the packet contradiction.
  simpa [restrictedBroyden_packetEndpointObservable_eq_inverseQuadraticLocal (A := A) (s := t) i]
    using hDiv


/-- Helper for Chapter05 Theorem 5.4.23: on the original packet trace, a uniform positive lower
bound for the exact endpoint observable upgrades to a uniform positive lower bound for the cosine
observable once the source-ball gradient norms are uniformly bounded above. This is the direct
bridge from the first remaining packet scalar estimate to the already-proved cosine-decay
contradiction theorem. -/
lemma packetCosineLower_of_endpointObservableLocal
    (f : Point n → ℝ) (D : Set (Point n))
    (h : HasRestrictedBroydenLocalSuperlinearAssumptions D f)
    (A : RestrictedBroydenMethod D f)
    (hB0_posDef : A.B0.PosDef)
    (hStartLevel_local :
      lowerLevelSetOn D f (A 0) ⊆ Metric.ball h.xStar h.ε)
    {εg : ℝ} (hεg : 0 < εg)
    {t : ℕ → ℕ}
    (htLarge : ∀ i : ℕ, εg ≤ ‖A.g (t i)‖)
    (hEndpointObservableLower :
      ∃ c > 0,
        ∀ᶠ i in atTop,
          c ≤ -inner ℝ (A.g (t i)) ((‖A.d (t i)‖)⁻¹ • A.d (t i))) :
    ∃ cCos > 0,
      ∀ᶠ i in atTop,
        cCos ≤ Real.cos (InnerProductGeometry.angle (A.d (t i)) (-A.g (t i))) := by
  obtain ⟨L, hLip⟩ := restrictedBroyden_gradientLipschitzOnBall_local f D h
  have hB_posDef : ∀ k : ℕ, (A.B k).PosDef :=
    A.matrices_posDef_of_initial_posDef hB0_posDef
  have hBall : ∀ k : ℕ, A k ∈ Metric.ball h.xStar h.ε :=
    restrictedBroyden_iterates_mem_ball_of_localWolfe_support
      f D h A hB0_posDef hStartLevel_local
  have hGradStarZero : gradient f h.xStar = 0 := by
    -- The distinguished local minimizer is stationary, so the ball Lipschitz estimate controls
    -- `‖A.g (t i)‖` directly by the source-ball radius.
    rw [gradient, IsLocalMin.fderiv_eq_zero h.isLocalMin, map_zero]
  let M : ℝ := max ((L : ℝ) * h.ε) εg
  have hM_pos : 0 < M := by
    -- Enlarge the ball-Lipschitz gradient bound by `εg` so the divisor stays strictly positive.
    dsimp [M]
    exact lt_of_lt_of_le hεg (le_max_right _ _)
  have hGradUpper : ∀ i : ℕ, ‖A.g (t i)‖ ≤ M := by
    intro i
    have hBallTi : A (t i) ∈ Metric.ball h.xStar h.ε := hBall (t i)
    have hLipBound :
        ‖gradient f (A (t i)) - gradient f h.xStar‖ ≤
          (L : ℝ) * dist (A (t i)) h.xStar := by
      simpa [dist_eq_norm] using
        hLip.dist_le_mul
          (A (t i))
          hBallTi
          h.xStar
          (by simpa [Metric.mem_ball] using h.ε_pos)
    have hgEq : gradient f (A (t i)) = A.g (t i) := by
      simpa using (A.hasGradientAt (t i)).gradient
    have hNormLe : ‖A.g (t i)‖ ≤ (L : ℝ) * h.ε := by
      calc
        ‖A.g (t i)‖ = ‖gradient f (A (t i)) - gradient f h.xStar‖ := by
          rw [hgEq, hGradStarZero, sub_zero]
        _ ≤ (L : ℝ) * dist (A (t i)) h.xStar := hLipBound
        _ ≤ (L : ℝ) * h.ε := by
              gcongr
              exact le_of_lt <| by simpa [Metric.mem_ball] using hBallTi
    exact le_trans hNormLe (le_max_left _ _)
  rcases hEndpointObservableLower with ⟨c, hc, hEventually⟩
  refine ⟨c / M, div_pos hc hM_pos, ?_⟩
  filter_upwards [hEventually] with i hi
  have hCosId :
      ‖A.g (t i)‖ * Real.cos (InnerProductGeometry.angle (A.d (t i)) (-A.g (t i))) =
        -inner ℝ (A.g (t i)) ((‖A.d (t i)‖)⁻¹ • A.d (t i)) := by
    -- Rewrite the cosine observable through the exact packet endpoint observable once.
    calc
      ‖A.g (t i)‖ * Real.cos (InnerProductGeometry.angle (A.d (t i)) (-A.g (t i))) =
          -(inner ℝ (A.g (t i)) (A.d (t i)) / ‖A.d (t i)‖) := by
            simpa [(A.hasGradientAt (t i)).gradient] using
              gradientNorm_mul_cos_angle_searchDirection_negGradient_eq_neg_gradientInner_div_norm
                f
                (A (t i))
                (A.d (t i))
      _ = -inner ℝ (A.g (t i)) ((‖A.d (t i)‖)⁻¹ • A.d (t i)) := by
            simp [inner_smul_right, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc]
  have hCosNonneg :
      0 ≤ Real.cos (InnerProductGeometry.angle (A.d (t i)) (-A.g (t i))) := by
    exact (restrictedBroyden_directionCos_posLocal A hB_posDef (t i)).le
  have hScaled :
      c ≤ M * Real.cos (InnerProductGeometry.angle (A.d (t i)) (-A.g (t i))) := by
    calc
      c ≤ ‖A.g (t i)‖ *
            Real.cos (InnerProductGeometry.angle (A.d (t i)) (-A.g (t i))) := by
              simpa [hCosId] using hi
      _ ≤ M * Real.cos (InnerProductGeometry.angle (A.d (t i)) (-A.g (t i))) := by
            exact mul_le_mul_of_nonneg_right (hGradUpper i) hCosNonneg
  exact (div_le_iff₀ hM_pos).2 <| by
    simpa [M, mul_comm, mul_left_comm, mul_assoc] using hScaled

namespace RestrictedBroydenMethod

/-- Helper for Chapter05 Theorem 5.4.23: one restricted-Broyden update increases the Hessian
trace by at most the `θ = 1` dual-DFP endpoint on the same realized secant data. This is the
theorem-local one-step matrix bridge needed before any packet trace-window budget is assembled. -/
lemma traceStep_le_dualDfpEndpointLocal
    {D : Set (Point n)} {f : Point n → ℝ}
    (A : RestrictedBroydenMethod D f)
    (hB_posDef : ∀ k : ℕ, (A.B k).PosDef)
    (k : ℕ) :
    let s : Point n := A (k + 1) - A k
    let y : Point n := A.g (k + 1) - A.g k
    Matrix.trace (A.B (k + 1)) ≤
      Matrix.trace (dfpDualHessianUpdate (A.B k) s y) := by
  let s : Point n := A (k + 1) - A k
  let y : Point n := A.g (k + 1) - A.g k
  have hSymm : (A.B k).IsSymm := by
    simpa using (hB_posDef k).isHermitian
  have hsy : dotProduct s y ≠ 0 := by
    exact ne_of_gt (A.secant_curvature_pos k)
  have hsBs : 0 < dotProduct s (Matrix.toEuclideanLin (A.B k) s) := by
    simpa [s] using A.step_quadratic_pos k
  have hTraceRestricted :
      Matrix.trace (restrictedBroydenHessianUpdate (A.B k) s y A.θ) =
        Matrix.trace (A.B k) + ‖y‖ ^ (2 : ℕ) / dotProduct s y -
          ‖Matrix.toEuclideanLin (A.B k) s‖ ^ (2 : ℕ) /
            dotProduct s (Matrix.toEuclideanLin (A.B k) s) +
          A.θ * ‖restrictedBroydenHessianDirection (A.B k) s y‖ ^ (2 : ℕ) := by
    -- Freeze the restricted update trace on the canonical scalar normal form before comparing it
    -- to the `θ = 1` endpoint.
    simpa using
      restrictedBroydenHessianUpdate_trace_eq_secantRatio_sub_currentQuadratic_add_directionNormSq
        (A.B k) s y A.θ
  have hTraceDfp :
      Matrix.trace (dfpDualHessianUpdate (A.B k) s y) =
        Matrix.trace (A.B k) + ‖y‖ ^ (2 : ℕ) / dotProduct s y -
          ‖Matrix.toEuclideanLin (A.B k) s‖ ^ (2 : ℕ) /
            dotProduct s (Matrix.toEuclideanLin (A.B k) s) +
          ‖restrictedBroydenHessianDirection (A.B k) s y‖ ^ (2 : ℕ) := by
    have hDfpEq :
        dfpDualHessianUpdate (A.B k) s y =
          restrictedBroydenHessianUpdate (A.B k) s y 1 := by
      -- Route correction: identify the dual-DFP endpoint with the restricted update at `θ = 1`
      -- before expanding traces, so the comparison only touches the single correction term.
      calc
        dfpDualHessianUpdate (A.B k) s y = broydenClassHessianUpdate (A.B k) s y 1 := by
          symm
          exact broydenClassHessianUpdate_one_eq_dfpDualHessianUpdate (A.B k) s y
        _ = restrictedBroydenHessianUpdate (A.B k) s y 1 := by
          rw [broydenClassHessianUpdate_eq_explicitUpdate (A.B k) hSymm s y 1 hsy hsBs]
          rfl
    calc
      Matrix.trace (dfpDualHessianUpdate (A.B k) s y)
          = Matrix.trace (restrictedBroydenHessianUpdate (A.B k) s y 1) := by
              rw [hDfpEq]
      _ = Matrix.trace (A.B k) + ‖y‖ ^ (2 : ℕ) / dotProduct s y -
            ‖Matrix.toEuclideanLin (A.B k) s‖ ^ (2 : ℕ) /
              dotProduct s (Matrix.toEuclideanLin (A.B k) s) +
            1 * ‖restrictedBroydenHessianDirection (A.B k) s y‖ ^ (2 : ℕ) := by
              simpa using
                restrictedBroydenHessianUpdate_trace_eq_secantRatio_sub_currentQuadratic_add_directionNormSq
                  (A.B k) s y 1
      _ = Matrix.trace (A.B k) + ‖y‖ ^ (2 : ℕ) / dotProduct s y -
            ‖Matrix.toEuclideanLin (A.B k) s‖ ^ (2 : ℕ) /
              dotProduct s (Matrix.toEuclideanLin (A.B k) s) +
            ‖restrictedBroydenHessianDirection (A.B k) s y‖ ^ (2 : ℕ) := by
              ring
  have hθ_le : A.θ ≤ 1 := A.theta_mem.2.le
  have hDirSq_nonneg :
      0 ≤ ‖restrictedBroydenHessianDirection (A.B k) s y‖ ^ (2 : ℕ) := by
    positivity
  -- Compare the only parameter-dependent term: `A.θ ≤ 1` keeps the restricted correction below
  -- the dual-DFP endpoint because the correction norm square is nonnegative.
  have hTraceLe :
      Matrix.trace (restrictedBroydenHessianUpdate (A.B k) s y A.θ) ≤
        Matrix.trace (dfpDualHessianUpdate (A.B k) s y) := by
    rw [hTraceRestricted, hTraceDfp]
    nlinarith
  -- Rewrite the next Hessian model to the explicit restricted update before applying the
  -- scalar comparison.
  simpa [s, y, A.broyden_update k] using hTraceLe

/-- Helper for Chapter05 Theorem 5.4.23: a uniform positive lower bound on the recorded gradient
norms keeps every finite prefix of the canonical zero-tolerance quasi-Newton bridge generated.
This freezes the nonterminal-prefix surface once before the packet trace budget is assembled. -/
lemma generatedThrough_of_gradNormLower
    {D : Set (Point n)} {f : Point n → ℝ}
    (A : RestrictedBroydenMethod D f)
    (hB_posDef : ∀ k : ℕ, (A.B k).PosDef)
    {δ : ℝ} (hδ : 0 < δ)
    (hGradLower : ∀ k : ℕ, δ ≤ ‖A.g k‖) :
    ∀ N : ℕ, ((A : RestrictedBroydenRun D f).toGeneralQuasiNewtonMethod hB_posDef).GeneratedThrough (N + 1) := by
  intro N i hi
  have hGradPos : 0 < ‖A.g i‖ := lt_of_lt_of_le hδ (hGradLower i)
  -- The bridge owner has stopping tolerance `0`, so the positive gradient floor keeps every
  -- earlier stage strictly nonterminal.
  simpa [RestrictedBroydenRun.toGeneralQuasiNewtonMethod] using hGradPos

end RestrictedBroydenMethod

/-- Helper for Chapter05 Theorem 5.4.23: on the source ball, the normalized next-gradient
quotient is bounded by the residual quotient plus the quadratic Taylor remainder quotient. -/
theorem restrictedBroyden_nextGradientQuotient_le_residualQuotient_add_stepSq_onBall
    (f : Point n → ℝ) (D : Set (Point n))
    (h : HasRestrictedBroydenLocalSuperlinearAssumptions D f)
    (A : RestrictedBroydenMethod D f) (k : ℕ)
    (hxk : A k ∈ Metric.ball h.xStar h.ε)
    (hxk1 : A (k + 1) ∈ Metric.ball h.xStar h.ε) :
    ‖A.g (k + 1)‖ / ‖A.g k‖ ≤
      ‖RestrictedBroydenMethod.residual A k‖ / ‖A.g k‖ +
        (((max h.γ 0) / 2) * ‖RestrictedBroydenMethod.step A k‖ ^ (2 : ℕ)) / ‖A.g k‖ := by
  have hNextBound :
      ‖A.g (k + 1)‖ ≤
        ‖RestrictedBroydenMethod.residual A k‖ +
          ((max h.γ 0) / 2) * ‖RestrictedBroydenMethod.step A k‖ ^ (2 : ℕ) :=
    restrictedBroyden_nextGradientNorm_le_residualNorm_add_stepSq_onBall
      f D h A k hxk hxk1
  have hgnorm_pos : 0 < ‖A.g k‖ := norm_pos_iff.mpr (A.gradient_ne k)
  have hDiv :=
    div_le_div_of_nonneg_right hNextBound hgnorm_pos.le
  -- Divide the on-ball next-gradient estimate by the positive current gradient norm.
  simpa [add_div] using hDiv

/-- Helper for Chapter05 Theorem 5.4.23: on the source ball, the normalized residual quotient is
bounded by the normalized next-gradient quotient plus the same quadratic Taylor remainder
quotient. This is the residual-side companion to the previous next-gradient bound, stated on the
exact quotient surface used later in the bad-tail contradiction. -/
theorem restrictedBroyden_residualQuotient_le_nextGradientQuotient_add_stepSq_onBall
    (f : Point n → ℝ) (D : Set (Point n))
    (h : HasRestrictedBroydenLocalSuperlinearAssumptions D f)
    (A : RestrictedBroydenMethod D f) (k : ℕ)
    (hxk : A k ∈ Metric.ball h.xStar h.ε)
    (hxk1 : A (k + 1) ∈ Metric.ball h.xStar h.ε) :
    ‖RestrictedBroydenMethod.residual A k‖ / ‖A.g k‖ ≤
      ‖A.g (k + 1)‖ / ‖A.g k‖ +
        (((max h.γ 0) / 2) * ‖RestrictedBroydenMethod.step A k‖ ^ (2 : ℕ)) / ‖A.g k‖ := by
  -- Rewrite the forcing owner back to the explicit residual quotient once, so later proofs do
  -- not keep reopening the `if A.g k = 0` surface.
  simpa [RestrictedBroydenMethod.forcing, if_neg (A.gradient_ne k)] using
    restrictedBroyden_forcing_le_nextGradientQuotient_add_stepSq_onBall
      f
      D
      h
      A
      k
      hxk
      hxk1

/-- Helper for Chapter05 Theorem 5.4.23: on the source ball, the normalized next-gradient
quotient and the normalized residual quotient differ by at most the quadratic Taylor remainder
quotient. This packages the two one-sided quotient estimates into the stable absolute-difference
surface needed when later normalizing the bad-tail majorant. -/
theorem restrictedBroyden_abs_nextGradientQuotient_sub_residualQuotient_le_stepSq_onBall
    (f : Point n → ℝ) (D : Set (Point n))
    (h : HasRestrictedBroydenLocalSuperlinearAssumptions D f)
    (A : RestrictedBroydenMethod D f) (k : ℕ)
    (hxk : A k ∈ Metric.ball h.xStar h.ε)
    (hxk1 : A (k + 1) ∈ Metric.ball h.xStar h.ε) :
    |‖A.g (k + 1)‖ / ‖A.g k‖ - ‖RestrictedBroydenMethod.residual A k‖ / ‖A.g k‖| ≤
      (((max h.γ 0) / 2) * ‖RestrictedBroydenMethod.step A k‖ ^ (2 : ℕ)) / ‖A.g k‖ := by
  have hNextLe :
      ‖A.g (k + 1)‖ / ‖A.g k‖ ≤
        ‖RestrictedBroydenMethod.residual A k‖ / ‖A.g k‖ +
          (((max h.γ 0) / 2) * ‖RestrictedBroydenMethod.step A k‖ ^ (2 : ℕ)) / ‖A.g k‖ :=
    restrictedBroyden_nextGradientQuotient_le_residualQuotient_add_stepSq_onBall
      f
      D
      h
      A
      k
      hxk
      hxk1
  have hResidualLe :
      ‖RestrictedBroydenMethod.residual A k‖ / ‖A.g k‖ ≤
        ‖A.g (k + 1)‖ / ‖A.g k‖ +
          (((max h.γ 0) / 2) * ‖RestrictedBroydenMethod.step A k‖ ^ (2 : ℕ)) / ‖A.g k‖ :=
    restrictedBroyden_residualQuotient_le_nextGradientQuotient_add_stepSq_onBall
      f
      D
      h
      A
      k
      hxk
      hxk1
  -- The two companion quotient bounds are exactly the two inequalities needed for
  -- `|a - b| ≤ c`.
  rw [abs_sub_le_iff]
  constructor
  · simpa [add_comm, add_left_comm, add_assoc] using hNextLe
  · simpa [add_comm, add_left_comm, add_assoc] using hResidualLe

/-- Helper for Chapter05 Theorem 5.4.23: on a bad tail, vanishing recorded gradient differences
already force the quadratic step numerator `‖s_{s i}‖²` to tend to `0`. This closes the purely
numerator-side part of the second-half argument before dividing by `‖A.g (s i)‖`. -/
lemma badTailStepSqNumeratorTendstoZeroLocal
    (f : Point n → ℝ) (D : Set (Point n))
    (h : HasRestrictedBroydenLocalSuperlinearAssumptions D f)
    (A : RestrictedBroydenMethod D f)
    {s : ℕ → ℕ}
    (hDiffZero : Tendsto (fun i ↦ A.g (s i + 1) - A.g (s i)) atTop (nhds 0)) :
    Tendsto
      (fun i ↦ ‖RestrictedBroydenMethod.step A (s i)‖ ^ (2 : ℕ))
      atTop
      (nhds 0) := by
  have hMajor :
      ∀ᶠ i in atTop,
        ‖RestrictedBroydenMethod.step A (s i)‖ ≤
          (1 / h.m) * ‖A.g (s i + 1) - A.g (s i)‖ := by
    filter_upwards [] with i
    -- Reuse the exact numerator-only step-vs-gradient-difference estimate at the bad stage `s i`.
    exact restrictedBroyden_stepNorm_le_invMul_gradientDiffLocal f D h A (s i)
  have hDiffNormZero :
      Tendsto (fun i ↦ ‖A.g (s i + 1) - A.g (s i)‖) atTop (nhds 0) := by
    -- Norm continuity transports the bad-tail gradient-difference limit to a scalar one.
    simpa using hDiffZero.norm
  have hStepNormZero :
      Tendsto (fun i ↦ ‖RestrictedBroydenMethod.step A (s i)‖) atTop (nhds 0) := by
    have hMajorZero :
        Tendsto (fun i ↦ (1 / h.m) * ‖A.g (s i + 1) - A.g (s i)‖) atTop (nhds 0) := by
      -- Fixed scalar multiples preserve the same bad-tail scalar limit.
      simpa [mul_comm] using
        ((tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ 1 / h.m) atTop (nhds (1 / h.m))).mul
          hDiffNormZero)
    exact squeeze_zero'
      (Eventually.of_forall fun i ↦ norm_nonneg _)
      hMajor
      hMajorZero
  -- Squaring preserves the bad-tail step-norm limit because multiplication is continuous at `0`.
  simpa [pow_two] using hStepNormZero.mul hStepNormZero

/-- Helper for Chapter05 Theorem 5.4.23: if both the current and shifted recorded gradient norms
vanish on a bad tail, then the realized step norms vanish as well. This isolates the
denominator-free step decay before the remaining quotient normalization. -/
lemma badTailStepNormTendstoZeroLocal
    (f : Point n → ℝ) (D : Set (Point n))
    (h : HasRestrictedBroydenLocalSuperlinearAssumptions D f)
    (A : RestrictedBroydenMethod D f)
    {s : ℕ → ℕ}
    (hShiftGradZero : Tendsto (fun i ↦ ‖A.g (s i + 1)‖) atTop (nhds 0))
    (hCurrentGradZero : Tendsto (fun i ↦ ‖A.g (s i)‖) atTop (nhds 0)) :
    Tendsto
      (fun i ↦ ‖RestrictedBroydenMethod.step A (s i)‖)
      atTop
      (nhds 0) := by
  have hMajor :
      ∀ᶠ i in atTop,
        ‖RestrictedBroydenMethod.step A (s i)‖ ≤
          (1 / h.m) * (‖A.g (s i + 1)‖ + ‖A.g (s i)‖) := by
    filter_upwards [] with i
    -- Reuse the exact step-versus-neighboring-gradients transport on each bad-tail stage.
    exact
      restrictedBroyden_stepNorm_le_invMul_nextGradient_add_currentGradientLocal
        f D h A (s i)
  have hGradSumZero :
      Tendsto
        (fun i ↦ ‖A.g (s i + 1)‖ + ‖A.g (s i)‖)
        atTop
        (nhds 0) := by
    -- The neighboring gradient norms already vanish separately on the same tail.
    simpa using hShiftGradZero.add hCurrentGradZero
  have hMajorZero :
      Tendsto
        (fun i ↦ (1 / h.m) * (‖A.g (s i + 1)‖ + ‖A.g (s i)‖))
        atTop
        (nhds 0) := by
    -- Fixed scalar multiples preserve the same scalar tail limit.
    simpa [mul_comm] using
      ((tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ 1 / h.m) atTop (nhds (1 / h.m))).mul
        hGradSumZero)
  -- Squeeze the step norms between `0` and the vanishing neighboring-gradient majorant.
  exact
    squeeze_zero'
      (Eventually.of_forall fun i ↦ norm_nonneg _)
      hMajor
      hMajorZero

/-- Helper for Chapter05 Theorem 5.4.23: once the residual quotient and the quadratic step
remainder quotient both vanish on a fixed bad tail, the exact `hQuotUpper` majorant vanishes as
well. This keeps the second-half blocker concentrated in the two genuine component asymptotics
instead of the final sum normalization. -/
lemma badTailUpperMajorantTendstoZero_of_componentLimitsLocal
    (f : Point n → ℝ) (D : Set (Point n))
    (h : HasRestrictedBroydenLocalSuperlinearAssumptions D f)
    (A : RestrictedBroydenMethod D f)
    {s : ℕ → ℕ}
    (hResidualQuotZero :
      Tendsto
        (fun i ↦ ‖RestrictedBroydenMethod.residual A (s i)‖ / ‖A.g (s i)‖)
        atTop
        (nhds 0))
    (hStepSqQuotZero :
      Tendsto
        (fun i ↦
          (((max h.γ 0) / 2) * ‖RestrictedBroydenMethod.step A (s i)‖ ^ (2 : ℕ)) /
            ‖A.g (s i)‖)
        atTop
        (nhds 0)) :
    Tendsto
      (fun i ↦
        ‖RestrictedBroydenMethod.residual A (s i)‖ / ‖A.g (s i)‖ +
          (((max h.γ 0) / 2) * ‖RestrictedBroydenMethod.step A (s i)‖ ^ (2 : ℕ)) /
            ‖A.g (s i)‖)
      atTop
      (nhds 0) := by
  -- Keep the exact sum surface stable and let `Tendsto.add` assemble the two real asymptotics.
  simpa using hResidualQuotZero.add hStepSqQuotZero

/-- Helper for Chapter05 Theorem 5.4.23: if the pure next-gradient quotient and the quadratic
step quotient both vanish on the bad tail, then the residual quotient also vanishes by the exact
on-ball residual comparison. This isolates the remaining second-half blocker to producing one
noncircular next-gradient or residual quotient limit, not to the final sum adapter. -/
lemma badTailResidualQuotientTendstoZero_of_nextGradientAndStepSqLocal
    (f : Point n → ℝ) (D : Set (Point n))
    (h : HasRestrictedBroydenLocalSuperlinearAssumptions D f)
    (A : RestrictedBroydenMethod D f)
    {s : ℕ → ℕ}
    (hBallPair :
      ∀ᶠ i in atTop,
        A (s i) ∈ Metric.ball h.xStar h.ε ∧
          A (s i + 1) ∈ Metric.ball h.xStar h.ε)
    (hNextQuotZero :
      Tendsto (fun i ↦ ‖A.g (s i + 1)‖ / ‖A.g (s i)‖) atTop (nhds 0))
    (hStepSqQuotZero :
      Tendsto
        (fun i ↦
          (((max h.γ 0) / 2) * ‖RestrictedBroydenMethod.step A (s i)‖ ^ (2 : ℕ)) /
            ‖A.g (s i)‖)
        atTop
        (nhds 0)) :
    Tendsto
      (fun i ↦ ‖RestrictedBroydenMethod.residual A (s i)‖ / ‖A.g (s i)‖)
      atTop
      (nhds 0) := by
  have hResidualNonneg :
      ∀ᶠ i in atTop, 0 ≤ ‖RestrictedBroydenMethod.residual A (s i)‖ / ‖A.g (s i)‖ := by
    filter_upwards [] with i
    exact div_nonneg (norm_nonneg _) (norm_nonneg _)
  have hResidualUpper :
      ∀ᶠ i in atTop,
        ‖RestrictedBroydenMethod.residual A (s i)‖ / ‖A.g (s i)‖ ≤
          ‖A.g (s i + 1)‖ / ‖A.g (s i)‖ +
            (((max h.γ 0) / 2) * ‖RestrictedBroydenMethod.step A (s i)‖ ^ (2 : ℕ)) /
              ‖A.g (s i)‖ := by
    filter_upwards [hBallPair] with i hi
    -- Apply the exact residual-side quotient comparison on the same localized bad-tail stages.
    exact
      restrictedBroyden_residualQuotient_le_nextGradientQuotient_add_stepSq_onBall
        f
        D
        h
        A
        (s i)
        hi.1
        hi.2
  have hUpperZero :
      Tendsto
        (fun i ↦
          ‖A.g (s i + 1)‖ / ‖A.g (s i)‖ +
            (((max h.γ 0) / 2) * ‖RestrictedBroydenMethod.step A (s i)‖ ^ (2 : ℕ)) /
              ‖A.g (s i)‖)
        atTop
        (nhds 0) := by
    -- The residual comparison closes once the two explicit quotient terms vanish separately.
    simpa using hNextQuotZero.add hStepSqQuotZero
  exact squeeze_zero' hResidualNonneg hResidualUpper hUpperZero

/-- Helper for Chapter05 Theorem 5.4.23: once the residual quotient and the quadratic step
remainder quotient both vanish on a fixed bad tail, the pure next-gradient quotient already tends
to `0` by the on-ball comparison theorem. This isolates the final squeeze from the still-missing
component asymptotics. -/
lemma badTailNextGradientQuotientTendstoZero_of_componentLimitsLocal
    (f : Point n → ℝ) (D : Set (Point n))
    (h : HasRestrictedBroydenLocalSuperlinearAssumptions D f)
    (A : RestrictedBroydenMethod D f)
    {s : ℕ → ℕ}
    (hBallPair :
      ∀ᶠ i in atTop,
        A (s i) ∈ Metric.ball h.xStar h.ε ∧
          A (s i + 1) ∈ Metric.ball h.xStar h.ε)
    (hResidualQuotZero :
      Tendsto
        (fun i ↦ ‖RestrictedBroydenMethod.residual A (s i)‖ / ‖A.g (s i)‖)
        atTop
        (nhds 0))
    (hStepSqQuotZero :
      Tendsto
        (fun i ↦
          (((max h.γ 0) / 2) * ‖RestrictedBroydenMethod.step A (s i)‖ ^ (2 : ℕ)) /
            ‖A.g (s i)‖)
        atTop
        (nhds 0)) :
    Tendsto (fun i ↦ ‖A.g (s i + 1)‖ / ‖A.g (s i)‖) atTop (nhds 0) := by
  have hQuotNonneg :
      ∀ᶠ i in atTop, 0 ≤ ‖A.g (s i + 1)‖ / ‖A.g (s i)‖ := by
    filter_upwards [] with i
    exact div_nonneg (norm_nonneg _) (norm_nonneg _)
  have hQuotUpper :
      ∀ᶠ i in atTop,
        ‖A.g (s i + 1)‖ / ‖A.g (s i)‖ ≤
          ‖RestrictedBroydenMethod.residual A (s i)‖ / ‖A.g (s i)‖ +
            (((max h.γ 0) / 2) * ‖RestrictedBroydenMethod.step A (s i)‖ ^ (2 : ℕ)) /
              ‖A.g (s i)‖ := by
    filter_upwards [hBallPair] with i hi
    -- Apply the exact on-ball quotient comparison on the same bad-tail stages.
    exact
      restrictedBroyden_nextGradientQuotient_le_residualQuotient_add_stepSq_onBall
        f
        D
        h
        A
        (s i)
        hi.1
        hi.2
  have hUpperZero :
      Tendsto
        (fun i ↦
          ‖RestrictedBroydenMethod.residual A (s i)‖ / ‖A.g (s i)‖ +
            (((max h.γ 0) / 2) * ‖RestrictedBroydenMethod.step A (s i)‖ ^ (2 : ℕ)) /
              ‖A.g (s i)‖)
        atTop
        (nhds 0) :=
    badTailUpperMajorantTendstoZero_of_componentLimitsLocal
      f D h A hResidualQuotZero hStepSqQuotZero
  -- Squeeze the quotient between `0` and the vanishing explicit majorant.
  exact squeeze_zero' hQuotNonneg hQuotUpper hUpperZero

end Chapter05Theorem5423
