/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import ReasLib.Optimization.QuasiNewton.BFGSDirectional
import SunYuanOptimizationTheoryMethods.Chapter03.Theorem_3_2_2
import SunYuanOptimizationTheoryMethods.Chapter02.Theorem_2_2_3
import SunYuanOptimizationTheoryMethods.Chapter05.Assumption_5_4_2
import SunYuanOptimizationTheoryMethods.Chapter05.BFGSMethod
import SunYuanOptimizationTheoryMethods.Chapter05.Definition_5_1_extra_4
import SunYuanOptimizationTheoryMethods.Chapter05.Definition_5_2_extra_1
import SunYuanOptimizationTheoryMethods.Chapter05.Theorem_5_4_6
import SunYuanOptimizationTheoryMethods.Chapter05.Theorem_5_4_22.Run
import SunYuanOptimizationTheoryMethods.Chapter05.Theorem_5_4_3
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.Order
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Topology.Algebra.InfiniteSum.Basic

noncomputable section

open Filter
open scoped Matrix.Norms.L2Operator
open scoped MatrixOrder
open scoped Topology

section Chapter05Theorem5416

variable {n : ℕ}

local notation "Point" => EuclideanSpace ℝ (Fin n)

namespace SunYuanBFGS

-- Domain sampling:
-- * `HasQuasiNewtonStrongLocalMinimizerAssumptions D f` is the Chapter 5 owner for the local
--   Hessian-side regularity and strong-local-minimizer assumptions used throughout Section 5.4.
-- * `GeneralQuasiNewtonMethod` is the Chapter 5 owner for quasi-Newton trajectory data.
-- * `A.IsFullStepBFGSOn D` records the full-step inverse-BFGS update with positive-definite
--   inverse matrices on the ambient domain `D`.
-- * The rate proof does not require exact line minimization.
-- * `HasSuperlinearConvergenceTo` is the canonical Chapter 3 owner for the
--   superlinear rate predicate.

/-- Helper for Chapter05 Theorem 5.4.16: once a quasi-Newton iterate hits the limit point
`h.xStar`, the BFGS frozen-tail rule keeps the next iterate equal to `h.xStar`. -/
theorem bfgs_next_eq_xStar_of_eq_xStar
    (D : Set Point)
    (f : Point → ℝ)
    (h : HasQuasiNewtonStrongLocalMinimizerAssumptions D f)
    (A : GeneralQuasiNewtonMethod f)
    (hBFGS : A.IsFullStepBFGSOn D)
    (k : ℕ)
    (hxk : A k = h.xStar) :
    A (k + 1) = h.xStar := by
  -- At the minimizer, the owner-level gradient vanishes, so the run is in the terminated branch.
  have hgk : A.g k = 0 := by
    simpa [hxk, h.gradient_eq_zero] using (A.gradient_eq k).symm
  have hTerm : A.terminatedAt k := by
    rw [GeneralQuasiNewtonMethod.terminatedAt, hBFGS.epsilon_eq_zero, hgk]
    simp
  -- The BFGS frozen-tail convention then forces the next iterate to stay fixed.
  simpa [hxk] using A.x_eq_succ_of_terminatedAt hTerm

/-- Helper for Chapter05 Theorem 5.4.16: once a full-step BFGS run hits `h.xStar`, every later
iterate stays equal to `h.xStar`. -/
theorem bfgs_tail_eq_xStar_of_hit_xStar
    (D : Set Point)
    (f : Point → ℝ)
    (h : HasQuasiNewtonStrongLocalMinimizerAssumptions D f)
    (A : GeneralQuasiNewtonMethod f)
    (hBFGS : A.IsFullStepBFGSOn D)
    {k0 : ℕ}
    (hk0 : A k0 = h.xStar) :
    ∀ m : ℕ, A (k0 + m) = h.xStar := by
  intro m
  induction m with
  | zero =>
      simpa using hk0
  | succ m hm =>
      -- Each exact hit of `h.xStar` triggers the frozen-tail update at the next stage.
      have hnext :
          A ((k0 + m) + 1) = h.xStar :=
        bfgs_next_eq_xStar_of_eq_xStar D f h A hBFGS (k0 + m) hm
      simpa [Nat.add_assoc] using hnext

/-- Helper for Chapter05 Theorem 5.4.16: if a full-step BFGS run ever reaches `h.xStar`, then
the tail quotient `‖A.g (k + 1)‖ / ‖A (k + 1) - A k‖` is eventually zero and hence tends to
`0`. -/
theorem nextGradientRatio_tendstoZero_of_hit_xStar
    (D : Set Point)
    (f : Point → ℝ)
    (h : HasQuasiNewtonStrongLocalMinimizerAssumptions D f)
    (A : GeneralQuasiNewtonMethod f)
    (hBFGS : A.IsFullStepBFGSOn D)
    {k0 : ℕ}
    (hk0 : A k0 = h.xStar) :
    Tendsto (fun k ↦ ‖A.g (k + 1)‖ / ‖A (k + 1) - A k‖) atTop (nhds 0) := by
  have hTailEq :
      ∀ m : ℕ, A (k0 + m) = h.xStar :=
    bfgs_tail_eq_xStar_of_hit_xStar D f h A hBFGS hk0
  have hEventuallyZero :
      ∀ᶠ k in atTop, ‖A.g (k + 1)‖ / ‖A (k + 1) - A k‖ = 0 := by
    refine Filter.eventually_atTop.2 ?_
    refine ⟨k0, ?_⟩
    intro k hk
    rcases Nat.exists_eq_add_of_le hk with ⟨m, rfl⟩
    have hm : A (k0 + m) = h.xStar := hTailEq m
    have hmSucc : A (k0 + m + 1) = h.xStar := by
      simpa [Nat.add_assoc] using hTailEq (m + 1)
    have hGradSucc : A.g (k0 + m + 1) = 0 := by
      simpa [hmSucc, h.gradient_eq_zero] using (A.gradient_eq (k0 + m + 1)).symm
    -- On the constant tail, both the step and the next gradient vanish definitionally.
    simp [hm, hmSucc, hGradSucc]
  have hEventuallyEq :
      (fun k ↦ ‖A.g (k + 1)‖ / ‖A (k + 1) - A k‖) =ᶠ[atTop] fun _ : ℕ ↦ 0 := by
    filter_upwards [hEventuallyZero] with k hk
    simpa using hk
  simpa using tendsto_const_nhds.congr' hEventuallyEq.symm

/-- Helper for Chapter05 Theorem 5.4.16: if a quasi-Newton run converges to `h.xStar` but never
hits `h.xStar`, then no stage can satisfy the stopping test. -/
theorem noHit_forces_not_terminated
    (D : Set Point)
    (f : Point → ℝ)
    (h : HasQuasiNewtonStrongLocalMinimizerAssumptions D f)
    (A : GeneralQuasiNewtonMethod f)
    (h_tendsto : Tendsto A atTop (nhds h.xStar))
    (hNoHit : ¬ ∃ k0 : ℕ, A k0 = h.xStar) :
    ∀ k : ℕ, ¬ A.terminatedAt k := by
  intro k hTerm
  have hTailConst : ∀ m : ℕ, A (k + m) = A k := by
    intro m
    exact A.x_eq_of_terminatedAt hTerm (Nat.le_add_right k m)
  have hTailTendsto : Tendsto (fun m : ℕ ↦ A (k + m)) atTop (nhds h.xStar) := by
    -- Shift the convergent run to the tail that starts at the terminating stage.
    simpa [Nat.add_comm] using (tendsto_add_atTop_iff_nat k).2 h_tendsto
  have hConstTendsto : Tendsto (fun _ : ℕ ↦ A k) atTop (nhds h.xStar) := by
    -- The frozen-tail rule makes the shifted tail literally constant.
    exact Tendsto.congr' (Filter.Eventually.of_forall hTailConst) hTailTendsto
  have hxk : h.xStar = A k := tendsto_nhds_unique hConstTendsto tendsto_const_nhds
  exact hNoHit ⟨k, hxk.symm⟩

/-- Helper for Chapter05 Theorem 5.4.16: on the no-hit branch, every stage is nonterminal, so
the exact-line-search and full-step BFGS formulas are available without further case splits. -/
theorem noHit_forces_notStopped
    (D : Set Point)
    (f : Point → ℝ)
    (h : HasQuasiNewtonStrongLocalMinimizerAssumptions D f)
    (A : GeneralQuasiNewtonMethod f)
    (h_tendsto : Tendsto A atTop (nhds h.xStar))
    (hNoHit : ¬ ∃ k0 : ℕ, A k0 = h.xStar) :
    ∀ k : ℕ, A.ε < ‖A.g k‖ := by
  intro k
  have hNotTerm : ¬ A.terminatedAt k :=
    noHit_forces_not_terminated D f h A h_tendsto hNoHit k
  -- Rewrite the stopping predicate once so the branch uses the nonterminal inequality directly.
  exact lt_of_not_ge (by simpa [GeneralQuasiNewtonMethod.terminatedAt] using hNotTerm)

/-- Helper for Chapter05 Theorem 5.4.16: a `Q`-superlinear sequence is superlinear in the
Chapter 3 little-`o` sense provided any exact hit on the limit point stays fixed at the next
step. -/
theorem hasSuperlinearConvergenceTo_of_hasQSuperlinearConvergenceTo_and_step_stable
    {x : ℕ → Point}
    {xStar : Point}
    (hQ : HasQSuperlinearConvergenceTo x xStar)
    (hStable : ∀ k : ℕ, x k = xStar → x (k + 1) = xStar) :
    HasSuperlinearConvergenceTo x xStar := by
  refine ⟨hQ.tendsto, ?_⟩
  refine Asymptotics.IsLittleO.of_bound ?_
  intro c hc
  have hRatio :
      ∀ᶠ k in atTop, qErrorRatio x xStar 1 k < c := by
    exact hQ.ratio_tendsto.eventually (Iio_mem_nhds hc)
  filter_upwards [hRatio] with k hk
  by_cases hxk : x k = xStar
  · -- If the denominator vanishes, the stability hypothesis also forces the numerator to vanish.
    have hxnext : x (k + 1) = xStar :=
      hStable k hxk
    have hzero :
        ‖x (k + 1) - xStar‖ ≤ c * ‖x k - xStar‖ := by
      simp [hxk, hxnext]
    simpa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)] using
      hzero
  · -- Otherwise the positive denominator lets us clear the quotient bound.
    have hnorm_pos : 0 < ‖x k - xStar‖ := by
      exact norm_pos_iff.mpr (sub_ne_zero.mpr hxk)
    have hratio_le :
        ‖x (k + 1) - xStar‖ / ‖x k - xStar‖ < c := by
      simpa [qErrorRatio_apply] using hk
    have hbound :
        ‖x (k + 1) - xStar‖ < c * ‖x k - xStar‖ := by
      exact (div_lt_iff₀ hnorm_pos).mp hratio_le
    have hbound_le :
        ‖x (k + 1) - xStar‖ ≤ c * ‖x k - xStar‖ :=
      le_of_lt hbound
    simpa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)] using
      hbound_le

/-- Helper for Chapter05 Theorem 5.4.16: the inverse-form full-step BFGS data give the
unconditional Hessian-side step relation needed by the Chapter 5 secant-ratio theorem. -/
theorem bfgs_hessianUpdate_eq
    (D : Set Point)
    (f : Point → ℝ)
    (A : GeneralQuasiNewtonMethod f)
    (hBFGS : A.IsFullStepBFGSOn D) :
    ∀ k : ℕ,
      A (k + 1) = A k - Matrix.toEuclideanLin ((A.hessian k)⁻¹) (gradient f (A k)) := by
  intro k
  by_cases hNotStopped : A.ε < ‖A.g k‖
  · -- On nonterminal stages, the stored full-step inverse-BFGS rule is exactly the target update.
    have hMatrixPosDef : (A.matrix k).PosDef := hBFGS.matrices_posDef k
    let _ := hMatrixPosDef.isUnit.invertible
    simpa [GeneralQuasiNewtonMethod.hessian, A.gradient_eq k] using hBFGS.full_step k hNotStopped
  · -- On terminated stages, the gradient vanishes and the frozen-tail step is zero.
    have hTerm : A.terminatedAt k := by
      simpa [GeneralQuasiNewtonMethod.terminatedAt] using not_lt.mp hNotStopped
    have hstep : A (k + 1) = A k := A.x_eq_succ_of_terminatedAt hTerm
    have hnorm_le_zero : ‖A.g k‖ ≤ 0 := by
      simpa [GeneralQuasiNewtonMethod.terminatedAt, hBFGS.epsilon_eq_zero] using hTerm
    have hgk : A.g k = 0 := by
      have hnorm_zero : ‖A.g k‖ = 0 := by
        exact le_antisymm hnorm_le_zero (norm_nonneg _)
      exact norm_eq_zero.mp hnorm_zero
    simpa [GeneralQuasiNewtonMethod.hessian, A.gradient_eq k, hgk] using hstep

/-- Helper for Chapter05 Theorem 5.4.16: the BFGS Hessian-side matrices are positive definite,
so Theorem 5.4.6 applies directly to `A.hessian`. -/
theorem bfgs_hessianPosDef
    (D : Set Point)
    (f : Point → ℝ)
    (A : GeneralQuasiNewtonMethod f)
    (hBFGS : A.IsFullStepBFGSOn D) :
    ∀ k : ℕ, (A.hessian k).PosDef := by
  intro k
  simpa [GeneralQuasiNewtonMethod.hessian] using (hBFGS.matrices_posDef k).inv

/-- Helper for Chapter05 Theorem 5.4.16: once the Hessian-side secant-error ratio tends to
`0`, the earlier Chapter 5 Hessian-side characterization yields `Q`-superlinear convergence. -/
theorem bfgs_qSuperlinear_of_hessianSecantError_tendsto_zero
    (D : Set Point)
    (f : Point → ℝ)
    (h : HasQuasiNewtonStrongLocalMinimizerAssumptions D f)
    (A : GeneralQuasiNewtonMethod f)
    (hBFGS : A.IsFullStepBFGSOn D)
    (h_tendsto : Tendsto A atTop (nhds h.xStar))
    (hSecant :
      Tendsto (quasiNewtonHessianSecantErrorRatio f h.xStar A.hessian A) atTop (nhds 0)) :
    HasQSuperlinearConvergenceTo A h.xStar := by
  -- Theorem 5.4.6 is already the canonical Hessian-side secant-ratio characterization.
  exact
    (quasiNewton_superlinear_iff_hessianSecantErrorRatio_tendsto_zero
      f h A.hessian A (bfgs_hessianPosDef D f A hBFGS)
      (bfgs_hessianUpdate_eq D f A hBFGS) h_tendsto).2 hSecant

/-- Helper for Chapter05 Theorem 5.4.16: exact line search along the recorded direction `A.d k`
can be reparameterized as exact line search along the realized step `A (k + 1) - A k`, with
accepted step length `1`. -/
theorem exactLineSearch_onRealizedStep
    (f : Point → ℝ)
    (A : GeneralQuasiNewtonMethod f)
    (h_lineSearch : A.HasExactLineSearchOnNonnegativeRay)
    (k : ℕ) :
    IsExactLineSearchStepOnNonnegativeRay f (A k) (A (k + 1) - A k) 1 := by
  by_cases hTerm : A.terminatedAt k
  · rw [isExactLineSearchStepOnNonnegativeRay_iff]
    constructor
    · norm_num
    -- After termination the iterate is frozen, so the realized-step line-search profile is
    -- constant and `1` is automatically an exact minimizer.
    intro α hα
    have hx : A (k + 1) = A k := A.x_eq_succ_of_terminatedAt hTerm
    simp [hx, LineSearch.profile_apply]
  · have hNotStopped : A.ε < ‖A.g k‖ := lt_of_not_ge hTerm
    have hα_pos : 0 < A.α k := (A.stepSpec hNotStopped).2.1
    have hStep :
        A (k + 1) - A k = A.α k • A.d k := by
      have hUpdate : A (k + 1) = A k + A.α k • A.d k := (A.stepSpec hNotStopped).2.2.1
      -- Rewrite the realized displacement through the accepted step update once.
      calc
        A (k + 1) - A k = (A k + A.α k • A.d k) - A k := by rw [hUpdate]
        _ = A.α k • A.d k := by abel
    rw [isExactLineSearchStepOnNonnegativeRay_iff]
    constructor
    · norm_num
    -- Positive rescaling identifies the source exact minimizer `A.α k` with the unit-step point
    -- on the realized displacement profile.
    intro α hα
    have hOpt :
        LineSearch.profile f (A k) (A.d k) (A.α k) ≤
          LineSearch.profile f (A k) (A.d k) (A.α k * α) := by
      exact (isMinOn_iff.mp (h_lineSearch.isMinOn k)) _ (mul_nonneg hα_pos.le hα)
    simpa [hStep, LineSearch.profile_apply, one_smul, smul_smul, mul_assoc, mul_left_comm,
      mul_comm] using hOpt

/-- Helper for Chapter05 Theorem 5.4.16: exact line search makes the next gradient orthogonal
to the realized step `A (k + 1) - A k`. -/
theorem exactLineSearch_stepOrthogonal
    (f : Point → ℝ)
    (A : GeneralQuasiNewtonMethod f)
    (h_lineSearch : A.HasExactLineSearchOnNonnegativeRay)
    (k : ℕ) :
    dotProduct (A.g (k + 1)) (A (k + 1) - A k) = 0 := by
  have hDerivZero :
      deriv (LineSearch.profile f (A k) (A (k + 1) - A k)) 1 = 0 := by
    have hRealized :
        IsExactLineSearchStepOnNonnegativeRay f (A k) (A (k + 1) - A k) 1 :=
      exactLineSearch_onRealizedStep f A h_lineSearch k
    have hLocalMin :
        IsLocalMin (LineSearch.profile f (A k) (A (k + 1) - A k)) 1 :=
      hRealized.isMinOn.isLocalMin (Ici_mem_nhds (by norm_num : (0 : ℝ) < 1))
    -- The realized step length `1` lies in the interior of the nonnegative ray.
    exact hLocalMin.deriv_eq_zero
  have hGradAt :
      HasGradientAt f (A.g (k + 1)) (A k + (1 : ℝ) • (A (k + 1) - A k)) := by
    -- Rewrite the trace point of the realized-step profile as the next iterate.
    simpa [one_smul, sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using
      A.hasGradientAt (k + 1)
  have hDeriv :
      deriv (LineSearch.profile f (A k) (A (k + 1) - A k)) 1 =
        dotProduct (A.g (k + 1)) (A (k + 1) - A k) := by
    -- The scalar profile derivative is the gradient pairing with the realized displacement.
    simpa [PiLp.inner_apply, dotProduct, mul_comm] using
      hGradAt.deriv_lineSearchObjective_apply
        (x := A k) (d := A (k + 1) - A k) (t := (1 : ℝ))
  rw [hDeriv] at hDerivZero
  exact hDerivZero

/-- Helper for Chapter05 Theorem 5.4.16: at a nonterminal stage, exact line search forces the
next gradient to be orthogonal to the recorded search direction `A.d k`. -/
theorem exactLineSearch_nextGradient_orthogonalToDirection
    (f : Point → ℝ)
    (A : GeneralQuasiNewtonMethod f)
    (h_lineSearch : A.HasExactLineSearchOnNonnegativeRay)
    {k : ℕ}
    (hNotStopped : A.ε < ‖A.g k‖) :
    dotProduct (A.g (k + 1)) (A.d k) = 0 := by
  have hStep :
      A (k + 1) - A k = A.α k • A.d k := by
    -- On the nonterminal branch, the realized step is the accepted step size times `A.d k`.
    calc
      A (k + 1) - A k = (A k + A.α k • A.d k) - A k := by rw [(A.stepSpec hNotStopped).2.2.1]
      _ = A.α k • A.d k := by abel
  have hOrth :
      dotProduct (A.g (k + 1)) (A (k + 1) - A k) = 0 :=
    exactLineSearch_stepOrthogonal f A h_lineSearch k
  have hRewrite :
      dotProduct (A.g (k + 1)) (A (k + 1) - A k) =
        dotProduct (A.g (k + 1)) (A.α k • A.d k) := by
    simpa using congrArg (fun v : Point ↦ dotProduct (A.g (k + 1)) v) hStep
  have hScaledRight :
      dotProduct (A.g (k + 1)) (A.d k) * A.α k = 0 := by
    have hOrth' := hOrth
    rw [hRewrite, dotProduct_smul] at hOrth'
    simpa [smul_eq_mul, mul_comm] using hOrth'
  have hα_pos : 0 < A.α k := (A.stepSpec hNotStopped).2.1
  nlinarith [hScaledRight]

/-- Helper for Chapter05 Theorem 5.4.16: exact line search rewrites the current directional
pairing as the negative secant curvature of the realized step. -/
theorem exactLineSearch_pair_eq_neg_secantCurvature
    (f : Point → ℝ)
    (A : GeneralQuasiNewtonMethod f)
    (h_lineSearch : A.HasExactLineSearchOnNonnegativeRay)
    {k : ℕ}
    (hNotStopped : A.ε < ‖A.g k‖) :
    A.α k * dotProduct (A.g k) (A.d k) =
      -dotProduct (A (k + 1) - A k) (A.g (k + 1) - A.g k) := by
  have hStep :
      A (k + 1) - A k = A.α k • A.d k := by
    -- Normalize the realized step to the accepted step-size scalar and the stored direction.
    calc
      A (k + 1) - A k = (A k + A.α k • A.d k) - A k := by rw [(A.stepSpec hNotStopped).2.2.1]
      _ = A.α k • A.d k := by abel
  have hOrth :
      dotProduct (A.g (k + 1)) (A.d k) = 0 :=
    exactLineSearch_nextGradient_orthogonalToDirection f A h_lineSearch hNotStopped
  -- Expand the secant curvature against `A.α k • A.d k` and cancel the orthogonal term.
  calc
    A.α k * dotProduct (A.g k) (A.d k)
        = -(A.α k * dotProduct (A.d k) (A.g (k + 1) - A.g k)) := by
            have hOrth' : dotProduct (A.d k) (A.g (k + 1)) = 0 := by
              simpa [dotProduct_comm] using hOrth
            calc
              A.α k * dotProduct (A.g k) (A.d k)
                  = A.α k * dotProduct (A.d k) (A.g k) := by rw [dotProduct_comm]
              _ = A.α k * dotProduct (A.d k) (A.g k) -
                    A.α k * dotProduct (A.d k) (A.g (k + 1)) := by
                      simp [hOrth']
              _ = A.α k * (dotProduct (A.d k) (A.g k) -
                    dotProduct (A.d k) (A.g (k + 1))) := by
                      ring
              _ = -(A.α k * (dotProduct (A.d k) (A.g (k + 1)) -
                    dotProduct (A.d k) (A.g k))) := by
                      ring
              _ = -(A.α k * dotProduct (A.d k) (A.g (k + 1) - A.g k)) := by
                    have hSub :
                        dotProduct (A.d k) (A.g (k + 1) - A.g k) =
                          dotProduct (A.d k) (A.g (k + 1)) - dotProduct (A.d k) (A.g k) := by
                      rw [dotProduct_sub]
                    rw [hSub]
    _ = -dotProduct (A.α k • A.d k) (A.g (k + 1) - A.g k) := by
          have hSmul :
              dotProduct (A.α k • A.d k) (A.g (k + 1) - A.g k) =
                A.α k * dotProduct (A.d k) (A.g (k + 1) - A.g k) := by
            simpa [smul_eq_mul] using
              (smul_dotProduct (A.α k) (A.d k) (A.g (k + 1) - A.g k))
          rw [hSmul]
    _ = -dotProduct (A (k + 1) - A k) (A.g (k + 1) - A.g k) := by rw [hStep]

/-- Helper for Chapter05 Theorem 5.4.16: if the quasi-Newton run has already terminated at
stage `k`, then the Hessian-side secant-error ratio at that stage is definitionally `0`. -/
theorem quasiNewtonHessianSecantErrorRatio_eq_zero_of_terminatedAt
    (f : Point → ℝ)
    (xStar : Point)
    (A : GeneralQuasiNewtonMethod f)
    (k : ℕ)
    (hTerm : A.terminatedAt k) :
    quasiNewtonHessianSecantErrorRatio f xStar A.hessian A k = 0 := by
  -- The terminated branch has zero realized step, so the numerator and denominator both reduce
  -- to the totalized zero-ratio spelling used by `quasiNewtonHessianSecantErrorRatio_apply`.
  have hx : A (k + 1) = A k := A.x_eq_succ_of_terminatedAt hTerm
  simp [quasiNewtonHessianSecantErrorRatio_apply, hx]

/-- Helper for Chapter05 Theorem 5.4.16: convergence to `h.xStar` puts two consecutive iterates
inside any fixed ball about `h.xStar` on a tail. -/
theorem Tendsto.eventually_mem_ball_and_succ_mem_ball
    {x : ℕ → Point} {xStar : Point} {ε : ℝ}
    (h_tendsto : Tendsto x atTop (nhds xStar))
    (hε : 0 < ε) :
    ∀ᶠ k in atTop, x k ∈ Metric.ball xStar ε ∧ x (k + 1) ∈ Metric.ball xStar ε := by
  have hxBall : ∀ᶠ k in atTop, x k ∈ Metric.ball xStar ε :=
    h_tendsto.eventually (Metric.ball_mem_nhds xStar hε)
  have hxSuccTendsto : Tendsto (fun k ↦ x (k + 1)) atTop (nhds xStar) := by
    -- Shift the convergent sequence once so the next iterate stays in the same ball on a tail.
    convert h_tendsto.comp (Filter.tendsto_add_atTop_nat 1) using 1
    ext k
    simp [Function.comp]
  have hxSuccBall : ∀ᶠ k in atTop, x (k + 1) ∈ Metric.ball xStar ε :=
    hxSuccTendsto.eventually (Metric.ball_mem_nhds xStar hε)
  -- Intersect the two tail events to control a full consecutive pair of iterates.
  filter_upwards [hxBall, hxSuccBall] with k hk hkSucc
  exact ⟨hk, hkSucc⟩

/-- Helper for Chapter05 Theorem 5.4.16: the totalized inverse of a norm cancels one power of
that norm. This keeps normalized secant estimates uniform even when the step is `0`. -/
lemma inv_norm_mul_sq (v : Point) :
    ‖v‖⁻¹ * ‖v‖ ^ (2 : ℕ) = ‖v‖ := by
  by_cases hv : ‖v‖ = 0
  · -- On the zero-step branch, the totalized inverse is `0`, so both sides vanish.
    simp [hv]
  · -- Away from `0`, one inverse factor cancels exactly.
    rw [pow_two]
    field_simp [hv]

/-- Helper for Chapter05 Theorem 5.4.16: a normalized step always has norm at most `1`. -/
lemma norm_inv_smul_le_one (v : Point) :
    ‖(‖v‖)⁻¹ • v‖ ≤ (1 : ℝ) := by
  by_cases hv : ‖v‖ = 0
  · -- The zero step stays zero under totalized normalization.
    simp [hv]
  · -- Otherwise the normalization has unit norm.
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
    have hcancel : ‖v‖⁻¹ * ‖v‖ = 1 := by
      field_simp [hv]
    rw [hcancel]

/-- Helper for Chapter05 Theorem 5.4.16: eventually the secant vector differs from the local
Hessian action by the quadratic Taylor remainder of `∇f`. -/
theorem eventually_secantRemainder_le_quadraticStepError
    (f : Point → ℝ)
    (G : Point → Matrix (Fin n) (Fin n) ℝ)
    (x : ℕ → Point)
    (s y : ℕ → Point)
    (xStar : Point)
    (h_hessian : HasLocalLipschitzHessianMatrixAt f G xStar)
    (h_s : ∀ k : ℕ, s k = x (k + 1) - x k)
    (h_y : ∀ k : ℕ, y k = gradient f (x (k + 1)) - gradient f (x k))
    (h_tendsto : Tendsto x atTop (nhds xStar)) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ γ : NNReal, ∀ᶠ k in atTop,
      ‖y k - Matrix.toEuclideanLin (G (x k)) (s k)‖ ≤ ((γ : ℝ) / 2) * ‖s k‖ ^ (2 : ℕ) := by
  rcases localGradientFDerivLipschitzData f G xStar h_hessian with
    ⟨ε, hε, γ, hDiff, hFDeriv, hLip⟩
  refine ⟨ε, hε, γ, ?_⟩
  -- Freeze a tail where two consecutive iterates stay inside the same Hessian-control ball.
  filter_upwards [Tendsto.eventually_mem_ball_and_succ_mem_ball h_tendsto hε] with k hk
  rcases hk with ⟨hxk, hxk1⟩
  have hsx : x k + s k = x (k + 1) := by
    rw [h_s k]
    abel
  have hTaylor :=
    quadraticRemainderBound_of_fderiv_lipschitzOn
      (Metric.ball xStar ε)
      (gradient f)
      (x k)
      (s k)
      γ
      Metric.isOpen_ball
      (convex_ball xStar ε)
      hxk
      hDiff
      hLip
      (by simpa [hsx] using hxk1)
  -- Rewrite the generic Taylor remainder into the secant spelling used throughout this file.
  simpa [h_y k, hsx, hFDeriv (x k) hxk, ← Matrix.coe_toEuclideanCLM_eq_toEuclideanLin] using
    hTaylor

/-- Helper for Chapter05 Theorem 5.4.16: on every fixed finite window, the secant defect against
the frozen Hessian `G xStar` is eventually uniformly small after normalization by `‖s k‖`. -/
theorem eventually_windowNormalizedSecantError_small
    (f : Point → ℝ)
    (G : Point → Matrix (Fin n) (Fin n) ℝ)
    (x : ℕ → Point)
    (s y : ℕ → Point)
    (xStar : Point)
    (h_hessian : HasLocalLipschitzHessianMatrixAt f G xStar)
    (h_s : ∀ k : ℕ, s k = x (k + 1) - x k)
    (h_y : ∀ k : ℕ, y k = gradient f (x (k + 1)) - gradient f (x k))
    (h_tendsto : Tendsto x atTop (nhds xStar))
    (m : ℕ) :
    ∀ δ > 0, ∀ᶠ k in atTop, ∀ i : Fin m,
      ‖((‖s (k + i)‖)⁻¹) •
          (y (k + i) - Matrix.toEuclideanLin (G xStar) (s (k + i)))‖ ≤ δ := by
  intro δ hδ
  rcases eventually_secantRemainder_le_quadraticStepError
      f G x s y xStar h_hessian h_s h_y h_tendsto with
    ⟨εDeriv, hεDeriv, γ, hTailError⟩
  rcases h_hessian with ⟨εLip, hεLip, _hDeriv, L, hL_nonneg, hLipschitz⟩
  let ρ : ℝ := min εDeriv <| min εLip (δ / (2 * ((γ : ℝ) + L + 1)))
  have hρ_pos : 0 < ρ := by
    dsimp [ρ]
    refine lt_min hεDeriv <| lt_min hεLip ?_
    positivity
  have hρ_le_lip : ρ ≤ εLip := by
    dsimp [ρ]
    exact le_trans (min_le_right _ _) (min_le_left _ _)
  have hρ_le_scale : ρ ≤ δ / (2 * ((γ : ℝ) + L + 1)) := by
    dsimp [ρ]
    exact le_trans (min_le_right _ _) (min_le_right _ _)
  have hTailBall := Tendsto.eventually_mem_ball_and_succ_mem_ball h_tendsto hρ_pos
  have hxStarLip : xStar ∈ Metric.ball xStar εLip := Metric.mem_ball_self hεLip
  have hSingle :
      ∀ᶠ k in atTop,
        ‖((‖s k‖)⁻¹) • (y k - Matrix.toEuclideanLin (G xStar) (s k))‖ ≤ δ := by
    -- Split the frozen-Hessian defect into the local Taylor remainder and the Hessian variation.
    filter_upwards [hTailBall, hTailError] with k hkBall hkErr
    rcases hkBall with ⟨hxkρ, hxk1ρ⟩
    have hxkLip : x k ∈ Metric.ball xStar εLip :=
      Metric.ball_subset_ball hρ_le_lip hxkρ
    have hstep_lt : ‖s k‖ < 2 * ρ := by
      have hxk_norm : ‖x k - xStar‖ < ρ := by
        simpa [Metric.mem_ball, dist_eq_norm] using hxkρ
      have hxk1_norm : ‖x (k + 1) - xStar‖ < ρ := by
        simpa [Metric.mem_ball, dist_eq_norm] using hxk1ρ
      calc
        ‖s k‖ = ‖x (k + 1) - x k‖ := by rw [h_s k]
        _ = ‖(x (k + 1) - xStar) - (x k - xStar)‖ := by abel_nf
        _ ≤ ‖x (k + 1) - xStar‖ + ‖x k - xStar‖ := norm_sub_le _ _
        _ < ρ + ρ := add_lt_add hxk1_norm hxk_norm
        _ = 2 * ρ := by ring
    have hRemainder :
        ‖((‖s k‖)⁻¹) • (y k - Matrix.toEuclideanLin (G (x k)) (s k))‖ ≤ δ / 2 := by
      calc
        ‖((‖s k‖)⁻¹) • (y k - Matrix.toEuclideanLin (G (x k)) (s k))‖
            = ‖s k‖⁻¹ * ‖y k - Matrix.toEuclideanLin (G (x k)) (s k)‖ := by
                rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
        _ ≤ ‖s k‖⁻¹ * (((γ : ℝ) / 2) * ‖s k‖ ^ (2 : ℕ)) := by
              gcongr
        _ = ((γ : ℝ) / 2) * (‖s k‖⁻¹ * ‖s k‖ ^ (2 : ℕ)) := by ring
        _ = ((γ : ℝ) / 2) * ‖s k‖ := by rw [inv_norm_mul_sq]
        _ ≤ ((γ : ℝ) / 2) * (2 * ρ) := by
              gcongr
        _ = (γ : ℝ) * ρ := by ring
        _ ≤ ((γ : ℝ) + L + 1) * (δ / (2 * ((γ : ℝ) + L + 1))) := by
              have hγ_le : (γ : ℝ) ≤ (γ : ℝ) + L + 1 := by
                nlinarith [hL_nonneg]
              have hρ_bound :
                  (γ : ℝ) * ρ ≤ (γ : ℝ) * (δ / (2 * ((γ : ℝ) + L + 1))) := by
                gcongr
              exact hρ_bound.trans <| by
                gcongr
        _ = δ / 2 := by
              field_simp
    have hLinearized :
        ‖((‖s k‖)⁻¹) •
            (Matrix.toEuclideanLin (G (x k)) (s k) -
              Matrix.toEuclideanLin (G xStar) (s k))‖ ≤ δ / 2 := by
      let T : Point →L[ℝ] Point :=
        ((Matrix.toEuclideanCLM : Matrix (Fin n) (Fin n) ℝ ≃⋆ₐ[ℝ] Point →L[ℝ] Point)
          (G (x k) - G xStar))
      have hGDiff : ‖G (x k) - G xStar‖ ≤ L * ‖x k - xStar‖ :=
        hLipschitz (x k) xStar hxkLip hxStarLip
      calc
        ‖((‖s k‖)⁻¹) •
            (Matrix.toEuclideanLin (G (x k)) (s k) -
              Matrix.toEuclideanLin (G xStar) (s k))‖
            = ‖T (((‖s k‖)⁻¹) • s k)‖ := by
                have hT_apply :
                    ((‖s k‖)⁻¹) •
                        (Matrix.toEuclideanLin (G (x k)) (s k) -
                          Matrix.toEuclideanLin (G xStar) (s k)) =
                      T (((‖s k‖)⁻¹) • s k) := by
                  ext i
                  simp [T, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.sub_mulVec]
                rw [hT_apply]
        _ ≤ ‖T‖ * ‖((‖s k‖)⁻¹ • s k)‖ := by
              exact ContinuousLinearMap.le_opNorm _ _
        _ ≤ ‖T‖ * 1 := by
              gcongr
              exact norm_inv_smul_le_one (s k)
        _ = ‖T‖ := by ring
        _ = ‖G (x k) - G xStar‖ := by
              simpa [T] using Matrix.l2_opNorm_toEuclideanCLM (G (x k) - G xStar)
        _ ≤ L * ‖x k - xStar‖ := hGDiff
        _ ≤ L * ρ := by
              gcongr
              exact le_of_lt (by simpa [Metric.mem_ball, dist_eq_norm] using hxkρ)
        _ ≤ ((γ : ℝ) + L + 1) * (δ / (2 * ((γ : ℝ) + L + 1))) := by
              have hL_le : L ≤ (γ : ℝ) + L + 1 := by
                have hγ_nonneg : 0 ≤ (γ : ℝ) := γ.2
                nlinarith
              have hρ_bound :
                  L * ρ ≤ L * (δ / (2 * ((γ : ℝ) + L + 1))) := by
                gcongr
              exact hρ_bound.trans <| by
                gcongr
        _ = δ / 2 := by
              field_simp
    have hsplit :
        ((‖s k‖)⁻¹) • (y k - Matrix.toEuclideanLin (G xStar) (s k)) =
          ((‖s k‖)⁻¹) • (y k - Matrix.toEuclideanLin (G (x k)) (s k)) +
            ((‖s k‖)⁻¹) •
              (Matrix.toEuclideanLin (G (x k)) (s k) -
                Matrix.toEuclideanLin (G xStar) (s k)) := by
      -- Add and subtract the local linearized secant to separate the two error sources.
      ext i
      simp
      ring
    calc
      ‖((‖s k‖)⁻¹) • (y k - Matrix.toEuclideanLin (G xStar) (s k))‖
          = ‖((‖s k‖)⁻¹) • (y k - Matrix.toEuclideanLin (G (x k)) (s k)) +
              ((‖s k‖)⁻¹) •
                (Matrix.toEuclideanLin (G (x k)) (s k) -
                  Matrix.toEuclideanLin (G xStar) (s k))‖ := by
                rw [hsplit]
      _ ≤ ‖((‖s k‖)⁻¹) • (y k - Matrix.toEuclideanLin (G (x k)) (s k))‖ +
            ‖((‖s k‖)⁻¹) •
                (Matrix.toEuclideanLin (G (x k)) (s k) -
                  Matrix.toEuclideanLin (G xStar) (s k))‖ := norm_add_le _ _
      _ ≤ δ / 2 + δ / 2 := by
            gcongr
      _ = δ := by ring
  rcases Filter.mem_atTop_sets.mp hSingle with ⟨N, hN⟩
  refine Filter.mem_atTop_sets.mpr ?_
  refine ⟨N, ?_⟩
  intro k hk i
  -- A pointwise tail bound also controls any fixed finite shift window.
  exact hN (k + i) (Nat.le_trans hk (Nat.le_add_right _ _))

/-- Helper for Chapter05 Theorem 5.4.16: the normalized reciprocal-smul spelling from the local
Hessian estimate is exactly the quotient `‖⋯‖ / ‖A (k + 1) - A k‖`. -/
theorem normalizedGradientSecantError_eq_ratio
    (f : Point → ℝ)
    (h : HasQuasiNewtonStrongLocalMinimizerAssumptions D f)
    (A : GeneralQuasiNewtonMethod f)
    (k : ℕ) :
    ‖((‖A (k + 1) - A k‖)⁻¹) •
        ((A.g (k + 1) - A.g k) -
          Matrix.toEuclideanLin (quasiNewtonHessianMatrix f h.xStar) (A (k + 1) - A k))‖ =
      ‖(A.g (k + 1) - A.g k) -
          Matrix.toEuclideanLin (quasiNewtonHessianMatrix f h.xStar) (A (k + 1) - A k)‖ /
        ‖A (k + 1) - A k‖ := by
  by_cases hStepZero : ‖A (k + 1) - A k‖ = 0
  · -- Totalized inversion makes both sides `0` when the realized step vanishes.
    simp [hStepZero]
  · -- Otherwise the normalized smul is literally the quotient by the positive step norm.
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
    rw [div_eq_mul_inv, mul_comm]

/-- Helper for Chapter05 Theorem 5.4.16: the local Hessian Lipschitz remainder already gives
the normalized gradient secant defect tending to `0`. -/
theorem normalizedGradientSecantError_tendstoZero
    (D : Set Point)
    (f : Point → ℝ)
    (h : HasQuasiNewtonStrongLocalMinimizerAssumptions D f)
    (A : GeneralQuasiNewtonMethod f)
    (h_tendsto : Tendsto A atTop (nhds h.xStar)) :
    Tendsto
      (fun k ↦
        ‖(A.g (k + 1) - A.g k) -
            Matrix.toEuclideanLin (quasiNewtonHessianMatrix f h.xStar) (A (k + 1) - A k)‖ /
          ‖A (k + 1) - A k‖)
      atTop
      (nhds 0) := by
  -- Route correction: isolate the purely local-Hessian remainder first, so the remaining
  -- BFGS work only has to normalize the matrix-model secant defect.
  refine tendsto_order.2 ?_
  constructor
  · intro a ha
    -- The normalized defect is a norm ratio, so it is eventually above every negative number.
    filter_upwards with k
    have hnonneg :
        0 ≤
          ‖(A.g (k + 1) - A.g k) -
              Matrix.toEuclideanLin (quasiNewtonHessianMatrix f h.xStar) (A (k + 1) - A k)‖ /
            ‖A (k + 1) - A k‖ := by
      positivity
    linarith
  · intro b hb
    have hbHalf : 0 < b / 2 := by positivity
    have hEventually :=
      eventually_windowNormalizedSecantError_small
        f
        (quasiNewtonHessianMatrix f)
        A
        (fun k ↦ A (k + 1) - A k)
        (fun k ↦ A.g (k + 1) - A.g k)
        h.xStar
        h.hasLocalLipschitzHessianMatrixAt
        (fun k ↦ rfl)
        (fun k ↦ by rw [← A.gradient_eq (k + 1), ← A.gradient_eq k])
        h_tendsto
        1
        (b / 2)
        hbHalf
    filter_upwards [hEventually] with k hk
    have hkSmul :
        ‖((‖A (k + 1) - A k‖)⁻¹) •
            ((A.g (k + 1) - A.g k) -
              Matrix.toEuclideanLin (quasiNewtonHessianMatrix f h.xStar) (A (k + 1) - A k))‖ ≤
          b / 2 := by
      simpa using hk 0
    have hkRatio :
        ‖(A.g (k + 1) - A.g k) -
            Matrix.toEuclideanLin (quasiNewtonHessianMatrix f h.xStar) (A (k + 1) - A k)‖ /
          ‖A (k + 1) - A k‖ ≤
        b / 2 := by
      rw [← normalizedGradientSecantError_eq_ratio (f := f) (h := h) (A := A) (k := k)]
      exact hkSmul
    linarith

/-- Helper for Chapter05 Theorem 5.4.16: the full-step BFGS relation identifies the Hessian-side
action on the realized step with the negative current gradient. -/
theorem bfgs_hessian_apply_step_eq_neg_gradient
    (D : Set Point)
    (f : Point → ℝ)
    (A : GeneralQuasiNewtonMethod f)
    (hBFGS : A.IsFullStepBFGSOn D)
    (k : ℕ) :
    Matrix.toEuclideanLin (A.hessian k) (A (k + 1) - A k) = -A.g k := by
  by_cases hNotStopped : A.ε < ‖A.g k‖
  · -- On nonterminal stages, the realized step is `-(A.matrix k) g_k`, so the Hessian view
    -- cancels the inverse-form matrix exactly once.
    have hMatrixPosDef : (A.matrix k).PosDef := hBFGS.matrices_posDef k
    have hMatrixDet : IsUnit (A.matrix k).det := by
      exact isUnit_iff_ne_zero.mpr (ne_of_gt hMatrixPosDef.det_pos)
    have hStep :
        A (k + 1) - A k = -Matrix.toEuclideanLin (A.matrix k) (A.g k) := by
      calc
        A (k + 1) - A k = (A k - Matrix.toEuclideanLin (A.matrix k) (A.g k)) - A k := by
          rw [hBFGS.full_step k hNotStopped]
        _ = -Matrix.toEuclideanLin (A.matrix k) (A.g k) := by
          abel
    calc
      Matrix.toEuclideanLin (A.hessian k) (A (k + 1) - A k)
          = Matrix.toEuclideanLin (A.hessian k)
              (-Matrix.toEuclideanLin (A.matrix k) (A.g k)) := by
                rw [hStep]
      _ = -A.g k := by
            have hCancel :
                Matrix.toEuclideanLin (A.hessian k)
                    (Matrix.toEuclideanLin (A.matrix k) (A.g k)) =
                  A.g k := by
              -- Apply `ofLp` once so the inverse relation becomes the matrix identity
              -- `(A.matrix k)⁻¹ * A.matrix k = 1`.
              apply WithLp.ofLp_injective
              rw [Matrix.ofLp_toEuclideanLin_apply, Matrix.ofLp_toEuclideanLin_apply]
              simpa using
                congrArg
                  (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M.mulVec (A.g k).ofLp)
                  (Matrix.nonsing_inv_mul (A.matrix k) hMatrixDet)
            rw [map_neg]
            simpa using congrArg Neg.neg hCancel
  · -- On the frozen tail, both the realized step and the gradient are zero.
    have hTerm : A.terminatedAt k := by
      simpa [GeneralQuasiNewtonMethod.terminatedAt] using not_lt.mp hNotStopped
    have hx : A (k + 1) = A k := A.x_eq_succ_of_terminatedAt hTerm
    have hnorm_le_zero : ‖A.g k‖ ≤ 0 := by
      simpa [GeneralQuasiNewtonMethod.terminatedAt, hBFGS.epsilon_eq_zero] using hTerm
    have hgk : A.g k = 0 := by
      exact norm_eq_zero.mp (le_antisymm hnorm_le_zero (norm_nonneg _))
    simp [hx, hgk]

/-- Helper for Chapter05 Theorem 5.4.16: on the no-hit branch, the realized BFGS step is never
zero, so every later quotient denominator is genuinely nonvanishing. -/
theorem noHit_forces_step_ne_zero
    (D : Set Point)
    (f : Point → ℝ)
    (h : HasQuasiNewtonStrongLocalMinimizerAssumptions D f)
    (A : GeneralQuasiNewtonMethod f)
    (hBFGS : A.IsFullStepBFGSOn D)
    (h_tendsto : Tendsto A atTop (nhds h.xStar))
    (hNoHit : ¬ ∃ k0 : ℕ, A k0 = h.xStar) :
    ∀ k : ℕ, A (k + 1) - A k ≠ 0 := by
  intro k hStepZero
  have hGradZero : A.g k = 0 := by
    have hApply :
        Matrix.toEuclideanLin (A.hessian k) (A (k + 1) - A k) = -A.g k :=
      bfgs_hessian_apply_step_eq_neg_gradient D f A hBFGS k
    rw [hStepZero] at hApply
    simpa using hApply
  have hTerm : A.terminatedAt k := by
    -- Zero realized step would force zero gradient, hence termination because `ε = 0`.
    rw [GeneralQuasiNewtonMethod.terminatedAt, hBFGS.epsilon_eq_zero, hGradZero]
    simp
  exact (noHit_forces_not_terminated D f h A h_tendsto hNoHit k) hTerm

/-- Helper for Chapter05 Theorem 5.4.16: on the no-hit branch, the BFGS curvature condition is
available at every stage because no iterate can terminate. -/
theorem noHit_secantCurvature_pos
    (D : Set Point)
    (f : Point → ℝ)
    (h : HasQuasiNewtonStrongLocalMinimizerAssumptions D f)
    (A : GeneralQuasiNewtonMethod f)
    (hBFGS : A.IsFullStepBFGSOn D)
    (h_tendsto : Tendsto A atTop (nhds h.xStar))
    (hNoHit : ¬ ∃ k0 : ℕ, A k0 = h.xStar) :
    ∀ k : ℕ, 0 < dotProduct (A (k + 1) - A k) (A.g (k + 1) - A.g k) := by
  intro k
  -- Package the no-hit nontermination result so later weighted estimates can reuse curvature
  -- positivity without reopening the stopping-test case split.
  exact hBFGS.isBFGS.curvature_pos k
    (noHit_forces_notStopped D f h A h_tendsto hNoHit k)

/-- Helper for Chapter05 Theorem 5.4.16: on the no-hit branch, the inverse-form BFGS
owner-level `stepSpec` applies at every stage with no further stopping-test case split. -/
theorem noHit_inverseStageSpec
    (D : Set Point)
    (f : Point → ℝ)
    (h : HasQuasiNewtonStrongLocalMinimizerAssumptions D f)
    (A : GeneralQuasiNewtonMethod f)
    (hBFGS : A.IsFullStepBFGSOn D)
    (h_tendsto : Tendsto A atTop (nhds h.xStar))
    (hNoHit : ¬ ∃ k0 : ℕ, A k0 = h.xStar)
    (k : ℕ) :
    A k ∈ D ∧
      (A.matrix k).PosDef ∧
      A (k + 1) = A k - (A.matrix k).toEuclideanLin (A.g k) ∧
      0 < dotProduct (A (k + 1) - A k) (A.g (k + 1) - A.g k) ∧
      A.matrix (k + 1) =
        bfgsInverseUpdate (A.matrix k) (A (k + 1) - A k) (A.g (k + 1) - A.g k) := by
  -- The no-hit hypothesis makes every stage nonterminal, so the stored BFGS step data apply
  -- directly.
  have hNotStopped : A.ε < ‖A.g k‖ :=
    noHit_forces_notStopped D f h A h_tendsto hNoHit k
  exact hBFGS.stepSpec hNotStopped

/-- Helper for Chapter05 Theorem 5.4.16: on the no-hit branch, each Hessian-side stage provides
the positive-definite model, nonzero realized step, positive curvature, and the exact Hessian
action identity used by the weighted defect route. -/
theorem noHit_hessianStageData
    (D : Set Point)
    (f : Point → ℝ)
    (h : HasQuasiNewtonStrongLocalMinimizerAssumptions D f)
    (A : GeneralQuasiNewtonMethod f)
    (hBFGS : A.IsFullStepBFGSOn D)
    (h_tendsto : Tendsto A atTop (nhds h.xStar))
    (hNoHit : ¬ ∃ k0 : ℕ, A k0 = h.xStar)
    (k : ℕ) :
    (A.hessian k).PosDef ∧
      A (k + 1) - A k ≠ 0 ∧
      0 < dotProduct (A (k + 1) - A k) (A.g (k + 1) - A.g k) ∧
      Matrix.toEuclideanLin (A.hessian k) (A (k + 1) - A k) = -A.g k := by
  refine ⟨bfgs_hessianPosDef D f A hBFGS k, ?_, ?_, ?_⟩
  · -- On the no-hit branch the realized step never collapses to zero.
    exact noHit_forces_step_ne_zero D f h A hBFGS h_tendsto hNoHit k
  · -- Positive secant curvature is available at every no-hit stage.
    exact noHit_secantCurvature_pos D f h A hBFGS h_tendsto hNoHit k
  · -- The Hessian view cancels the stored inverse approximation on the realized step.
    exact bfgs_hessian_apply_step_eq_neg_gradient D f A hBFGS k

/-- Helper for Chapter05 Theorem 5.4.16: the source tail-control sequence
`σₖ = max ‖A k - h.xStar‖ ‖A (k + 1) - h.xStar‖` is summable whenever the distance-to-minimizer
series is summable. -/
theorem tailSigma_summable_of_summableDist
    (D : Set Point)
    (f : Point → ℝ)
    (h : HasQuasiNewtonStrongLocalMinimizerAssumptions D f)
    (A : GeneralQuasiNewtonMethod f)
    (h_summable : Summable (fun k ↦ ‖A k - h.xStar‖)) :
    Summable (fun k ↦ max ‖A k - h.xStar‖ ‖A (k + 1) - h.xStar‖) := by
  have hShift :
      Summable (fun k ↦ ‖A (k + 1) - h.xStar‖) := by
    -- Shift the summable distance series once so the tail control sees both consecutive endpoints.
    simpa using (summable_nat_add_iff 1).2 h_summable
  have hMajorant :
      Summable (fun k ↦ ‖A k - h.xStar‖ + ‖A (k + 1) - h.xStar‖) := by
    -- Add the current-stage and shifted distance series to dominate the source `max` profile.
    exact h_summable.add hShift
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) ?_ hMajorant
  intro k
  -- Each `max` term is bounded by the sum of the two consecutive distances.
  refine max_le_iff.mpr ?_
  constructor
  · linarith [norm_nonneg (A (k + 1) - h.xStar)]
  · linarith [norm_nonneg (A k - h.xStar)]

/-- Helper for Chapter05 Theorem 5.4.16: the summable tail-control sequence
`σₖ = max ‖A k - h.xStar‖ ‖A (k + 1) - h.xStar‖` tends to `0`. -/
theorem tailSigma_tendstoZero_of_summableDist
    (D : Set Point)
    (f : Point → ℝ)
    (h : HasQuasiNewtonStrongLocalMinimizerAssumptions D f)
    (A : GeneralQuasiNewtonMethod f)
    (h_summable : Summable (fun k ↦ ‖A k - h.xStar‖)) :
    Tendsto (fun k ↦ max ‖A k - h.xStar‖ ‖A (k + 1) - h.xStar‖) atTop (nhds 0) := by
  -- Once the source control sequence is summable, the standard series criterion gives its limit.
  exact (tailSigma_summable_of_summableDist D f h A h_summable).tendsto_atTop_zero

/-- Helper for Chapter05 Theorem 5.4.16: convergence of the BFGS iterates to `h.xStar`
forces the recorded gradients to converge to `0`. -/
theorem bfgs_gradient_tendstoZero_of_tendsto
    (D : Set Point)
    (f : Point → ℝ)
    (h : HasQuasiNewtonStrongLocalMinimizerAssumptions D f)
    (A : GeneralQuasiNewtonMethod f)
    (h_tendsto : Tendsto A atTop (nhds h.xStar)) :
    Tendsto A.g atTop (nhds 0) := by
  have hGradAt : ContinuousAt (gradient f) h.xStar := by
    -- The local `C²` hypothesis makes the ambient gradient continuous at the minimizer.
    exact
      continuousAt_gradient_of_contDiffOn
        f h.open_domain (h.contDiffOn.of_le (by norm_num)) h.xStar_mem
  have hGradTendsto :
      Tendsto A.g atTop (nhds (gradient f h.xStar)) := by
    -- Transport iterate convergence through continuity of the ambient gradient field.
    convert hGradAt.tendsto.comp h_tendsto using 1
    funext k
    simpa using (A.gradient_eq k).symm
  -- The distinguished point is stationary, so the limiting gradient is `0`.
  simpa [h.gradient_eq_zero] using hGradTendsto

/-- Helper for Chapter05 Theorem 5.4.16: once `A ⟶ h.xStar`, both consecutive iterates are
eventually inside the source ball `Metric.ball h.xStar h.ε`. -/
theorem bfgs_eventually_mem_ball_pair_of_tendsto
    (D : Set Point)
    (f : Point → ℝ)
    (h : HasQuasiNewtonStrongLocalMinimizerAssumptions D f)
    (A : GeneralQuasiNewtonMethod f)
    (h_tendsto : Tendsto A atTop (nhds h.xStar)) :
    ∀ᶠ k in atTop,
      A k ∈ Metric.ball h.xStar h.ε ∧
        A (k + 1) ∈ Metric.ball h.xStar h.ε := by
  have hBall :
      ∀ᶠ k in atTop, A k ∈ Metric.ball h.xStar h.ε := by
    -- Convergence eventually places the iterates inside any fixed neighborhood of `h.xStar`.
    simpa using h_tendsto.eventually (Metric.ball_mem_nhds h.xStar h.ε_pos)
  have hShiftTendsto :
      Tendsto (fun k : ℕ ↦ A (k + 1)) atTop (nhds h.xStar) := by
    -- A finite index shift preserves convergence to the same limit.
    simpa [Nat.add_comm] using (tendsto_add_atTop_iff_nat 1).2 h_tendsto
  have hBallShift :
      ∀ᶠ k in atTop, A (k + 1) ∈ Metric.ball h.xStar h.ε := by
    -- The same neighborhood control is stable under the one-step shift of the index.
    simpa using hShiftTendsto.eventually (Metric.ball_mem_nhds h.xStar h.ε_pos)
  filter_upwards [hBall, hBallShift] with k hk hkShift
  exact ⟨hk, hkShift⟩

/-- Helper for Chapter05 Theorem 5.4.16: the source tail-control sequence
`σₖ = max ‖A k - h.xStar‖ ‖A (k + 1) - h.xStar‖` is eventually smaller than any prescribed
positive threshold. -/
theorem eventually_tailSigma_lt_of_summableDist
    (D : Set Point)
    (f : Point → ℝ)
    (h : HasQuasiNewtonStrongLocalMinimizerAssumptions D f)
    (A : GeneralQuasiNewtonMethod f)
    (h_summable : Summable (fun k ↦ ‖A k - h.xStar‖))
    {δ : ℝ}
    (hδ : 0 < δ) :
    ∀ᶠ k in atTop, max ‖A k - h.xStar‖ ‖A (k + 1) - h.xStar‖ < δ := by
  -- The summable control sequence already tends to zero, so every positive threshold holds on a
  -- tail.
  exact (tailSigma_tendstoZero_of_summableDist D f h A h_summable).eventually (Iio_mem_nhds hδ)

/-- Helper for Chapter05 Theorem 5.4.16: on the local source ball, the Hessian matrix field is
uniformly bounded in quadratic form by a single constant. -/
theorem quasiNewtonHessianQuadraticUpperBoundOnBall
    (D : Set Point)
    (f : Point → ℝ)
    (h : HasQuasiNewtonStrongLocalMinimizerAssumptions D f) :
    ∃ M > 0, ∀ x ∈ Metric.ball h.xStar h.ε, ∀ u : Point,
      dotProduct u (Matrix.toEuclideanLin (quasiNewtonHessianMatrix f x) u) ≤
        M * ‖u‖ ^ (2 : ℕ) := by
  let M0 : ℝ := ‖quasiNewtonHessianMatrix f h.xStar‖ + max (h.γ : ℝ) 0 * h.ε
  let M : ℝ := M0 + 1
  have hM0_nonneg : 0 ≤ M0 := by
    dsimp [M0]
    have hmax_nonneg : 0 ≤ max (h.γ : ℝ) 0 := le_max_right _ _
    exact add_nonneg (norm_nonneg _) (mul_nonneg hmax_nonneg h.ε_pos.le)
  refine ⟨M, by
    dsimp [M]
    linarith, ?_⟩
  intro x hx u
  have hxStar_ball : h.xStar ∈ Metric.ball h.xStar h.ε := by
    simpa [Metric.mem_ball] using h.ε_pos
  have hdiff_norm :
      ‖quasiNewtonHessianMatrix f x - quasiNewtonHessianMatrix f h.xStar‖ ≤
        max (h.γ : ℝ) 0 * h.ε := by
    have hx_norm_lt : ‖x - h.xStar‖ < h.ε := by
      simpa [Metric.mem_ball, dist_eq_norm, norm_sub_rev] using hx
    calc
      ‖quasiNewtonHessianMatrix f x - quasiNewtonHessianMatrix f h.xStar‖ ≤
          h.γ * ‖x - h.xStar‖ :=
        h.hessian_lipschitz h.xStar x hxStar_ball hx
      _ ≤ max (h.γ : ℝ) 0 * ‖x - h.xStar‖ := by
            gcongr
            exact le_max_left _ _
      _ ≤ max (h.γ : ℝ) 0 * h.ε := by
            gcongr
  have hmatrix_norm :
      ‖quasiNewtonHessianMatrix f x‖ ≤
        ‖quasiNewtonHessianMatrix f h.xStar‖ + max (h.γ : ℝ) 0 * h.ε := by
    have htriangle :
        ‖quasiNewtonHessianMatrix f x‖ ≤
          ‖quasiNewtonHessianMatrix f x - quasiNewtonHessianMatrix f h.xStar‖ +
            ‖quasiNewtonHessianMatrix f h.xStar‖ := by
      simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using
        (norm_add_le
          (quasiNewtonHessianMatrix f x - quasiNewtonHessianMatrix f h.xStar)
          (quasiNewtonHessianMatrix f h.xStar))
    calc
      ‖quasiNewtonHessianMatrix f x‖ ≤
          ‖quasiNewtonHessianMatrix f x - quasiNewtonHessianMatrix f h.xStar‖ +
            ‖quasiNewtonHessianMatrix f h.xStar‖ :=
        htriangle
      _ ≤ max (h.γ : ℝ) 0 * h.ε + ‖quasiNewtonHessianMatrix f h.xStar‖ := by
            gcongr
      _ = ‖quasiNewtonHessianMatrix f h.xStar‖ + max (h.γ : ℝ) 0 * h.ε := by
            ring
  have hmatrix_norm_M : ‖quasiNewtonHessianMatrix f x‖ ≤ M := by
    dsimp [M, M0]
    linarith
  have hinner :
      dotProduct u (Matrix.toEuclideanLin (quasiNewtonHessianMatrix f x) u) =
        inner ℝ (Matrix.toEuclideanLin (quasiNewtonHessianMatrix f x) u) u := by
    have hdot :=
      EuclideanSpace.inner_eq_star_dotProduct
        (Matrix.toEuclideanLin (quasiNewtonHessianMatrix f x) u) u
    rw [Matrix.ofLp_toEuclideanLin_apply] at hdot
    simpa using hdot.symm
  have hmulVec :
      ‖Matrix.toEuclideanLin (quasiNewtonHessianMatrix f x) u‖ ≤
        ‖quasiNewtonHessianMatrix f x‖ * ‖u‖ := by
    simpa [Matrix.toEuclideanLin_apply] using
      Matrix.l2_opNorm_mulVec (quasiNewtonHessianMatrix f x) u
  -- Bound the quadratic form through the operator norm of the Hessian matrix on the local ball.
  calc
    dotProduct u (Matrix.toEuclideanLin (quasiNewtonHessianMatrix f x) u)
        = inner ℝ (Matrix.toEuclideanLin (quasiNewtonHessianMatrix f x) u) u := hinner
    _ ≤ ‖Matrix.toEuclideanLin (quasiNewtonHessianMatrix f x) u‖ * ‖u‖ := real_inner_le_norm _ _
    _ ≤ (‖quasiNewtonHessianMatrix f x‖ * ‖u‖) * ‖u‖ := by
          exact mul_le_mul_of_nonneg_right hmulVec (norm_nonneg _)
    _ ≤ (M * ‖u‖) * ‖u‖ := by
          gcongr
    _ = M * ‖u‖ ^ (2 : ℕ) := by
          ring

/-- Helper for Chapter05 Theorem 5.4.16: the Hessian-side secant-error ratio splits into the
already-controlled local Hessian remainder plus the pure next-gradient tail term. -/
theorem hessianSecantErrorRatio_le_normalizedGradientSecantError_add_nextGradientRatio
    (D : Set Point)
    (f : Point → ℝ)
    (h : HasQuasiNewtonStrongLocalMinimizerAssumptions D f)
    (A : GeneralQuasiNewtonMethod f)
    (hBFGS : A.IsFullStepBFGSOn D)
    (k : ℕ) :
    quasiNewtonHessianSecantErrorRatio f h.xStar A.hessian A k ≤
      ‖(A.g (k + 1) - A.g k) -
          Matrix.toEuclideanLin (quasiNewtonHessianMatrix f h.xStar) (A (k + 1) - A k)‖ /
        ‖A (k + 1) - A k‖ +
      ‖A.g (k + 1)‖ / ‖A (k + 1) - A k‖ := by
  let s : Point := A (k + 1) - A k
  let Gstar : Matrix (Fin n) (Fin n) ℝ := quasiNewtonHessianMatrix f h.xStar
  have hStep :
      Matrix.toEuclideanLin (A.hessian k) s = -A.g k :=
    bfgs_hessian_apply_step_eq_neg_gradient D f A hBFGS k
  have hSplit :
      Matrix.toEuclideanLin (A.hessian k - Gstar) s =
        ((A.g (k + 1) - A.g k) - Matrix.toEuclideanLin Gstar s) - A.g (k + 1) := by
    -- Route correction: rewrite the raw matrix-model secant defect through the exact full-step
    -- identity before applying the triangle inequality.
    calc
      Matrix.toEuclideanLin (A.hessian k - Gstar) s
          = Matrix.toEuclideanLin (A.hessian k) s - Matrix.toEuclideanLin Gstar s := by
              simp
      _ = -A.g k - Matrix.toEuclideanLin Gstar s := by
            rw [hStep]
      _ = ((A.g (k + 1) - A.g k) - Matrix.toEuclideanLin Gstar s) - A.g (k + 1) := by
            abel
  have hTriangle :
      ‖Matrix.toEuclideanLin (A.hessian k - Gstar) s‖ ≤
        ‖(A.g (k + 1) - A.g k) - Matrix.toEuclideanLin Gstar s‖ + ‖A.g (k + 1)‖ := by
    rw [hSplit]
    exact norm_sub_le _ _
  have hScaled :
      ‖Matrix.toEuclideanLin (A.hessian k - Gstar) s‖ * ‖s‖⁻¹ ≤
        (‖(A.g (k + 1) - A.g k) - Matrix.toEuclideanLin Gstar s‖ + ‖A.g (k + 1)‖) * ‖s‖⁻¹ := by
    exact mul_le_mul_of_nonneg_right hTriangle (inv_nonneg.mpr (norm_nonneg _))
  -- Divide the triangle bound by the step norm to isolate the already-controlled remainder term.
  rw [quasiNewtonHessianSecantErrorRatio_apply]
  calc
    ‖Matrix.toEuclideanLin (A.hessian k - Gstar) s‖ / ‖s‖
        = ‖Matrix.toEuclideanLin (A.hessian k - Gstar) s‖ * ‖s‖⁻¹ := by
            rw [div_eq_mul_inv]
    _ ≤ (‖(A.g (k + 1) - A.g k) - Matrix.toEuclideanLin Gstar s‖ + ‖A.g (k + 1)‖) * ‖s‖⁻¹ :=
          hScaled
    _ = ‖(A.g (k + 1) - A.g k) - Matrix.toEuclideanLin Gstar s‖ * ‖s‖⁻¹ +
          ‖A.g (k + 1)‖ * ‖s‖⁻¹ := by
            ring
    _ = ‖(A.g (k + 1) - A.g k) - Matrix.toEuclideanLin Gstar s‖ / ‖s‖ +
          ‖A.g (k + 1)‖ / ‖s‖ := by
            rw [div_eq_mul_inv, div_eq_mul_inv]

/-- Helper for Chapter05 Theorem 5.4.16: after transporting the Hessian-side matrices through
the canonical Chapter 5 secant/residual equivalence, the remaining BFGS-specific task is exactly
the tail estimate for `‖A.g (k + 1)‖ / ‖A (k + 1) - A k‖`. -/
theorem bfgs_hessianSecantError_tendsto_zero_iff_nextGradientRatio_tendsto_zero
    (D : Set Point)
    (f : Point → ℝ)
    (h : HasQuasiNewtonStrongLocalMinimizerAssumptions D f)
    (A : GeneralQuasiNewtonMethod f)
    (hBFGS : A.IsFullStepBFGSOn D)
    (h_tendsto : Tendsto A atTop (nhds h.xStar)) :
    Tendsto (quasiNewtonHessianSecantErrorRatio f h.xStar A.hessian A) atTop (nhds 0) ↔
      Tendsto (fun k ↦ ‖A.g (k + 1)‖ / ‖A (k + 1) - A k‖) atTop (nhds 0) := by
  let B : ℕ → Point →L[ℝ] Point := fun k ↦
    (Matrix.toEuclideanCLM : Matrix (Fin n) (Fin n) ℝ ≃⋆ₐ[ℝ] Point →L[ℝ] Point) (A.hessian k)
  have hB_invertible : ∀ k : ℕ, (B k).IsInvertible := by
    intro k
    let _ := (bfgs_hessianPosDef D f A hBFGS k).isUnit.invertible
    refine ContinuousLinearMap.IsInvertible.of_inverse
      (g := (Matrix.toEuclideanCLM : Matrix (Fin n) (Fin n) ℝ ≃⋆ₐ[ℝ] Point →L[ℝ] Point)
        ((A.hessian k)⁻¹)) ?_ ?_
    · ext x i
      change ((Matrix.toEuclideanLin (A.hessian k))
          (Matrix.toEuclideanLin ((A.hessian k)⁻¹) x)).ofLp i = x.ofLp i
      simp [Matrix.mulVec_mulVec]
    · ext x i
      change ((Matrix.toEuclideanLin ((A.hessian k)⁻¹))
          (Matrix.toEuclideanLin (A.hessian k) x)).ofLp i = x.ofLp i
      simp [Matrix.mulVec_mulVec]
  have h_update :
      ∀ k : ℕ, A (k + 1) = A k - (B k).inverse (gradient f (A k)) := by
    intro k
    have hInverseEq :
        (B k).inverse =
          (Matrix.toEuclideanCLM : Matrix (Fin n) (Fin n) ℝ ≃⋆ₐ[ℝ] Point →L[ℝ] Point)
            ((A.hessian k)⁻¹) := by
      let _ := (bfgs_hessianPosDef D f A hBFGS k).isUnit.invertible
      have hLeft :
          B k ∘L
              (Matrix.toEuclideanCLM : Matrix (Fin n) (Fin n) ℝ ≃⋆ₐ[ℝ] Point →L[ℝ] Point)
                ((A.hessian k)⁻¹) =
            ContinuousLinearMap.id ℝ Point := by
        ext x i
        change ((Matrix.toEuclideanLin (A.hessian k))
            (Matrix.toEuclideanLin ((A.hessian k)⁻¹) x)).ofLp i = x.ofLp i
        simp [Matrix.mulVec_mulVec]
      have hRight :
          ((Matrix.toEuclideanCLM : Matrix (Fin n) (Fin n) ℝ ≃⋆ₐ[ℝ] Point →L[ℝ] Point)
                ((A.hessian k)⁻¹)) ∘L
              B k =
            ContinuousLinearMap.id ℝ Point := by
        ext x i
        change ((Matrix.toEuclideanLin ((A.hessian k)⁻¹))
            (Matrix.toEuclideanLin (A.hessian k) x)).ofLp i = x.ofLp i
        simp [Matrix.mulVec_mulVec]
      exact ContinuousLinearMap.inverse_eq hLeft hRight
    -- Rewrite the BFGS update once into the canonical inverse-operator spelling used by
    -- `secantRatio_tendstoZero_iff_residualRatio_tendstoZero`.
    rw [hInverseEq]
    change A (k + 1) = A k - Matrix.toEuclideanLin ((A.hessian k)⁻¹) (gradient f (A k))
    simpa [A.gradient_eq k] using
      bfgs_hessianUpdate_eq D f A hBFGS k
  let hLocal :
      HasQuasiNewtonLocalConvergenceAssumptions (Metric.ball h.xStar h.ε) (gradient f) :=
    h.toHasScaledQuasiNewtonLocalAssumptions.toHasQuasiNewtonLocalConvergenceAssumptions
      h.gradient_eq_zero
  have hSecantIffRaw :
      Tendsto (quasiNewtonSecantErrorRatio (gradient f) hLocal.xStar B A) atTop (nhds 0) ↔
        Tendsto
          (fun k ↦ ‖gradient f (A (k + 1))‖ / ‖A (k + 1) - A k‖)
          atTop
          (nhds 0) := by
      -- The local Hessian estimate is needed only on an eventual tail.
      have he : ∀ᶠ k : ℕ in atTop, A.x k ∈ Metric.ball h.xStar h.ε :=
        h_tendsto.eventually (Metric.ball_mem_nhds h.xStar h.ε_pos)
      obtain ⟨N, hN⟩ := eventually_atTop.1 he
      let Y := fun k : ℕ => A.x (k + N)
      let T := fun k : ℕ => B (k + N)
      have hY : Tendsto Y atTop (nhds hLocal.xStar) :=
        (Filter.tendsto_add_atTop_iff_nat N).2 h_tendsto
      have heq : ∀ k, Y (k + 1) = Y k - (T k).inverse (gradient f (Y k)) := by
        intro k
        simpa [Y, T, Nat.add_right_comm k 1 N] using h_update (k+N)
      have hh := secantRatio_tendstoZero_iff_residualRatio_tendstoZero
        (gradient f) hLocal T Y (fun k => hB_invertible (k+N)) heq
        (fun k => hN (k+N) (Nat.le_add_left N k)) hY
      rw [← Filter.tendsto_add_atTop_iff_nat N, ← Filter.tendsto_add_atTop_iff_nat N (f := fun k ↦
        ‖gradient f (A (k + 1))‖ / ‖A (k + 1) - A k‖)]
      unfold quasiNewtonSecantErrorRatio at hh ⊢
      simpa only [Y, T, Nat.add_right_comm _ 1 N] using hh
  have hLocal_xStar : hLocal.xStar = h.xStar := rfl
  have hSecantIff :
      Tendsto (quasiNewtonSecantErrorRatio (gradient f) h.xStar B A) atTop (nhds 0) ↔
        Tendsto (fun k ↦ ‖A.g (k + 1)‖ / ‖A (k + 1) - A k‖) atTop (nhds 0) := by
    simpa [hLocal_xStar, A.gradient_eq] using hSecantIffRaw
  -- Route correction: replace the ad hoc secant-error split by the compiled Chapter 5
  -- secant/residual equivalence, so only the exact-line-search tail estimate remains.
  simpa [quasiNewtonHessianSecantErrorRatio_eq_secantErrorRatio, B] using
    hSecantIff

/-- Helper for Chapter05 Theorem 5.4.16: the next-gradient ratio is pointwise dominated by the
sum of the local Hessian remainder ratio and the pure Hessian-model defect ratio. -/
theorem nextGradientRatio_le_normalizedSecantError_add_hessianDefect
    (D : Set Point)
    (f : Point → ℝ)
    (h : HasQuasiNewtonStrongLocalMinimizerAssumptions D f)
    (A : GeneralQuasiNewtonMethod f)
    (hBFGS : A.IsFullStepBFGSOn D)
    (k : ℕ) :
    ‖A.g (k + 1)‖ / ‖A (k + 1) - A k‖ ≤
      ‖(A.g (k + 1) - A.g k) -
          Matrix.toEuclideanLin (quasiNewtonHessianMatrix f h.xStar) (A (k + 1) - A k)‖ /
        ‖A (k + 1) - A k‖ +
      ‖Matrix.toEuclideanLin (A.hessian k - quasiNewtonHessianMatrix f h.xStar)
          (A (k + 1) - A k)‖ /
        ‖A (k + 1) - A k‖ := by
  let s : Point := A (k + 1) - A k
  let Gstar : Matrix (Fin n) (Fin n) ℝ := quasiNewtonHessianMatrix f h.xStar
  have hSplit :
      A.g (k + 1) =
        ((A.g (k + 1) - A.g k) - Matrix.toEuclideanLin Gstar s) -
          Matrix.toEuclideanLin (A.hessian k - Gstar) s := by
    -- Rewrite the next gradient through the local Hessian remainder and the pure matrix-model
    -- defect, so the triangle inequality applies directly.
    calc
      A.g (k + 1)
          = (A.g (k + 1) - A.g k) - Matrix.toEuclideanLin (A.hessian k) s := by
              rw [bfgs_hessian_apply_step_eq_neg_gradient D f A hBFGS k]
              abel
      _ = ((A.g (k + 1) - A.g k) - Matrix.toEuclideanLin Gstar s) -
            Matrix.toEuclideanLin (A.hessian k - Gstar) s := by
            simp [s, Gstar]
  -- Divide the triangle inequality by the step norm to isolate the two already separated pieces.
  calc
    ‖A.g (k + 1)‖ / ‖s‖
        = ‖((A.g (k + 1) - A.g k) - Matrix.toEuclideanLin Gstar s) -
            Matrix.toEuclideanLin (A.hessian k - Gstar) s‖ / ‖s‖ := by
              simpa using congrArg (fun z : Point ↦ ‖z‖ / ‖s‖) hSplit
    _ ≤
        (‖(A.g (k + 1) - A.g k) - Matrix.toEuclideanLin Gstar s‖ +
            ‖Matrix.toEuclideanLin (A.hessian k - Gstar) s‖) / ‖s‖ := by
          exact div_le_div_of_nonneg_right (norm_sub_le _ _) (norm_nonneg _)
    _ =
        ‖(A.g (k + 1) - A.g k) - Matrix.toEuclideanLin Gstar s‖ / ‖s‖ +
          ‖Matrix.toEuclideanLin (A.hessian k - Gstar) s‖ / ‖s‖ := by
            rw [add_div]
    _ =
        ‖(A.g (k + 1) - A.g k) -
            Matrix.toEuclideanLin (quasiNewtonHessianMatrix f h.xStar) (A (k + 1) - A k)‖ /
          ‖A (k + 1) - A k‖ +
        ‖Matrix.toEuclideanLin (A.hessian k - quasiNewtonHessianMatrix f h.xStar)
            (A (k + 1) - A k)‖ /
          ‖A (k + 1) - A k‖ := by
            simp [s, Gstar]

/-- Helper for Chapter05 Theorem 5.4.16: the pure Hessian-model defect ratio is pointwise
dominated by the local Hessian remainder ratio and the next-gradient ratio. -/
theorem hessianDefectRatio_le_normalizedGradientSecantError_add_nextGradientRatio
    (D : Set Point)
    (f : Point → ℝ)
    (h : HasQuasiNewtonStrongLocalMinimizerAssumptions D f)
    (A : GeneralQuasiNewtonMethod f)
    (hBFGS : A.IsFullStepBFGSOn D)
    (k : ℕ) :
    ‖Matrix.toEuclideanLin (A.hessian k - quasiNewtonHessianMatrix f h.xStar)
        (A (k + 1) - A k)‖ /
      ‖A (k + 1) - A k‖ ≤
      ‖(A.g (k + 1) - A.g k) -
          Matrix.toEuclideanLin (quasiNewtonHessianMatrix f h.xStar) (A (k + 1) - A k)‖ /
        ‖A (k + 1) - A k‖ +
      ‖A.g (k + 1)‖ / ‖A (k + 1) - A k‖ := by
  let s : Point := A (k + 1) - A k
  let Gstar : Matrix (Fin n) (Fin n) ℝ := quasiNewtonHessianMatrix f h.xStar
  have hStep :
      Matrix.toEuclideanLin (A.hessian k) s = -A.g k :=
    bfgs_hessian_apply_step_eq_neg_gradient D f A hBFGS k
  have hSplit :
      Matrix.toEuclideanLin (A.hessian k - Gstar) s =
        ((A.g (k + 1) - A.g k) - Matrix.toEuclideanLin Gstar s) - A.g (k + 1) := by
    -- Rewrite the Hessian-model defect through the exact full-step identity before applying the
    -- triangle inequality.
    calc
      Matrix.toEuclideanLin (A.hessian k - Gstar) s
          = Matrix.toEuclideanLin (A.hessian k) s - Matrix.toEuclideanLin Gstar s := by
              simp
      _ = -A.g k - Matrix.toEuclideanLin Gstar s := by
            rw [hStep]
      _ = ((A.g (k + 1) - A.g k) - Matrix.toEuclideanLin Gstar s) - A.g (k + 1) := by
            abel
  -- Divide the triangle inequality by the realized-step norm to isolate the already-controlled
  -- local remainder and the next-gradient tail term.
  calc
    ‖Matrix.toEuclideanLin (A.hessian k - Gstar) s‖ / ‖s‖
        =
        ‖((A.g (k + 1) - A.g k) - Matrix.toEuclideanLin Gstar s) - A.g (k + 1)‖ / ‖s‖ := by
            simpa using congrArg (fun z : Point ↦ ‖z‖ / ‖s‖) hSplit
    _ ≤
        (‖(A.g (k + 1) - A.g k) - Matrix.toEuclideanLin Gstar s‖ + ‖A.g (k + 1)‖) / ‖s‖ := by
          exact div_le_div_of_nonneg_right (norm_sub_le _ _) (norm_nonneg _)
    _ =
        ‖(A.g (k + 1) - A.g k) - Matrix.toEuclideanLin Gstar s‖ / ‖s‖ +
          ‖A.g (k + 1)‖ / ‖s‖ := by
            rw [add_div]
    _ =
        ‖(A.g (k + 1) - A.g k) -
            Matrix.toEuclideanLin (quasiNewtonHessianMatrix f h.xStar) (A (k + 1) - A k)‖ /
          ‖A (k + 1) - A k‖ +
        ‖A.g (k + 1)‖ / ‖A (k + 1) - A k‖ := by
            simp [s, Gstar]

/-- Helper for Chapter05 Theorem 5.4.16: conjugating a matrix action by an invertible weight
and evaluating it on the weighted step `S s` transports the original action by `S⁻¹`. -/
theorem conjugatedMatrix_apply_weightedStep
    {S B : Matrix (Fin n) (Fin n) ℝ}
    (hSdet : IsUnit S.det)
    (s : Point) :
    Matrix.toEuclideanLin (S⁻¹ * B * S⁻¹) (Matrix.toEuclideanLin S s) =
      Matrix.toEuclideanLin S⁻¹ (Matrix.toEuclideanLin B s) := by
  apply WithLp.ofLp_injective
  have hmul :
      (S⁻¹ * B * S⁻¹ * S).mulVec s.ofLp = (S⁻¹ * B).mulVec s.ofLp := by
    calc
      (S⁻¹ * B * S⁻¹ * S).mulVec s.ofLp
          = ((S⁻¹ * B) * (S⁻¹ * S)).mulVec s.ofLp := by
              rw [Matrix.mul_assoc]
      _ = ((S⁻¹ * B) * (1 : Matrix (Fin n) (Fin n) ℝ)).mulVec s.ofLp := by
            rw [Matrix.nonsing_inv_mul S hSdet]
      _ = (S⁻¹ * B).mulVec s.ofLp := by
            rw [mul_one]
  simpa [Matrix.ofLp_toLpLin (p := (2 : ENNReal)) (q := (2 : ENNReal)), Matrix.mulVec_mulVec,
    Matrix.mul_assoc]
    using hmul

/-- Helper for Chapter05 Theorem 5.4.16: applying a nonsingular matrix after its inverse
Euclidean action recovers the original vector. -/
theorem toEuclideanLin_inverse_cancel_right
    (M : Matrix (Fin n) (Fin n) ℝ)
    (hMdet : IsUnit M.det)
    (s : Point) :
    Matrix.toEuclideanLin M (Matrix.toEuclideanLin M⁻¹ s) = s := by
  -- Apply `ofLp` once so the cancellation becomes the matrix identity `M * M⁻¹ = 1`.
  apply WithLp.ofLp_injective
  have hmul :
      (M * M⁻¹).mulVec s.ofLp = (1 : Matrix (Fin n) (Fin n) ℝ).mulVec s.ofLp := by
    simpa using
      congrArg (fun A : Matrix (Fin n) (Fin n) ℝ ↦ A.mulVec s.ofLp)
        (Matrix.mul_nonsing_inv_cancel_right
          (A := M)
          (B := (1 : Matrix (Fin n) (Fin n) ℝ))
          hMdet)
  simpa [Matrix.ofLp_toLpLin (p := (2 : ENNReal)) (q := (2 : ENNReal)), Matrix.mulVec_mulVec]
    using hmul

/-- Helper for Chapter05 Theorem 5.4.16: applying the inverse matrix to its forward Euclidean
action also recovers the original vector. -/
theorem inverseToEuclideanLin_cancel_left
    (M : Matrix (Fin n) (Fin n) ℝ)
    (hMdet : IsUnit M.det)
    (s : Point) :
    Matrix.toEuclideanLin M⁻¹ (Matrix.toEuclideanLin M s) = s := by
  -- Apply `ofLp` once so the inverse relation becomes the matrix identity `M⁻¹ * M = 1`.
  apply WithLp.ofLp_injective
  have hmul :
      (M⁻¹ * M).mulVec s.ofLp = (1 : Matrix (Fin n) (Fin n) ℝ).mulVec s.ofLp := by
    simpa using
      congrArg (fun A : Matrix (Fin n) (Fin n) ℝ ↦ A.mulVec s.ofLp)
        (Matrix.nonsing_inv_mul M hMdet)
  simpa [Matrix.ofLp_toLpLin (p := (2 : ENNReal)) (q := (2 : ENNReal)), Matrix.mulVec_mulVec]
    using hmul

/-- Helper for Chapter05 Theorem 5.4.16: Euclidean matrix actions compose by matrix
multiplication. -/
theorem toEuclideanLin_mul_apply
    (A B : Matrix (Fin n) (Fin n) ℝ)
    (z : Point) :
    Matrix.toEuclideanLin (A * B) z =
      Matrix.toEuclideanLin A (Matrix.toEuclideanLin B z) := by
  -- Apply `ofLp` once so matrix composition becomes the standard `mulVec` composition formula.
  apply WithLp.ofLp_injective
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]

/-- Helper for Chapter05 Theorem 5.4.16: the left rank-one projector from the compact BFGS
formula acts on a test vector by subtracting the corresponding rank-one correction. -/
theorem rankOneProjector_apply
    (s y z : Point)
    (ρ : ℝ) :
    Matrix.toEuclideanLin (1 - ρ • Matrix.vecMulVec s y) z =
      z - (ρ * dotProduct y z) • s := by
  -- Expand the matrix action coordinatewise and collapse the outer product on `z`.
  ext i
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.vecMulVec_mulVec, dotProduct,
    sub_eq_add_neg]
  ring

/-- Helper for Chapter05 Theorem 5.4.16: a scaled rank-one self-outer-product acts by the
expected scalar multiple of the stored vector. -/
theorem scaledVecMulVecSelf_apply
    (s z : Point)
    (ρ : ℝ) :
    Matrix.toEuclideanLin (ρ • Matrix.vecMulVec s s) z =
      (ρ * dotProduct s z) • s := by
  -- Evaluate the scaled outer product on `z` and collect the common scalar factor.
  ext i
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.vecMulVec_mulVec, dotProduct]
  ring

/-- Helper for Chapter05 Theorem 5.4.16: a rank-one outer product acts by pairing the test
vector with the right factor and scaling the left factor. -/
theorem vecMulVec_apply
    (u v z : Point) :
    Matrix.toEuclideanLin (Matrix.vecMulVec u v) z =
      (dotProduct v z) • u := by
  -- Evaluate the outer product on `z` coordinatewise and collapse the resulting dot product.
  ext i
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.vecMulVec_mulVec, dotProduct]
  ring

/-- Helper for Chapter05 Theorem 5.4.16: in the symmetric matrix setting, the Hessian-side BFGS
sandwich is the rank-one outer product of `B s` with itself. -/
theorem symmetricSandwich_eq_rankOneOfMulVec_local
    (B : Matrix (Fin n) (Fin n) ℝ)
    (hB : Matrix.IsSymm B)
    (s : Point) :
    B * Matrix.vecMulVec s s * B =
      Matrix.vecMulVec (Matrix.toEuclideanLin B s) (Matrix.toEuclideanLin B s) := by
  have hVecMul : Matrix.vecMul s.ofLp B = Matrix.toEuclideanLin B s := by
    simpa [hB.eq] using Matrix.vecMul_transpose B s
  -- Rewrite both row factors through symmetry, then collapse the rank-one products.
  calc
    B * Matrix.vecMulVec s s * B
        = Matrix.vecMulVec (Matrix.toEuclideanLin B s) s * B := by
            simp [Matrix.mul_vecMulVec, Matrix.toEuclideanLin, Matrix.toLpLin_apply]
    _ = Matrix.vecMulVec (Matrix.toEuclideanLin B s) (Matrix.vecMul s.ofLp B) := by
          rw [Matrix.vecMulVec_mul]
    _ = Matrix.vecMulVec (Matrix.toEuclideanLin B s) (Matrix.toEuclideanLin B s) := by
          rw [hVecMul]

/-- Helper for Chapter05 Theorem 5.4.16: if `B` acts as a left inverse of `H`, then one
Hessian-side BFGS update composed with the matching inverse-side BFGS update still acts as the
identity. -/
theorem bfgsHessianUpdate_comp_bfgsInverseUpdate_apply_local
    (B H : Matrix (Fin n) (Fin n) ℝ)
    (s y z : Point)
    (hB : B.PosDef)
    (hLeftInv : ∀ u : Point, Matrix.toEuclideanLin B (Matrix.toEuclideanLin H u) = u)
    (hcurv : 0 < dotProduct s y) :
    Matrix.toEuclideanLin (bfgsHessianUpdate B s y)
      (Matrix.toEuclideanLin (bfgsInverseUpdate H s y) z) = z := by
  let ρ : ℝ := (dotProduct s y)⁻¹
  let α : ℝ := ρ * dotProduct s z
  let q : Point := z - α • y
  let r : Point := Matrix.toEuclideanLin H q
  let β : ℝ := ρ * dotProduct y r
  have hBsymm : B.IsSymm := by
    simpa using hB.isHermitian
  have hs_ne : s ≠ 0 := by
    intro hs_zero
    simpa [hs_zero] using hcurv.ne'
  have hsBs_pos : 0 < dotProduct s (Matrix.toEuclideanLin B s) := by
    have hs_ne' : s.1 ≠ 0 := by
      simpa using hs_ne
    simpa [dotProduct] using hB.dotProduct_mulVec_pos hs_ne'
  have hq :
      Matrix.toEuclideanLin (1 - ρ • Matrix.vecMulVec y s) z = q := by
    -- The right compact projector removes the `y` component measured against `s`.
    simpa only [q, α] using rankOneProjector_apply y s z ρ
  have hr :
      Matrix.toEuclideanLin H (Matrix.toEuclideanLin (1 - ρ • Matrix.vecMulVec y s) z) = r := by
    -- The intermediate vector `r` is the seed inverse matrix applied to the projected vector.
    simpa only [q, r] using congrArg (Matrix.toEuclideanLin H) hq
  have hleft :
      Matrix.toEuclideanLin (1 - ρ • Matrix.vecMulVec s y) r = r - β • s := by
    -- The left compact projector contributes the forward correction coefficient `β`.
    simpa only [β] using rankOneProjector_apply s y r ρ
  have hright :
      Matrix.toEuclideanLin (ρ • Matrix.vecMulVec s s) z = α • s := by
    -- The rank-one secant term contributes the remaining `α • s`.
    simpa only [α] using scaledVecMulVecSelf_apply s z ρ
  have hSeedLeftInv : Matrix.toEuclideanLin B r = q := by
    -- Reuse the seed inverse relation at the projected vector `q`.
    simpa [r] using hLeftInv q
  have hBs_r :
      dotProduct (Matrix.toEuclideanLin B s) r = dotProduct s q := by
    -- Move the `B` action across the dot product and then collapse with the seed left inverse.
    calc
      dotProduct (Matrix.toEuclideanLin B s) r
          = dotProduct r (Matrix.toEuclideanLin B s) := by rw [dotProduct_comm]
      _ = dotProduct s (Matrix.toEuclideanLin B.transpose r) := by
            simpa [Matrix.toEuclideanLin_apply] using
              (Matrix.dotProduct_transpose_mulVec B s r).symm
      _ = dotProduct s (Matrix.toEuclideanLin B r) := by
            simpa [hBsymm.eq]
      _ = dotProduct s q := by rw [hSeedLeftInv]
  have hBs_r_zero :
      dotProduct (Matrix.toEuclideanLin B s) r = 0 := by
    have hα_mul : α * dotProduct s y = dotProduct s z := by
      dsimp [α, ρ]
      field_simp [hcurv.ne']
    calc
      dotProduct (Matrix.toEuclideanLin B s) r = dotProduct s q := hBs_r
      _ = dotProduct s z - α * dotProduct s y := by
            simp [q, dotProduct_sub, dotProduct_smul, dotProduct_comm]
      _ = 0 := by
            rw [hα_mul]
            ring
  have hInvApply :
      Matrix.toEuclideanLin (bfgsInverseUpdate H s y) z = r + (α - β) • s := by
    -- Expand the compact inverse BFGS update once and identify its projector pieces.
    calc
      Matrix.toEuclideanLin (bfgsInverseUpdate H s y) z
          = Matrix.toEuclideanLin
              ((1 - ρ • Matrix.vecMulVec s y) * H * (1 - ρ • Matrix.vecMulVec y s))
              z +
            Matrix.toEuclideanLin (ρ • Matrix.vecMulVec s s) z := by
              simp only [bfgsInverseUpdate, ρ, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
                Matrix.add_mulVec, Matrix.smul_mulVec, WithLp.toLp_add]
      _ = Matrix.toEuclideanLin (1 - ρ • Matrix.vecMulVec s y)
              (Matrix.toEuclideanLin H (Matrix.toEuclideanLin (1 - ρ • Matrix.vecMulVec y s) z)) +
            α • s := by
              rw [hright]
              simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec,
                Matrix.mul_assoc]
      _ = (r - β • s) + α • s := by rw [hr, hleft]
      _ = r + (α - β) • s := by
            calc
              (r - β • s) + α • s = α • s + (r + -(β • s)) := by
                  simp [sub_eq_add_neg, add_assoc, add_left_comm, add_comm]
              _ = r + (α • s + -(β • s)) := by
                    simp [add_assoc, add_left_comm, add_comm]
              _ = r + (α • s + -β • s) := by simp
              _ = r + (α + -β) • s := by rw [add_smul]
              _ = r + (α - β) • s := by simp [sub_eq_add_neg]
  have hRankOneTerm :
      Matrix.toEuclideanLin ((dotProduct y s)⁻¹ • Matrix.vecMulVec y y)
        (r + (α - β) • s) = α • y := by
    -- The Hessian-side rank-one term contributes exactly the forward coefficient `α`.
    rw [scaledVecMulVecSelf_apply]
    have hcoeff :
        (dotProduct y s)⁻¹ * dotProduct y (r + (α - β) • s) = α := by
      have hys : dotProduct y s = dotProduct s y := by rw [dotProduct_comm]
      have hys_ne : dotProduct y s ≠ 0 := by simpa [hys] using hcurv.ne'
      have hβEq : (dotProduct y s)⁻¹ * dotProduct y r = β := by
        dsimp [β, ρ]
        rw [hys]
      have hcancel : (dotProduct y s)⁻¹ * dotProduct y s = 1 := by
        field_simp [hys_ne]
      calc
        (dotProduct y s)⁻¹ * dotProduct y (r + (α - β) • s)
            = (dotProduct y s)⁻¹ * (dotProduct y r + (α - β) * dotProduct y s) := by
                simp [dotProduct_add, dotProduct_smul, smul_eq_mul]
        _ = (dotProduct y s)⁻¹ * dotProduct y r +
              ((dotProduct y s)⁻¹ * dotProduct y s) * (α - β) := by ring
        _ = β + (α - β) := by rw [hβEq, hcancel, one_mul]
        _ = α := by ring
    simpa using congrArg (fun t : ℝ ↦ t • y) hcoeff
  have hSandwichTerm :
      Matrix.toEuclideanLin
          ((dotProduct s (Matrix.toEuclideanLin B s))⁻¹ • (B * Matrix.vecMulVec s s * B))
          (r + (α - β) • s) =
        (α - β) • Matrix.toEuclideanLin B s := by
    -- The Hessian-side sandwich only sees the final `s` component because the `r` part is
    -- orthogonal to `B s`.
    have hdot :
        dotProduct (Matrix.toEuclideanLin B s) (r + (α - β) • s) =
          (α - β) * dotProduct s (Matrix.toEuclideanLin B s) := by
      calc
        dotProduct (Matrix.toEuclideanLin B s) (r + (α - β) • s)
            = dotProduct (Matrix.toEuclideanLin B s) r +
                (α - β) * dotProduct (Matrix.toEuclideanLin B s) s := by
                  simp [dotProduct_add, dotProduct_smul]
        _ = (α - β) * dotProduct s (Matrix.toEuclideanLin B s) := by
              rw [hBs_r_zero, zero_add, dotProduct_comm]
    calc
      Matrix.toEuclideanLin
          ((dotProduct s (Matrix.toEuclideanLin B s))⁻¹ • (B * Matrix.vecMulVec s s * B))
          (r + (α - β) • s)
          =
        Matrix.toEuclideanLin
          ((dotProduct s (Matrix.toEuclideanLin B s))⁻¹ •
            Matrix.vecMulVec (Matrix.toEuclideanLin B s) (Matrix.toEuclideanLin B s))
          (r + (α - β) • s) := by
            rw [symmetricSandwich_eq_rankOneOfMulVec_local B hBsymm s]
      _ = (α - β) • Matrix.toEuclideanLin B s := by
            rw [scaledVecMulVecSelf_apply]
            have hcoeff :
                (dotProduct s (Matrix.toEuclideanLin B s))⁻¹ *
                    dotProduct (Matrix.toEuclideanLin B s) (r + (α - β) • s) = α - β := by
              rw [hdot]
              field_simp [hsBs_pos.ne']
            simpa using congrArg (fun t : ℝ ↦ t • Matrix.toEuclideanLin B s) hcoeff
  -- Expand the Hessian-side update once and cancel the matched secant correction terms.
  calc
    Matrix.toEuclideanLin (bfgsHessianUpdate B s y)
        (Matrix.toEuclideanLin (bfgsInverseUpdate H s y) z)
        = Matrix.toEuclideanLin (bfgsHessianUpdate B s y) (r + (α - β) • s) := by
            rw [hInvApply]
    _ = Matrix.toEuclideanLin B (r + (α - β) • s) +
          Matrix.toEuclideanLin ((dotProduct y s)⁻¹ • Matrix.vecMulVec y y)
            (r + (α - β) • s) -
          Matrix.toEuclideanLin
            ((dotProduct s (Matrix.toEuclideanLin B s))⁻¹ • (B * Matrix.vecMulVec s s * B))
            (r + (α - β) • s) := by
              simp [bfgsHessianUpdate, sub_eq_add_neg]
    _ = (q + (α - β) • Matrix.toEuclideanLin B s) + α • y -
          (α - β) • Matrix.toEuclideanLin B s := by
            rw [LinearMap.map_add, LinearMap.map_smul, hSeedLeftInv, hRankOneTerm, hSandwichTerm]
    _ = q + α • y := by abel
    _ = z := by simp [q]

/-- Helper for Chapter05 Theorem 5.4.16: pairing a matrix action against a second vector moves
the matrix to the transpose side of the Euclidean dot product. -/
theorem dotProduct_toEuclideanLin_eq_transpose
    (A : Matrix (Fin n) (Fin n) ℝ)
    (u v : Point) :
    dotProduct (Matrix.toEuclideanLin A u) v =
      dotProduct u (Matrix.toEuclideanLin A.transpose v) := by
  -- Expand both pairings to the same finite sum over matrix entries.
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Finset.mul_sum,
    mul_assoc, mul_left_comm, mul_comm]
  rw [Finset.sum_comm]

/-- Helper for Chapter05 Theorem 5.4.16: a symmetric invertible weight preserves the secant
pairing after transporting one vector by `S` and the other by `S⁻¹`. -/
theorem dotProduct_weightedStep_weightedSecant_eq
    {S : Matrix (Fin n) (Fin n) ℝ}
    (hSdet : IsUnit S.det)
    (hSsymm : S.IsSymm)
    (s y : Point) :
    dotProduct (Matrix.toEuclideanLin S s) (Matrix.toEuclideanLin S⁻¹ y) =
      dotProduct s y := by
  have hCancel :
      Matrix.toEuclideanLin S (Matrix.toEuclideanLin S⁻¹ y) = y := by
    apply WithLp.ofLp_injective
    have hmul :
        (S * S⁻¹).mulVec y.ofLp = (1 : Matrix (Fin n) (Fin n) ℝ).mulVec y.ofLp := by
      simpa using
        congrArg (fun A : Matrix (Fin n) (Fin n) ℝ ↦ A.mulVec y.ofLp)
          (Matrix.mul_nonsing_inv_cancel_right (A := S) (B := (1 : Matrix (Fin n) (Fin n) ℝ))
            hSdet)
    simpa [Matrix.ofLp_toLpLin (p := (2 : ENNReal)) (q := (2 : ENNReal)), Matrix.mulVec_mulVec]
      using hmul
  calc
    dotProduct (Matrix.toEuclideanLin S s) (Matrix.toEuclideanLin S⁻¹ y)
        = dotProduct s (Matrix.toEuclideanLin S.transpose (Matrix.toEuclideanLin S⁻¹ y)) := by
            rw [dotProduct_toEuclideanLin_eq_transpose]
    _ = dotProduct s (Matrix.toEuclideanLin S (Matrix.toEuclideanLin S⁻¹ y)) := by
          rw [hSsymm.eq]
    _ = dotProduct s y := by
          rw [hCancel]

/-- Helper for Chapter05 Theorem 5.4.16: a symmetric matrix can be moved from the left input of
the Euclidean dot product to the right input. -/
theorem dotProduct_toEuclideanLin_eq_of_symm
    {M : Matrix (Fin n) (Fin n) ℝ}
    (hMsymm : M.IsSymm)
    (u v : Point) :
    dotProduct (Matrix.toEuclideanLin M u) v =
      dotProduct u (Matrix.toEuclideanLin M v) := by
  -- Rewrite the left action through the transpose and then use symmetry.
  calc
    dotProduct (Matrix.toEuclideanLin M u) v
        = dotProduct u (Matrix.toEuclideanLin M.transpose v) := by
            rw [dotProduct_toEuclideanLin_eq_transpose]
    _ = dotProduct u (Matrix.toEuclideanLin M v) := by
          rw [hMsymm.eq]

/-- Helper for Chapter05 Theorem 5.4.16: conjugating the rank-one projector `s yᵀ` by the
fixed symmetric weight `S` yields the weighted projector built from `S s` and `S⁻¹ y`. -/
theorem vecMulVec_weightedStep_weightedSecant_conj
    {S : Matrix (Fin n) (Fin n) ℝ}
    (hSdet : IsUnit S.det)
    (hSsymm : S.IsSymm)
    (s y : Point) :
    Matrix.vecMulVec (Matrix.toEuclideanLin S s) (Matrix.toEuclideanLin S⁻¹ y) =
      S * Matrix.vecMulVec s y * S⁻¹ := by
  have hSinvSymm : (S⁻¹).IsSymm := by
    -- Symmetry is preserved by inversion.
    have hSinvTrans : (S⁻¹).transpose = S⁻¹ := by
      simpa [hSsymm.eq] using (Matrix.transpose_nonsing_inv (A := S))
    exact hSinvTrans
  apply Matrix.toEuclideanLin.injective
  ext z i
  exact congrArg (fun v : Point ↦ v i) <| by
    -- Compare both actions on an arbitrary test vector after moving the symmetric weight
    -- across the dot product once.
    calc
      Matrix.toEuclideanLin
          (Matrix.vecMulVec (Matrix.toEuclideanLin S s) (Matrix.toEuclideanLin S⁻¹ y)) z
          = (dotProduct (Matrix.toEuclideanLin S⁻¹ y) z) • Matrix.toEuclideanLin S s := by
              rw [vecMulVec_apply]
      _ = (dotProduct y (Matrix.toEuclideanLin S⁻¹ z)) • Matrix.toEuclideanLin S s := by
            rw [dotProduct_toEuclideanLin_eq_of_symm hSinvSymm]
      _ = Matrix.toEuclideanLin S
            ((dotProduct y (Matrix.toEuclideanLin S⁻¹ z)) • s) := by
              rw [LinearMap.map_smul]
      _ = Matrix.toEuclideanLin S
            (Matrix.toEuclideanLin (Matrix.vecMulVec s y) (Matrix.toEuclideanLin S⁻¹ z)) := by
              rw [vecMulVec_apply]
      _ = Matrix.toEuclideanLin (S * Matrix.vecMulVec s y * S⁻¹) z := by
            rw [toEuclideanLin_mul_apply, toEuclideanLin_mul_apply]

/-- Helper for Chapter05 Theorem 5.4.16: conjugating the rank-one projector `y sᵀ` by the
fixed symmetric weight `S` yields the weighted projector built from `S⁻¹ y` and `S s`. -/
theorem vecMulVec_weightedSecant_weightedStep_conj
    {S : Matrix (Fin n) (Fin n) ℝ}
    (hSdet : IsUnit S.det)
    (hSsymm : S.IsSymm)
    (s y : Point) :
    Matrix.vecMulVec (Matrix.toEuclideanLin S⁻¹ y) (Matrix.toEuclideanLin S s) =
      S⁻¹ * Matrix.vecMulVec y s * S := by
  have hSinvSymm : (S⁻¹).IsSymm := by
    -- Symmetry is preserved by inversion.
    have hSinvTrans : (S⁻¹).transpose = S⁻¹ := by
      simpa [hSsymm.eq] using (Matrix.transpose_nonsing_inv (A := S))
    exact hSinvTrans
  apply Matrix.toEuclideanLin.injective
  ext z i
  exact congrArg (fun v : Point ↦ v i) <| by
    -- Compare both actions on an arbitrary test vector after moving the symmetric weight
    -- across the dot product once.
    calc
      Matrix.toEuclideanLin
          (Matrix.vecMulVec (Matrix.toEuclideanLin S⁻¹ y) (Matrix.toEuclideanLin S s)) z
          = (dotProduct (Matrix.toEuclideanLin S s) z) • Matrix.toEuclideanLin S⁻¹ y := by
              rw [vecMulVec_apply]
      _ = (dotProduct s (Matrix.toEuclideanLin S z)) • Matrix.toEuclideanLin S⁻¹ y := by
            rw [dotProduct_toEuclideanLin_eq_of_symm hSsymm]
      _ = Matrix.toEuclideanLin S⁻¹
            ((dotProduct s (Matrix.toEuclideanLin S z)) • y) := by
              rw [LinearMap.map_smul]
      _ = Matrix.toEuclideanLin S⁻¹
            (Matrix.toEuclideanLin (Matrix.vecMulVec y s) (Matrix.toEuclideanLin S z)) := by
              rw [vecMulVec_apply]
      _ = Matrix.toEuclideanLin (S⁻¹ * Matrix.vecMulVec y s * S) z := by
            rw [toEuclideanLin_mul_apply, toEuclideanLin_mul_apply]

/-- Helper for Chapter05 Theorem 5.4.16: conjugating the self-outer-product `s sᵀ` by the
fixed symmetric weight `S` yields the weighted self-outer-product of `S s`. -/
theorem vecMulVec_weightedStep_self_conj
    {S : Matrix (Fin n) (Fin n) ℝ}
    (hSdet : IsUnit S.det)
    (hSsymm : S.IsSymm)
    (s : Point) :
    Matrix.vecMulVec (Matrix.toEuclideanLin S s) (Matrix.toEuclideanLin S s) =
      S * Matrix.vecMulVec s s * S := by
  apply Matrix.toEuclideanLin.injective
  ext z i
  exact congrArg (fun v : Point ↦ v i) <| by
    -- Compare both actions on an arbitrary test vector after moving the symmetric weight
    -- across the dot product once.
    calc
      Matrix.toEuclideanLin
          (Matrix.vecMulVec (Matrix.toEuclideanLin S s) (Matrix.toEuclideanLin S s)) z
          = (dotProduct (Matrix.toEuclideanLin S s) z) • Matrix.toEuclideanLin S s := by
              rw [vecMulVec_apply]
      _ = (dotProduct s (Matrix.toEuclideanLin S z)) • Matrix.toEuclideanLin S s := by
            rw [dotProduct_toEuclideanLin_eq_of_symm hSsymm]
      _ = Matrix.toEuclideanLin S
            ((dotProduct s (Matrix.toEuclideanLin S z)) • s) := by
              rw [LinearMap.map_smul]
      _ = Matrix.toEuclideanLin S
            (Matrix.toEuclideanLin (Matrix.vecMulVec s s) (Matrix.toEuclideanLin S z)) := by
              rw [vecMulVec_apply]
      _ = Matrix.toEuclideanLin (S * Matrix.vecMulVec s s * S) z := by
            rw [toEuclideanLin_mul_apply, toEuclideanLin_mul_apply]

/-- Helper for Chapter05 Theorem 5.4.16: a fixed invertible weight collapses a mixed
`S`/`S⁻¹` triple product to the single conjugation spelling `S * (A * H * C) * S`. -/
theorem weightedConjugation_mul_middle
    {S A H C : Matrix (Fin n) (Fin n) ℝ}
    (hSdet : IsUnit S.det) :
    (S * A * S⁻¹) * (S * H * S) * (S⁻¹ * C * S) =
      S * (A * H * C) * S := by
  have hSinvS : S⁻¹ * S = (1 : Matrix (Fin n) (Fin n) ℝ) := by
    -- The inner `S⁻¹ * S` pair cancels because the fixed weight is invertible.
    simpa using Matrix.nonsing_inv_mul S hSdet
  have hSSinv : S * S⁻¹ = (1 : Matrix (Fin n) (Fin n) ℝ) := by
    -- The outer `S * S⁻¹` pair cancels for the same reason.
    simpa using
      Matrix.mul_nonsing_inv_cancel_right
        (A := S) (B := (1 : Matrix (Fin n) (Fin n) ℝ)) hSdet
  -- Collapse the two inverse pairs one at a time so the product stays in the single
  -- `S * _ * S` spelling world.
  calc
    (S * A * S⁻¹) * (S * H * S) * (S⁻¹ * C * S)
        = (((S * A) * S⁻¹) * (S * H * S)) * (S⁻¹ * C * S) := by
            simp [Matrix.mul_assoc]
    _ = ((S * A) * (S⁻¹ * (S * H * S))) * (S⁻¹ * C * S) := by
          simp [Matrix.mul_assoc]
    _ = ((S * A) * ((S⁻¹ * S) * H * S)) * (S⁻¹ * C * S) := by
          simp [Matrix.mul_assoc]
    _ = ((S * A) * (H * S)) * (S⁻¹ * C * S) := by
          rw [hSinvS]
          simp [Matrix.mul_assoc]
    _ = (S * (A * H) * S) * (S⁻¹ * C * S) := by
          simp [Matrix.mul_assoc]
    _ = (S * (A * H)) * (S * (S⁻¹ * C * S)) := by
          simp [Matrix.mul_assoc]
    _ = (S * (A * H)) * ((S * S⁻¹) * C * S) := by
          simp [Matrix.mul_assoc]
    _ = (S * (A * H)) * (C * S) := by
          rw [hSSinv]
          simp [Matrix.mul_assoc]
    _ = S * (A * H * C) * S := by
          simp [Matrix.mul_assoc]

/-- Helper for Chapter05 Theorem 5.4.16: the inverse-form BFGS update is equivariant under the
fixed square-root change of variables `H ↦ S H S`, `s ↦ S s`, and `y ↦ S⁻¹ y`. -/
theorem bfgsInverseUpdate_conjugate_weighted
    {S H : Matrix (Fin n) (Fin n) ℝ}
    (hSdet : IsUnit S.det)
    (hSsymm : S.IsSymm)
    (s y : Point) :
    bfgsInverseUpdate
        (S * H * S)
        (Matrix.toEuclideanLin S s)
        (Matrix.toEuclideanLin S⁻¹ y) =
      S * bfgsInverseUpdate H s y * S := by
  have hSinvS : S⁻¹ * S = (1 : Matrix (Fin n) (Fin n) ℝ) := by
    -- The weighted change of variables is invertible, so the inverse pair cancels outright.
    simpa using Matrix.nonsing_inv_mul S hSdet
  have hSSinv : S * S⁻¹ = (1 : Matrix (Fin n) (Fin n) ℝ) := by
    -- The reverse cancellation lets the conjugation bridge simplify two-factor products too.
    simpa using
      Matrix.mul_nonsing_inv_cancel_right
        (A := S) (B := (1 : Matrix (Fin n) (Fin n) ℝ)) hSdet
  have hWeightedDen :
      dotProduct (Matrix.toEuclideanLin S s) (Matrix.toEuclideanLin S⁻¹ y) =
        dotProduct s y :=
    dotProduct_weightedStep_weightedSecant_eq hSdet hSsymm s y
  have hWeightedAction :
      Matrix.toEuclideanLin (S * H * S) (Matrix.toEuclideanLin S⁻¹ y) =
        Matrix.toEuclideanLin S (Matrix.toEuclideanLin H y) := by
    -- Route correction: keep the Hessian action in the `S * _ * S` spelling world and cancel
    -- the inner `S ∘ S⁻¹` transport once.
    calc
      Matrix.toEuclideanLin (S * H * S) (Matrix.toEuclideanLin S⁻¹ y)
          = Matrix.toEuclideanLin S
              (Matrix.toEuclideanLin H
                (Matrix.toEuclideanLin S (Matrix.toEuclideanLin S⁻¹ y))) := by
                  rw [toEuclideanLin_mul_apply, toEuclideanLin_mul_apply]
      _ = Matrix.toEuclideanLin S (Matrix.toEuclideanLin H y) := by
            rw [toEuclideanLin_inverse_cancel_right S hSdet y]
  have hWeightedNumerator :
      dotProduct (Matrix.toEuclideanLin S⁻¹ y)
          (Matrix.toEuclideanLin (S * H * S) (Matrix.toEuclideanLin S⁻¹ y)) =
        dotProduct y (Matrix.toEuclideanLin H y) := by
    -- Move the weighted Hessian action back to the original coordinates before comparing the
    -- scalar BFGS coefficient.
    calc
      dotProduct (Matrix.toEuclideanLin S⁻¹ y)
          (Matrix.toEuclideanLin (S * H * S) (Matrix.toEuclideanLin S⁻¹ y))
          =
        dotProduct (Matrix.toEuclideanLin S⁻¹ y)
          (Matrix.toEuclideanLin S (Matrix.toEuclideanLin H y)) := by
            rw [hWeightedAction]
      _ =
        dotProduct (Matrix.toEuclideanLin S (Matrix.toEuclideanLin H y))
          (Matrix.toEuclideanLin S⁻¹ y) := by
            rw [dotProduct_comm]
      _ = dotProduct (Matrix.toEuclideanLin H y) y := by
            rw [dotProduct_weightedStep_weightedSecant_eq hSdet hSsymm
              (Matrix.toEuclideanLin H y) y]
      _ = dotProduct y (Matrix.toEuclideanLin H y) := by
            rw [dotProduct_comm]
  have hConjLeft :
      (S * Matrix.vecMulVec s y * S⁻¹) * (S * H * S) =
        S * (Matrix.vecMulVec s y * H) * S := by
    -- Specialize the three-factor bridge with `C = 1` to collapse the left transported term.
    simpa [Matrix.mul_assoc, hSinvS] using
      (weightedConjugation_mul_middle
        (S := S) (A := Matrix.vecMulVec s y) (H := H)
        (C := (1 : Matrix (Fin n) (Fin n) ℝ)) hSdet)
  have hConjRight :
      (S * H * S) * (S⁻¹ * Matrix.vecMulVec y s * S) =
        S * (H * Matrix.vecMulVec y s) * S := by
    -- Specialize the same bridge with `A = 1` to collapse the right transported term.
    simpa [Matrix.mul_assoc, hSSinv] using
      (weightedConjugation_mul_middle
        (S := S) (A := (1 : Matrix (Fin n) (Fin n) ℝ)) (H := H)
        (C := Matrix.vecMulVec y s) hSdet)
  -- Expand both inverse updates, rewrite the transported scalar coefficient back to the source
  -- secant data, and then normalize every transported rank-one term to `S * _ * S`.
  rw [bfgsInverseUpdate_eq_expandedForm, bfgsInverseUpdate_eq_expandedForm]
  rw [hWeightedDen, hWeightedNumerator]
  rw [vecMulVec_weightedStep_self_conj hSdet hSsymm s,
    vecMulVec_weightedStep_weightedSecant_conj hSdet hSsymm s y,
    vecMulVec_weightedSecant_weightedStep_conj hSdet hSsymm s y,
    hConjLeft, hConjRight]
  simpa [Matrix.mul_assoc, Matrix.mul_add, Matrix.add_mul, Matrix.smul_mul, Matrix.mul_smul,
    sub_eq_add_neg]

/-- Helper for Chapter05 Theorem 5.4.16: conjugating by an invertible square-root weight
turns matrix inversion into the expected `S⁻¹ H⁻¹ S⁻¹` formula. -/
theorem matrix_inverse_conjugate_squareRootCoordinates
    {S H : Matrix (Fin n) (Fin n) ℝ}
    (hSdet : IsUnit S.det)
    (hHdet : IsUnit H.det) :
    (S * H * S)⁻¹ = S⁻¹ * H⁻¹ * S⁻¹ := by
  -- Prove the candidate right inverse directly; the two `S * S⁻¹` cancellations are the only
  -- nontrivial matrix-algebra step.
  have hcancelS : (S * H) * S * S⁻¹ = S * H := by
    exact Matrix.mul_nonsing_inv_cancel_right (A := S) (B := S * H) hSdet
  have hcancelH : S * H * H⁻¹ = S := by
    simpa [Matrix.mul_assoc] using
      Matrix.mul_nonsing_inv_cancel_right (A := H) (B := S) hHdet
  have hcancelS' : S * S⁻¹ = (1 : Matrix (Fin n) (Fin n) ℝ) := by
    simpa using
      Matrix.mul_nonsing_inv_cancel_right
        (A := S) (B := (1 : Matrix (Fin n) (Fin n) ℝ)) hSdet
  apply Matrix.inv_eq_right_inv
  calc
    (S * H * S) * (S⁻¹ * H⁻¹ * S⁻¹)
        = ((S * H) * S * S⁻¹) * H⁻¹ * S⁻¹ := by
            simp [Matrix.mul_assoc]
    _ = (S * H) * H⁻¹ * S⁻¹ := by rw [hcancelS]
    _ = S * S⁻¹ := by rw [hcancelH]
    _ = 1 := hcancelS'

/-- Helper for Chapter05 Theorem 5.4.16: in the symmetric matrix setting, the Hessian-form BFGS
update is exactly the DFP inverse update with the secant data swapped. -/
theorem bfgsHessianUpdate_eq_dfpInverseUpdate_swapped
    (B : Matrix (Fin n) (Fin n) ℝ)
    (hB : B.IsSymm)
    (s y : Point) :
    bfgsHessianUpdate B s y = dfpInverseUpdate B y s := by
  -- Route correction: expose the symmetric BFGS/DFP duality as a named local bridge so the
  -- remaining weighted-stage proof can rewrite owner-level updates instead of expanding both
  -- matrix formulas ad hoc.
  simpa [dfpInverseUpdate, Matrix.toEuclideanLin, Matrix.toLpLin_apply, dotProduct_comm] using
    bfgsHessianUpdate_eq_explicitBase B hB s y

/-- Helper for Chapter05 Theorem 5.4.16: a positive-definite inverse-side BFGS update and the
matching Hessian-side BFGS update are exact inverses. -/
theorem bfgsInverseUpdate_inv_eq_bfgsHessianUpdate_local
    (H : Matrix (Fin n) (Fin n) ℝ)
    (hH : H.PosDef)
    (s y : Point)
    (hcurv : 0 < dotProduct s y) :
    (bfgsInverseUpdate H s y)⁻¹ = bfgsHessianUpdate H⁻¹ s y := by
  have hDet : IsUnit H.det :=
    isUnit_iff_ne_zero.mpr (ne_of_gt hH.det_pos)
  have hMul :
      bfgsHessianUpdate H⁻¹ s y * bfgsInverseUpdate H s y =
        (1 : Matrix (Fin n) (Fin n) ℝ) := by
    apply Matrix.toEuclideanLin.injective
    ext z i
    -- Rewrite both updated owners through the swapped BFGS/DFP bridge and then use the one-step
    -- Hessian/inverse composition proved above.
    exact congrArg (fun v : Point ↦ v i) <|
      by
        simpa [toEuclideanLin_mul_apply, dotProduct_comm] using
          bfgsHessianUpdate_comp_bfgsInverseUpdate_apply_local
            H⁻¹
            H
            s
            y
            z
            hH.inv
            (fun u ↦ inverseToEuclideanLin_cancel_left H hDet u)
            hcurv
  exact Matrix.inv_eq_left_inv hMul

/-- Helper for Chapter05 Theorem 5.4.16: positive definiteness of the current Hessian model and
positive secant curvature propagate through the Hessian-form BFGS update. -/
theorem bfgsHessianUpdate_posDef_of_posDef_of_curvature
    (B : Matrix (Fin n) (Fin n) ℝ)
    (hB : B.PosDef)
    (s y : Point)
    (hcurv : 0 < dotProduct s y) :
    (bfgsHessianUpdate B s y).PosDef := by
  -- Rewrite the Hessian-side BFGS update once as the swapped DFP inverse update so the existing
  -- positive-definite DFP theorem can close the stage positivity without reopening the matrix
  -- algebra.
  have hBase : dfpInverseUpdate B y s = bfgsHessianUpdate B s y := by
    simpa [dfpInverseUpdate, Matrix.toEuclideanLin, Matrix.toLpLin_apply, dotProduct_comm] using
      (bfgsHessianUpdate_eq_explicitBase B hB.isHermitian s y).symm
  rw [← hBase]
  exact
    dfpInverseUpdate_posDef_of_posDef_of_curvature_local
      B hB y s (by simpa [dotProduct_comm] using hcurv)

/-- Helper for Chapter05 Theorem 5.4.16: one Hessian-form BFGS update raises the trace by at
most the source secant-ratio bound `M`. -/
theorem bfgsHessianUpdate_trace_le_add_of_secantRatioBound
    (B : Matrix (Fin n) (Fin n) ℝ)
    (hB : B.PosDef)
    (s y : Point)
    (M : ℝ)
    (hcurv : 0 < dotProduct s y)
    (hy : ‖y‖ ^ (2 : ℕ) / dotProduct s y ≤ M) :
    Matrix.trace (bfgsHessianUpdate B s y) ≤ Matrix.trace B + M := by
  -- The source trace estimate is a single-stage matrix fact, so keep it separate from the
  -- later weighted-tail bookkeeping.
  have hs_ne : s ≠ 0 := by
    intro hs_zero
    simpa [hs_zero] using hcurv.ne'
  have hs_ne' : s.1 ≠ 0 := by
    simpa using hs_ne
  have hsBs_pos : 0 < dotProduct s (Matrix.toEuclideanLin B s) := by
    -- Positive definiteness makes the subtractive BFGS denominator strictly positive.
    simpa [dotProduct] using hB.dotProduct_mulVec_pos hs_ne'
  have hBsSq :
      0 ≤ ‖Matrix.toEuclideanLin B s‖ ^ (2 : ℕ) / dotProduct s (Matrix.toEuclideanLin B s) := by
    exact div_nonneg (sq_nonneg ‖Matrix.toEuclideanLin B s‖) hsBs_pos.le
  have htrace :
      Matrix.trace (bfgsHessianUpdate B s y) =
        Matrix.trace B + ‖y‖ ^ (2 : ℕ) / dotProduct s y -
          ‖Matrix.toEuclideanLin B s‖ ^ (2 : ℕ) / dotProduct s (Matrix.toEuclideanLin B s) := by
    -- Expand the symmetric Hessian-side BFGS update once so the trace only sees the two
    -- rank-one correction scalars.
    rw [bfgsHessianUpdate_eq_explicitBase B hB.isHermitian s y]
    simp [sub_eq_add_neg, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_vecMulVec,
      EuclideanSpace.real_norm_sq_eq, dotProduct, div_eq_mul_inv, Matrix.toEuclideanLin,
      Matrix.toLpLin_apply]
    ring
  calc
    Matrix.trace (bfgsHessianUpdate B s y)
        = Matrix.trace B + ‖y‖ ^ (2 : ℕ) / dotProduct s y -
            ‖Matrix.toEuclideanLin B s‖ ^ (2 : ℕ) / dotProduct s (Matrix.toEuclideanLin B s) :=
      htrace
    _ ≤ Matrix.trace B + ‖y‖ ^ (2 : ℕ) / dotProduct s y := by
          linarith
    _ ≤ Matrix.trace B + M := by
          gcongr

/-- Helper for Chapter05 Theorem 5.4.16: the row-by-column contraction
`dotProduct (Matrix.vecMul s B) z` is the same scalar as `dotProduct s (B z)`. -/
theorem vecMul_dotProduct_toEuclideanLin
    (B : Matrix (Fin n) (Fin n) ℝ)
    (s z : Point) :
    dotProduct (Matrix.vecMul s B) z = dotProduct s (Matrix.toEuclideanLin B z) := by
  -- Rewrite the row-vector action through the canonical matrix dot-product identity.
  simpa [Matrix.vecMul, Matrix.toEuclideanLin, Matrix.toLpLin_apply, dotProduct] using
    (Matrix.dotProduct_mulVec s.ofLp B z.ofLp).symm

/-- Helper for Chapter05 Theorem 5.4.16: the Hessian-form BFGS update is a rank-two perturbation
`B + U * V`, which is the determinant-friendly normal form used in the weighted `ψ` step. -/
theorem bfgsHessianUpdate_eq_addMul_rankTwo_local
    (B : Matrix (Fin n) (Fin n) ℝ)
    (s y : Point) :
    let bs := Matrix.toEuclideanLin B s
    let U : Matrix (Fin n) (Fin 2) ℝ :=
      fun i j ↦ Fin.cases (y i) (fun _ ↦ bs i) j
    let V : Matrix (Fin 2) (Fin n) ℝ :=
      fun i j ↦
        Fin.cases
          ((dotProduct y s)⁻¹ * y j)
          (fun _ ↦ -((dotProduct s bs)⁻¹ * Matrix.vecMul s B j))
          i
    bfgsHessianUpdate B s y = B + U * V := by
  -- Expand the two-column/two-row perturbation entrywise and match the raw BFGS formula.
  dsimp
  ext i j
  simp [bfgsHessianUpdate, Matrix.mul_apply, Fin.sum_univ_two, sub_eq_add_neg,
    Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul,
    Matrix.vecMulVec_apply]
  have hcol :
      Fin.cases (y.ofLp i) (fun _ ↦ B.mulVec s.ofLp i) (1 : Fin 2) = B.mulVec s.ofLp i := rfl
  have hrow :
      Fin.cases
          ((y.ofLp ⬝ᵥ s.ofLp)⁻¹ * y.ofLp j)
          (fun _ ↦ -((s.ofLp ⬝ᵥ B.mulVec s.ofLp)⁻¹ * Matrix.vecMul s.ofLp B j))
          (1 : Fin 2) =
        -((s.ofLp ⬝ᵥ B.mulVec s.ofLp)⁻¹ * Matrix.vecMul s.ofLp B j) := rfl
  rw [hcol, hrow]
  ring_nf

/-- Helper for Chapter05 Theorem 5.4.16: under nonzero secant and curvature denominators, the
`2 × 2` determinant correction in the rank-two BFGS matrix lemma collapses to the
secant-curvature ratio. -/
theorem bfgsRankTwoDetCorrection_eq_secantRatio_local
    (B : Matrix (Fin n) (Fin n) ℝ)
    (hBdet : IsUnit B.det)
    (s y : Point)
    (hys : dotProduct y s ≠ 0)
    (hsbs : dotProduct s (Matrix.toEuclideanLin B s) ≠ 0) :
    let bs := Matrix.toEuclideanLin B s
    let U : Matrix (Fin n) (Fin 2) ℝ :=
      fun i j ↦ Fin.cases (y i) (fun _ ↦ bs i) j
    let V : Matrix (Fin 2) (Fin n) ℝ :=
      fun i j ↦
        Fin.cases
          ((dotProduct y s)⁻¹ * y j)
          (fun _ ↦ -((dotProduct s bs)⁻¹ * Matrix.vecMul s B j))
          i
    Matrix.det (1 + V * B⁻¹ * U) = dotProduct y s / dotProduct s bs := by
  let bs : Point := Matrix.toEuclideanLin B s
  let U : Matrix (Fin n) (Fin 2) ℝ :=
    fun i j ↦ Fin.cases (y i) (fun _ ↦ bs i) j
  let V : Matrix (Fin 2) (Fin n) ℝ :=
    fun i j ↦
      Fin.cases
        ((dotProduct y s)⁻¹ * y j)
        (fun _ ↦ -((dotProduct s bs)⁻¹ * Matrix.vecMul s B j))
        i
  change Matrix.det (1 + V * B⁻¹ * U) = dotProduct y s / dotProduct s bs
  have hInvBs : Matrix.toEuclideanLin (B⁻¹) bs = s := by
    -- The second column of `B⁻¹ * U` is the original step `s`.
    apply WithLp.ofLp_injective
    rw [Matrix.ofLp_toEuclideanLin_apply, Matrix.ofLp_toEuclideanLin_apply]
    simpa [bs] using
      congrArg
        (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M.mulVec s.ofLp)
        (Matrix.nonsing_inv_mul B hBdet)
  have hForwardInvY : Matrix.toEuclideanLin B (Matrix.toEuclideanLin (B⁻¹) y) = y := by
    -- The first column is controlled by the forward-after-inverse cancellation.
    apply WithLp.ofLp_injective
    have hmul :
        (B * B⁻¹).mulVec y.ofLp =
          (1 : Matrix (Fin n) (Fin n) ℝ).mulVec y.ofLp := by
      simpa using
        congrArg
          (fun A : Matrix (Fin n) (Fin n) ℝ ↦ A.mulVec y.ofLp)
          (Matrix.mul_nonsing_inv_cancel_right
            (A := B)
            (B := (1 : Matrix (Fin n) (Fin n) ℝ))
            hBdet)
    simpa [Matrix.ofLp_toLpLin (p := (2 : ENNReal)) (q := (2 : ENNReal)), Matrix.mulVec_mulVec]
      using hmul
  have hcol0 : ∀ i : Fin n, (B⁻¹ * U) i 0 = Matrix.toEuclideanLin (B⁻¹) y i := by
    intro i
    simp [U, Matrix.mul_apply, Matrix.mulVec, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
      dotProduct]
  have hcol1 : ∀ i : Fin n, (B⁻¹ * U) i 1 = s i := by
    intro i
    exact congrArg (fun z : Point ↦ z i) hInvBs
  have h01mul : (V * B⁻¹ * U) 0 1 = 1 := by
    -- The upper-right entry is `yᵀ (B⁻¹ B s) / (yᵀ s) = 1`.
    calc
      (V * B⁻¹ * U) 0 1 = ∑ i : Fin n, ((dotProduct y s)⁻¹ * y i) * s i := by
        rw [Matrix.mul_assoc, Matrix.mul_apply]
        refine Finset.sum_congr rfl ?_
        intro i _hi
        rw [hcol1 i]
        simp [V]
      _ = (dotProduct y s)⁻¹ * dotProduct y s := by
        rw [dotProduct, Finset.mul_sum]
        simp [mul_assoc]
      _ = 1 := by
        field_simp [hys]
  have h11mul : (V * B⁻¹ * U) 1 1 = -1 := by
    -- The lower-right entry is `-(sᵀ B)(B⁻¹ B s) / (sᵀ B s) = -1`.
    have hV1 (i : Fin n) : V 1 i = -((dotProduct s bs)⁻¹ * Matrix.vecMul s B i) := by
      rfl
    have hrow :
        dotProduct (Matrix.vecMul s B) s = dotProduct s bs := by
      simpa [bs] using vecMul_dotProduct_toEuclideanLin B s s
    calc
      (V * B⁻¹ * U) 1 1 = ∑ i : Fin n, (-(dotProduct s bs)⁻¹ * Matrix.vecMul s B i) * s i := by
            rw [Matrix.mul_assoc, Matrix.mul_apply]
            refine Finset.sum_congr rfl ?_
            intro i _hi
            rw [hcol1 i]
            rw [hV1]
            ring
      _ = ∑ i : Fin n, (-(dotProduct s bs)⁻¹) * (Matrix.vecMul s B i * s i) := by
            refine Finset.sum_congr rfl ?_
            intro i _hi
            ring
      _ = (-(dotProduct s bs)⁻¹) * dotProduct (Matrix.vecMul s B) s := by
            simpa [dotProduct, Finset.mul_sum, mul_assoc]
      _ = -((dotProduct s bs)⁻¹ * dotProduct s bs) := by
            rw [hrow]
            ring
      _ = -1 := by
            have hcancelLeft : (dotProduct s bs)⁻¹ * dotProduct s bs = (1 : ℝ) :=
              inv_mul_cancel₀ hsbs
            nlinarith
  have h10mul : (V * B⁻¹ * U) 1 0 = -(dotProduct y s / dotProduct s bs) := by
    -- The lower-left entry is `-(sᵀ B)(B⁻¹ y) / (sᵀ B s) = -(yᵀ s)/(sᵀ B s)`.
    have hV1 (i : Fin n) : V 1 i = -((dotProduct s bs)⁻¹ * Matrix.vecMul s B i) := by
      rfl
    have hrow :
        dotProduct (Matrix.vecMul s B) (Matrix.toEuclideanLin (B⁻¹) y) = dotProduct s y := by
      calc
        dotProduct (Matrix.vecMul s B) (Matrix.toEuclideanLin (B⁻¹) y)
            = dotProduct s (Matrix.toEuclideanLin B (Matrix.toEuclideanLin (B⁻¹) y)) := by
                exact vecMul_dotProduct_toEuclideanLin B s (Matrix.toEuclideanLin (B⁻¹) y)
        _ = dotProduct s y := by
              rw [hForwardInvY]
    calc
      (V * B⁻¹ * U) 1 0
          = ∑ i : Fin n, (-(dotProduct s bs)⁻¹ * Matrix.vecMul s B i) *
              Matrix.toEuclideanLin (B⁻¹) y i := by
              rw [Matrix.mul_assoc, Matrix.mul_apply]
              refine Finset.sum_congr rfl ?_
              intro i _hi
              rw [hcol0 i]
              rw [hV1]
              ring
      _ = ∑ i : Fin n, (-(dotProduct s bs)⁻¹) *
            (Matrix.vecMul s B i * Matrix.toEuclideanLin (B⁻¹) y i) := by
              refine Finset.sum_congr rfl ?_
              intro i _hi
              ring
      _ = (-(dotProduct s bs)⁻¹) *
            dotProduct (Matrix.vecMul s B) (Matrix.toEuclideanLin (B⁻¹) y) := by
              simpa [dotProduct, Finset.mul_sum, mul_assoc]
      _ = -((dotProduct s bs)⁻¹ * dotProduct s y) := by
            rw [hrow]
            ring
      _ = -(dotProduct y s / dotProduct s bs) := by
            rw [dotProduct_comm s bs, dotProduct_comm y s, div_eq_mul_inv]
            ring
  have h01 : (((1 : Matrix (Fin 2) (Fin 2) ℝ) + V * B⁻¹ * U) 0 1 = 1) := by
    -- Off-diagonal identity contributes no extra `1`, so the entry is exactly `h01mul`.
    simpa [Matrix.add_apply, Matrix.one_apply, h01mul]
  have h11 : (((1 : Matrix (Fin 2) (Fin 2) ℝ) + V * B⁻¹ * U) 1 1 = 0) := by
    -- The diagonal `1` cancels the `-1` correction entry.
    simpa [Matrix.add_apply, Matrix.one_apply, h11mul]
  have h10 :
      (((1 : Matrix (Fin 2) (Fin 2) ℝ) + V * B⁻¹ * U) 1 0 =
        -(dotProduct y s / dotProduct s bs)) := by
    -- The lower-left entry comes entirely from the correction term.
    simpa [Matrix.add_apply, Matrix.one_apply, h10mul]
  -- Route correction: `Matrix.det_fin_two` only needs the three special entries above.
  rw [Matrix.det_fin_two, h01, h11, h10]
  ring

/-- Helper for Chapter05 Theorem 5.4.16: the determinant of one Hessian-form BFGS update is the
current determinant scaled by the secant-curvature ratio. -/
theorem bfgsHessianUpdate_det_eq_secantCurvatureRatio
    (B : Matrix (Fin n) (Fin n) ℝ)
    (hB : B.PosDef)
    (s y : Point)
    (hcurv : 0 < dotProduct s y) :
    Matrix.det (bfgsHessianUpdate B s y) =
      Matrix.det B *
        (dotProduct s y / dotProduct s (Matrix.toEuclideanLin B s)) := by
  let U : Matrix (Fin n) (Fin 2) ℝ :=
    fun i j ↦
      Fin.cases
        (y i)
        (fun _ ↦ Matrix.toEuclideanLin B s i)
        j
  let V : Matrix (Fin 2) (Fin n) ℝ :=
    fun i j ↦
      Fin.cases
        ((dotProduct y s)⁻¹ * y j)
        (fun _ ↦ -((dotProduct s (Matrix.toEuclideanLin B s))⁻¹ * Matrix.vecMul s B j))
        i
  have hDetUnit : IsUnit B.det :=
    isUnit_iff_ne_zero.mpr (ne_of_gt hB.det_pos)
  have hys_ne : dotProduct y s ≠ 0 := by
    simpa [dotProduct_comm] using hcurv.ne'
  have hs_ne : s ≠ 0 := by
    intro hs_zero
    simpa [hs_zero] using hcurv.ne'
  have hs_ne' : s.1 ≠ 0 := by
    simpa using hs_ne
  have hsBs_pos : 0 < dotProduct s (Matrix.toEuclideanLin B s) := by
    -- Positive definiteness keeps the Hessian-side denominator strictly positive.
    simpa [dotProduct] using hB.dotProduct_mulVec_pos hs_ne'
  have hsBs_ne : dotProduct s (Matrix.toEuclideanLin B s) ≠ 0 :=
    ne_of_gt hsBs_pos
  have hCorrection :
      Matrix.det (1 + V * B⁻¹ * U) =
        dotProduct y s / dotProduct s (Matrix.toEuclideanLin B s) := by
    -- Reuse the local rank-two determinant correction in the determinant-friendly `U * V` form.
    simpa [U, V] using
      bfgsRankTwoDetCorrection_eq_secantRatio_local B hDetUnit s y hys_ne hsBs_ne
  have hUpdate :
      bfgsHessianUpdate B s y = B + U * V := by
    -- Rewrite the BFGS Hessian update once in the determinant-friendly rank-two form.
    simpa [U, V] using bfgsHessianUpdate_eq_addMul_rankTwo_local B s y
  calc
    Matrix.det (bfgsHessianUpdate B s y)
        = Matrix.det (B + U * V) := by
            rw [hUpdate]
    _ = Matrix.det B * Matrix.det (1 + V * B⁻¹ * U) := by
          rw [Matrix.det_add_mul U V hDetUnit]
    _ = Matrix.det B *
          (dotProduct y s / dotProduct s (Matrix.toEuclideanLin B s)) := by
          rw [hCorrection]
    _ = Matrix.det B *
          (dotProduct s y / dotProduct s (Matrix.toEuclideanLin B s)) := by
          rw [dotProduct_comm]

/-- Helper for Chapter05 Theorem 5.4.16: the source potential
`ψ(B) = Matrix.trace B - Real.log (Matrix.det B)` is nonnegative on positive-definite matrices. -/
theorem posDefTraceSubLogDetNonnegLocal
    (B : Matrix (Fin n) (Fin n) ℝ)
    (hB : B.PosDef) :
    0 ≤ Matrix.trace B - Real.log (Matrix.det B) := by
  -- Diagonalize through the real eigenvalues supplied by positive definiteness.
  rw [hB.isHermitian.trace_eq_sum_eigenvalues, hB.isHermitian.det_eq_prod_eigenvalues]
  rw [Real.log_prod]
  · -- The scalar inequality `log t ≤ t - 1` makes each eigenvalue contribution nonnegative.
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_nonneg ?_
    intro i _hi
    have hiPos : 0 < hB.isHermitian.eigenvalues i := hB.eigenvalues_pos i
    have hterm :
        1 ≤ (hB.isHermitian.eigenvalues i : ℝ) - Real.log (hB.isHermitian.eigenvalues i) := by
      linarith [Real.log_le_sub_one_of_pos hiPos]
    exact le_trans (by norm_num : (0 : ℝ) ≤ 1) hterm
  · intro i _hi
    exact (hB.eigenvalues_pos i).ne'

/-- Helper for Chapter05 Theorem 5.4.16: on the source tail where `0 ≤ x ≤ 1 / 2`, the scalar
estimate `log (1 - x) ≥ -2x` packages the textbook logarithm bound used in `(5.4.107)`. -/
theorem log_one_sub_ge_neg_two_mul_of_nonneg_le_half
    {x : ℝ}
    (hx_nonneg : 0 ≤ x)
    (hx_half : x ≤ 1 / 2) :
    -(2 * x) ≤ Real.log (1 - x) := by
  -- Rewrite the textbook inequality through the reciprocal form handled by
  -- `Real.log_le_sub_one_of_pos`.
  have hx_lt_one : x < 1 := by
    linarith
  have hOneSubPos : 0 < 1 - x := by
    linarith
  have hReciprocal :
      Real.log ((1 - x)⁻¹) ≤ (1 - x)⁻¹ - 1 := by
    exact Real.log_le_sub_one_of_pos (inv_pos.mpr hOneSubPos)
  have hlog_lower :
      -(x / (1 - x)) ≤ Real.log (1 - x) := by
    have hrewrite : (1 - x)⁻¹ - 1 = x / (1 - x) := by
      field_simp [hOneSubPos.ne']
      ring
    rw [Real.log_inv (1 - x), hrewrite] at hReciprocal
    linarith
  have hHalfLe : (1 / 2 : ℝ) ≤ 1 - x := by
    linarith
  have hInvLeTwo : (1 - x)⁻¹ ≤ 2 := by
    have hInv :
        (1 - x)⁻¹ ≤ ((1 / 2 : ℝ)⁻¹) := by
      exact (inv_le_inv₀ hOneSubPos (by norm_num)).2 hHalfLe
    norm_num at hInv ⊢
    exact hInv
  have hFracLe :
      x / (1 - x) ≤ 2 * x := by
    rw [div_eq_mul_inv]
    nlinarith [mul_le_mul_of_nonneg_left hInvLeTwo hx_nonneg]
  have hNegFrac :
      -(2 * x) ≤ -(x / (1 - x)) := by
    nlinarith
  exact le_trans hNegFrac hlog_lower

/-- Helper for Chapter05 Theorem 5.4.16: after conjugating by the fixed square root
`CFC.sqrt (quasiNewtonHessianMatrix f h.xStar)`, the current BFGS Hessian, realized step, and
realized secant retain positivity and transport the Hessian action on the realized step. -/
theorem sqrtConjugatedStageCore
    (D : Set Point)
    (f : Point → ℝ)
    (h : HasQuasiNewtonStrongLocalMinimizerAssumptions D f)
    (A : GeneralQuasiNewtonMethod f)
    (hBFGS : A.IsFullStepBFGSOn D)
    {k : ℕ}
    (hStepNe : A (k + 1) - A k ≠ 0)
    (hCurvature :
      0 < dotProduct (A (k + 1) - A k) (A.g (k + 1) - A.g k)) :
    let Gstar : Matrix (Fin n) (Fin n) ℝ := quasiNewtonHessianMatrix f h.xStar
    let S : Matrix (Fin n) (Fin n) ℝ := CFC.sqrt Gstar
    let Btilde : Matrix (Fin n) (Fin n) ℝ := S⁻¹ * A.hessian k * S⁻¹
    let sTilde : Point := Matrix.toEuclideanLin S (A (k + 1) - A k)
    let yTilde : Point := Matrix.toEuclideanLin S⁻¹ (A.g (k + 1) - A.g k)
    Btilde.PosDef ∧
      sTilde ≠ 0 ∧
      0 < dotProduct sTilde yTilde ∧
      Matrix.toEuclideanLin Btilde sTilde = Matrix.toEuclideanLin S⁻¹ (-A.g k) := by
  dsimp
  set Gstar : Matrix (Fin n) (Fin n) ℝ := quasiNewtonHessianMatrix f h.xStar
  set S : Matrix (Fin n) (Fin n) ℝ := CFC.sqrt Gstar
  set s : Point := A (k + 1) - A k
  set y : Point := A.g (k + 1) - A.g k
  have hGstarPos : Gstar.PosDef := by
    simpa [Gstar] using h.xStar_hessian_posDef
  have hSunit : IsUnit S := by
    -- The fixed square root of `G*` stays invertible because `G*` is positive definite.
    simpa [S] using
      (CFC.isUnit_sqrt_iff Gstar hGstarPos.posSemidef.nonneg).2 hGstarPos.isUnit
  have hSdet : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det S).mp hSunit
  let _ := hSdet.invertible
  have hStrans : S.transpose = S := by
    -- Over `ℝ`, the positive square root is symmetric.
    simpa [S, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      (CFC.sqrt_nonneg Gstar).star_eq
  have hSsymm : S.IsSymm := hStrans
  have hSinvSymm : (S⁻¹).transpose = S⁻¹ := by
    -- Symmetry is preserved by inversion.
    simpa [hStrans] using (Matrix.transpose_nonsing_inv (A := S))
  have hSinvDet : IsUnit (S⁻¹).det := Matrix.isUnit_nonsing_inv_det (A := S) hSdet
  have hSinvUnit : IsUnit (S⁻¹) := (Matrix.isUnit_iff_isUnit_det (S⁻¹)).2 hSinvDet
  have hHessianPos : (A.hessian k).PosDef := bfgs_hessianPosDef D f A hBFGS k
  have hBtildePos : (S⁻¹ * A.hessian k * S⁻¹).PosDef := by
    -- Conjugating a positive-definite Hessian model by the invertible fixed weight preserves
    -- positive definiteness.
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial, hSinvSymm] using
      hHessianPos.conjTranspose_mul_mul_same
        (B := S⁻¹)
        (Matrix.mulVec_injective_of_isUnit hSinvUnit)
  have hsTildeNe : Matrix.toEuclideanLin S s ≠ 0 := by
    -- Applying the inverse square root to the weighted step recovers the original realized step.
    intro hsZero
    have hsRecover : s = 0 := by
      have hRecover :
          Matrix.toEuclideanLin (S⁻¹) (Matrix.toEuclideanLin S s) = s := by
        apply WithLp.ofLp_injective
        have hmul :
            (S⁻¹ * S).mulVec s.ofLp = (1 : Matrix (Fin n) (Fin n) ℝ).mulVec s.ofLp := by
          simpa using
            congrArg
              (fun A : Matrix (Fin n) (Fin n) ℝ ↦ A.mulVec s.ofLp)
              (Matrix.nonsing_inv_mul S hSdet)
        simpa [Matrix.ofLp_toLpLin (p := (2 : ENNReal)) (q := (2 : ENNReal)),
          Matrix.mulVec_mulVec]
          using hmul
      calc
        s = Matrix.toEuclideanLin (S⁻¹) (Matrix.toEuclideanLin S s) := by
              symm
              exact hRecover
        _ = 0 := by simp [hsZero]
    exact hStepNe (by simpa [s] using hsRecover)
  have hWeightedCurvature :
      0 < dotProduct (Matrix.toEuclideanLin S s) (Matrix.toEuclideanLin S⁻¹ y) := by
    -- The symmetric weight preserves the secant pairing exactly.
    rw [dotProduct_weightedStep_weightedSecant_eq hSdet hSsymm s y]
    simpa [s, y] using hCurvature
  have hWeightedAction :
      Matrix.toEuclideanLin (S⁻¹ * A.hessian k * S⁻¹) (Matrix.toEuclideanLin S s) =
        Matrix.toEuclideanLin S⁻¹ (-A.g k) := by
    -- First transport the Hessian action through the fixed conjugation, then use the full-step
    -- BFGS identity `A.hessian k • s_k = -g_k`.
    calc
      Matrix.toEuclideanLin (S⁻¹ * A.hessian k * S⁻¹) (Matrix.toEuclideanLin S s)
          = Matrix.toEuclideanLin S⁻¹ (Matrix.toEuclideanLin (A.hessian k) s) := by
              simpa using
                conjugatedMatrix_apply_weightedStep
                  (S := S)
                  (B := A.hessian k)
                  hSdet
                  s
      _ = Matrix.toEuclideanLin S⁻¹ (-A.g k) := by
            rw [bfgs_hessian_apply_step_eq_neg_gradient D f A hBFGS k]
  exact ⟨hBtildePos, hsTildeNe, hWeightedCurvature, hWeightedAction⟩

/-- Helper for Chapter05 Theorem 5.4.16: the original Hessian-model defect vector is exactly the
fixed-`CFC.sqrt G*` transport of the weighted defect vector `(Btildeₖ - 1) sTildeₖ`. -/
theorem sqrtConjugatedDefect_transport
    (f : Point → ℝ)
    (h : HasQuasiNewtonStrongLocalMinimizerAssumptions D f)
    (A : GeneralQuasiNewtonMethod f)
    (k : ℕ) :
    let Gstar : Matrix (Fin n) (Fin n) ℝ := quasiNewtonHessianMatrix f h.xStar
    let S : Matrix (Fin n) (Fin n) ℝ := CFC.sqrt Gstar
    let Btilde : Matrix (Fin n) (Fin n) ℝ := S⁻¹ * A.hessian k * S⁻¹
    let s : Point := A (k + 1) - A k
    let sTilde : Point := Matrix.toEuclideanLin S s
    Matrix.toEuclideanLin (Btilde - 1) sTilde =
      Matrix.toEuclideanLin S⁻¹
        (Matrix.toEuclideanLin (A.hessian k - Gstar) s) := by
  dsimp
  set Gstar : Matrix (Fin n) (Fin n) ℝ := quasiNewtonHessianMatrix f h.xStar
  set S : Matrix (Fin n) (Fin n) ℝ := CFC.sqrt Gstar
  set s : Point := A (k + 1) - A k
  have hGstarPos : Gstar.PosDef := by
    simpa [Gstar] using h.xStar_hessian_posDef
  have hSunit : IsUnit S := by
    -- The fixed square root of `G*` stays invertible because `G*` is positive definite.
    simpa [S] using
      (CFC.isUnit_sqrt_iff Gstar hGstarPos.posSemidef.nonneg).2 hGstarPos.isUnit
  have hSdet : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det S).mp hSunit
  let _ := hSdet.invertible
  have hSq : S * S = Gstar := by
    -- The positive square root squares back to the reference Hessian `G*`.
    simpa [pow_two, S] using CFC.sq_sqrt Gstar hGstarPos.posSemidef.nonneg
  have hConjGstar : S⁻¹ * Gstar * S⁻¹ = (1 : Matrix (Fin n) (Fin n) ℝ) := by
    -- Conjugating `G* = S * S` by `S⁻¹` collapses to the identity matrix.
    calc
      S⁻¹ * Gstar * S⁻¹ = S⁻¹ * (S * S) * S⁻¹ := by rw [hSq]
      _ = ((S⁻¹ * S) * S) * S⁻¹ := by simp [Matrix.mul_assoc]
      _ = (((1 : Matrix (Fin n) (Fin n) ℝ) * S) * S⁻¹) := by
            rw [Matrix.nonsing_inv_mul S hSdet]
      _ = S * S⁻¹ := by simp
      _ = 1 := by
            simpa using
              (Matrix.mul_nonsing_inv_cancel_right
                (A := S)
                (B := (1 : Matrix (Fin n) (Fin n) ℝ))
                hSdet)
  -- Rewrite the weighted defect as the conjugated original defect before applying the transport
  -- lemma for `Matrix.toEuclideanLin`.
  calc
    Matrix.toEuclideanLin (S⁻¹ * A.hessian k * S⁻¹ - 1) (Matrix.toEuclideanLin S s)
        = Matrix.toEuclideanLin
            (S⁻¹ * A.hessian k * S⁻¹ - S⁻¹ * Gstar * S⁻¹)
            (Matrix.toEuclideanLin S s) := by
              rw [hConjGstar]
    _ = Matrix.toEuclideanLin (S⁻¹ * (A.hessian k - Gstar) * S⁻¹) (Matrix.toEuclideanLin S s) := by
          simp [sub_eq_add_neg, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
    _ = Matrix.toEuclideanLin S⁻¹
          (Matrix.toEuclideanLin (A.hessian k - Gstar) s) := by
          simpa using
            conjugatedMatrix_apply_weightedStep
              (S := S)
              (B := A.hessian k - Gstar)
              hSdet
              s

/-- Helper for Chapter05 Theorem 5.4.16: the realized step has the source tail bound
`‖A (k + 1) - A k‖ ≤ 2 σₖ`, where `σₖ = max ‖A k - x*‖ ‖A (k + 1) - x*‖`. -/
theorem stepNorm_le_two_mul_sigma
    (f : Point → ℝ)
    (h : HasQuasiNewtonStrongLocalMinimizerAssumptions D f)
    (A : GeneralQuasiNewtonMethod f)
    (k : ℕ) :
    let sigma : ℕ → ℝ := fun j ↦ max ‖A j - h.xStar‖ ‖A (j + 1) - h.xStar‖
    ‖A (k + 1) - A k‖ ≤ 2 * sigma k := by
  dsimp
  calc
    ‖A (k + 1) - A k‖ = ‖(A (k + 1) - h.xStar) - (A k - h.xStar)‖ := by
          simp
    _ ≤ ‖A (k + 1) - h.xStar‖ + ‖A k - h.xStar‖ := norm_sub_le _ _
    _ ≤ 2 * max ‖A k - h.xStar‖ ‖A (k + 1) - h.xStar‖ := by
          nlinarith [le_max_left ‖A k - h.xStar‖ ‖A (k + 1) - h.xStar‖,
            le_max_right ‖A k - h.xStar‖ ‖A (k + 1) - h.xStar‖]

/-- Helper for Chapter05 Theorem 5.4.16: applying the inverse square-root weight to the
weighted step exactly recovers the original realized step. -/
theorem sqrtWeightedStep_recover
    (f : Point → ℝ)
    (h : HasQuasiNewtonStrongLocalMinimizerAssumptions D f)
    (A : GeneralQuasiNewtonMethod f)
    (k : ℕ) :
    let Gstar : Matrix (Fin n) (Fin n) ℝ := quasiNewtonHessianMatrix f h.xStar
    let S : Matrix (Fin n) (Fin n) ℝ := CFC.sqrt Gstar
    Matrix.toEuclideanLin S⁻¹ (Matrix.toEuclideanLin S (A (k + 1) - A k)) = A (k + 1) - A k := by
  dsimp
  set Gstar : Matrix (Fin n) (Fin n) ℝ := quasiNewtonHessianMatrix f h.xStar
  set S : Matrix (Fin n) (Fin n) ℝ := CFC.sqrt Gstar
  set s : Point := A (k + 1) - A k
  have hGstarPos : Gstar.PosDef := by
    simpa [Gstar] using h.xStar_hessian_posDef
  have hSunit : IsUnit S := by
    -- The fixed square root of `G*` is invertible because `G*` is positive definite.
    simpa [S] using
      (CFC.isUnit_sqrt_iff Gstar hGstarPos.posSemidef.nonneg).2 hGstarPos.isUnit
  have hSdet : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det S).mp hSunit
  let _ := hSdet.invertible
  -- Apply the matrix identity `S⁻¹ S = 1` to the realized step once.
  apply WithLp.ofLp_injective
  have hmul :
      (S⁻¹ * S).mulVec s.ofLp =
        (1 : Matrix (Fin n) (Fin n) ℝ).mulVec s.ofLp := by
    simpa using
      congrArg
        (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M.mulVec s.ofLp)
        (Matrix.nonsing_inv_mul S hSdet)
  have hmul' : (S⁻¹ * S).mulVec s.ofLp = s.ofLp := by
    simpa using hmul
  simpa [Matrix.ofLp_toLpLin (p := (2 : ENNReal)) (q := (2 : ENNReal)), Matrix.mulVec_mulVec, s,
    Matrix.mulVec_sub]
    using hmul'

/-- Helper for Chapter05 Theorem 5.4.16: the weighted secant defect `yTilde k - sTilde k` is
the inverse-square-root transport of the frozen-Hessian secant defect
`(A.g (k + 1) - A.g k) - G* (A (k + 1) - A k)`. -/
theorem sqrtWeightedSecantDiff_transport
    (f : Point → ℝ)
    (h : HasQuasiNewtonStrongLocalMinimizerAssumptions D f)
    (A : GeneralQuasiNewtonMethod f)
    (k : ℕ) :
    let Gstar : Matrix (Fin n) (Fin n) ℝ := quasiNewtonHessianMatrix f h.xStar
    let S : Matrix (Fin n) (Fin n) ℝ := CFC.sqrt Gstar
    Matrix.toEuclideanLin S⁻¹ (A.g (k + 1) - A.g k) - Matrix.toEuclideanLin S (A (k + 1) - A k) =
      Matrix.toEuclideanLin S⁻¹
        ((A.g (k + 1) - A.g k) -
          Matrix.toEuclideanLin Gstar (A (k + 1) - A k)) := by
  dsimp
  set Gstar : Matrix (Fin n) (Fin n) ℝ := quasiNewtonHessianMatrix f h.xStar
  set S : Matrix (Fin n) (Fin n) ℝ := CFC.sqrt Gstar
  set s : Point := A (k + 1) - A k
  have hGstarPos : Gstar.PosDef := by
    simpa [Gstar] using h.xStar_hessian_posDef
  have hSunit : IsUnit S := by
    -- The fixed square root of `G*` is invertible because `G*` is positive definite.
    simpa [S] using
      (CFC.isUnit_sqrt_iff Gstar hGstarPos.posSemidef.nonneg).2 hGstarPos.isUnit
  have hSdet : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det S).mp hSunit
  let _ := hSdet.invertible
  have hSq : S * S = Gstar := by
    -- The square-root weight squares back to the frozen Hessian `G*`.
    simpa [pow_two, S] using CFC.sq_sqrt Gstar hGstarPos.posSemidef.nonneg
  have hTransportStep :
      Matrix.toEuclideanLin S s =
        Matrix.toEuclideanLin S⁻¹
          (Matrix.toEuclideanLin Gstar s) := by
    -- Use `G* = S * S` to move the weighted step under the same outer map `S⁻¹`.
    apply WithLp.ofLp_injective
    have hmul :
        (S⁻¹ * Gstar).mulVec s.ofLp =
          S.mulVec s.ofLp := by
      calc
        (S⁻¹ * Gstar).mulVec s.ofLp
            = (S⁻¹ * (S * S)).mulVec s.ofLp := by rw [hSq]
        _ = ((S⁻¹ * S) * S).mulVec s.ofLp := by rw [Matrix.mul_assoc]
        _ = ((1 : Matrix (Fin n) (Fin n) ℝ) * S).mulVec s.ofLp := by
              rw [Matrix.nonsing_inv_mul S hSdet]
        _ = S.mulVec s.ofLp := by simp
    have hmul' :
        S.mulVec s.ofLp = (S⁻¹ * Gstar).mulVec s.ofLp := by
      exact hmul.symm
    simpa [Matrix.ofLp_toLpLin (p := (2 : ENNReal)) (q := (2 : ENNReal)), Matrix.mulVec_mulVec,
      s, Matrix.mulVec_sub]
      using hmul'
  -- Rewrite both weighted terms through the same outer map `S⁻¹`, then combine them linearly.
  calc
    Matrix.toEuclideanLin S⁻¹ (A.g (k + 1) - A.g k) - Matrix.toEuclideanLin S s
        = Matrix.toEuclideanLin S⁻¹ (A.g (k + 1) - A.g k) -
            Matrix.toEuclideanLin S⁻¹
              (Matrix.toEuclideanLin Gstar s) := by
                rw [hTransportStep]
    _ = Matrix.toEuclideanLin S⁻¹
          ((A.g (k + 1) - A.g k) -
            Matrix.toEuclideanLin Gstar s) := by
          rw [← map_sub]

/-- Helper for Chapter05 Theorem 5.4.16: the local Hessian Lipschitz remainder and the
frozen-Hessian transport together give a tail bound for the original-coordinate secant defect. -/
theorem frozenSecantPerturbation_eventually
    (D : Set Point)
    (f : Point → ℝ)
    (h : HasQuasiNewtonStrongLocalMinimizerAssumptions D f)
    (A : GeneralQuasiNewtonMethod f)
    (h_tendsto : Tendsto A atTop (nhds h.xStar)) :
    let sigma : ℕ → ℝ := fun k ↦ max ‖A k - h.xStar‖ ‖A (k + 1) - h.xStar‖
    ∃ c > 0, ∀ᶠ k in atTop,
      ‖(A.g (k + 1) - A.g k) -
          Matrix.toEuclideanLin (quasiNewtonHessianMatrix f h.xStar) (A (k + 1) - A k)‖ ≤
        c * sigma k * ‖A (k + 1) - A k‖ := by
  dsimp
  let sigma : ℕ → ℝ := fun k ↦ max ‖A k - h.xStar‖ ‖A (k + 1) - h.xStar‖
  rcases eventually_secantRemainder_le_quadraticStepError
      f
      (quasiNewtonHessianMatrix f)
      A
      (fun k ↦ A (k + 1) - A k)
      (fun k ↦ A.g (k + 1) - A.g k)
      h.xStar
      h.hasLocalLipschitzHessianMatrixAt
      (fun k ↦ rfl)
      (fun k ↦ by rw [← A.gradient_eq (k + 1), ← A.gradient_eq k])
      h_tendsto with
    ⟨_ε, _hε, γ, hTailRemainder⟩
  have hTailBall :
      ∀ᶠ k in atTop,
        A k ∈ Metric.ball h.xStar h.ε ∧
          A (k + 1) ∈ Metric.ball h.xStar h.ε :=
    bfgs_eventually_mem_ball_pair_of_tendsto D f h A h_tendsto
  refine ⟨(γ : ℝ) + max (h.γ : ℝ) 0 + 1, by positivity, ?_⟩
  filter_upwards [hTailBall, hTailRemainder] with k hkBall hkRemainder
  rcases hkBall with ⟨hxkBall, hxk1Ball⟩
  let s : Point := A (k + 1) - A k
  have hxStarBall : h.xStar ∈ Metric.ball h.xStar h.ε := by
    simpa [Metric.mem_ball] using h.ε_pos
  have hsigma_nonneg : 0 ≤ sigma k := by
    dsimp [sigma]
    positivity
  have hStepNorm : ‖s‖ ≤ 2 * sigma k := by
    -- Package the source control `‖sₖ‖ ≤ 2σₖ` once before converting the quadratic remainder.
    simpa [s, sigma] using stepNorm_le_two_mul_sigma f h A k
  have hHessianDiff :
      ‖quasiNewtonHessianMatrix f (A k) - quasiNewtonHessianMatrix f h.xStar‖ ≤
        max (h.γ : ℝ) 0 * sigma k := by
    -- On the local ball, Lipschitz continuity of the Hessian turns the frozen-Hessian mismatch
    -- into a factor of `σₖ`.
    calc
      ‖quasiNewtonHessianMatrix f (A k) - quasiNewtonHessianMatrix f h.xStar‖ ≤
          h.γ * ‖A k - h.xStar‖ :=
        h.hessian_lipschitz h.xStar (A k) hxStarBall hxkBall
      _ ≤ max (h.γ : ℝ) 0 * ‖A k - h.xStar‖ := by
            gcongr
            exact le_max_left _ _
      _ ≤ max (h.γ : ℝ) 0 * sigma k := by
            gcongr
            exact le_max_left _ _
  have hFrozenTransport :
      ‖Matrix.toEuclideanLin
          (quasiNewtonHessianMatrix f (A k) - quasiNewtonHessianMatrix f h.xStar) s‖ ≤
        max (h.γ : ℝ) 0 * sigma k * ‖s‖ := by
    -- The operator norm of the frozen-Hessian difference controls its action on the realized
    -- step.
    calc
      ‖Matrix.toEuclideanLin
          (quasiNewtonHessianMatrix f (A k) - quasiNewtonHessianMatrix f h.xStar) s‖ ≤
          ‖quasiNewtonHessianMatrix f (A k) - quasiNewtonHessianMatrix f h.xStar‖ * ‖s‖ := by
            have hmulVec :
                ‖Matrix.toEuclideanLin
                    (quasiNewtonHessianMatrix f (A k) - quasiNewtonHessianMatrix f h.xStar) s‖ ≤
                  ‖quasiNewtonHessianMatrix f (A k) - quasiNewtonHessianMatrix f h.xStar‖ *
                    ‖s‖ := by
              change
                ‖WithLp.toLp 2
                    ((quasiNewtonHessianMatrix f (A k) -
                        quasiNewtonHessianMatrix f h.xStar).mulVec s.ofLp)‖ ≤
                  ‖quasiNewtonHessianMatrix f (A k) - quasiNewtonHessianMatrix f h.xStar‖ *
                    ‖s‖
              exact
                Matrix.l2_opNorm_mulVec
                  (quasiNewtonHessianMatrix f (A k) - quasiNewtonHessianMatrix f h.xStar)
                  s
            exact hmulVec
      _ ≤ (max (h.γ : ℝ) 0 * sigma k) * ‖s‖ := by
            gcongr
      _ = max (h.γ : ℝ) 0 * sigma k * ‖s‖ := by
            ring
  have hActionSplit :
      Matrix.toEuclideanLin
          (quasiNewtonHessianMatrix f (A k) - quasiNewtonHessianMatrix f h.xStar) s =
        Matrix.toEuclideanLin (quasiNewtonHessianMatrix f (A k)) s -
          Matrix.toEuclideanLin (quasiNewtonHessianMatrix f h.xStar) s := by
    -- Evaluate the matrix difference on the realized step before assembling the secant split.
    apply WithLp.ofLp_injective
    ext i
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.sub_mulVec, s]
  have hSplit :
      (A.g (k + 1) - A.g k) -
          Matrix.toEuclideanLin (quasiNewtonHessianMatrix f h.xStar) s =
        ((A.g (k + 1) - A.g k) -
            Matrix.toEuclideanLin (quasiNewtonHessianMatrix f (A k)) s) +
          Matrix.toEuclideanLin
            (quasiNewtonHessianMatrix f (A k) - quasiNewtonHessianMatrix f h.xStar) s := by
    -- Add and subtract the local Hessian model once so the defect splits into remainder and
    -- frozen-Hessian transport terms.
    calc
      (A.g (k + 1) - A.g k) -
          Matrix.toEuclideanLin (quasiNewtonHessianMatrix f h.xStar) s
          =
        ((A.g (k + 1) - A.g k) -
            Matrix.toEuclideanLin (quasiNewtonHessianMatrix f (A k)) s) +
          (Matrix.toEuclideanLin (quasiNewtonHessianMatrix f (A k)) s -
            Matrix.toEuclideanLin (quasiNewtonHessianMatrix f h.xStar) s) := by
              abel
      _ =
        ((A.g (k + 1) - A.g k) -
            Matrix.toEuclideanLin (quasiNewtonHessianMatrix f (A k)) s) +
          Matrix.toEuclideanLin
            (quasiNewtonHessianMatrix f (A k) - quasiNewtonHessianMatrix f h.xStar) s := by
              rw [hActionSplit]
  have hQuadraticTail :
      ((γ : ℝ) / 2) * ‖s‖ ^ (2 : ℕ) ≤ (γ : ℝ) * sigma k * ‖s‖ := by
    -- Convert the quadratic remainder to the source `σₖ ‖sₖ‖` scale using `‖sₖ‖ ≤ 2σₖ`.
    have hγ_nonneg : 0 ≤ (γ : ℝ) := by exact γ.2
    calc
      ((γ : ℝ) / 2) * ‖s‖ ^ (2 : ℕ) = ((γ : ℝ) / 2) * ‖s‖ * ‖s‖ := by
            ring
      _ ≤ ((γ : ℝ) / 2) * (2 * sigma k) * ‖s‖ := by
            gcongr
      _ = (γ : ℝ) * sigma k * ‖s‖ := by
            ring
  have hBaseBound :
      ‖(A.g (k + 1) - A.g k) -
          Matrix.toEuclideanLin (quasiNewtonHessianMatrix f h.xStar) s‖ ≤
        ((γ : ℝ) + max (h.γ : ℝ) 0) * sigma k * ‖s‖ := by
    -- Combine the local Taylor remainder and the frozen-Hessian transport estimate.
    calc
      ‖(A.g (k + 1) - A.g k) -
          Matrix.toEuclideanLin (quasiNewtonHessianMatrix f h.xStar) s‖
          =
        ‖((A.g (k + 1) - A.g k) -
            Matrix.toEuclideanLin (quasiNewtonHessianMatrix f (A k)) s) +
          Matrix.toEuclideanLin
            (quasiNewtonHessianMatrix f (A k) - quasiNewtonHessianMatrix f h.xStar) s‖ := by
            rw [hSplit]
      _ ≤
        ‖(A.g (k + 1) - A.g k) -
            Matrix.toEuclideanLin (quasiNewtonHessianMatrix f (A k)) s‖ +
          ‖Matrix.toEuclideanLin
              (quasiNewtonHessianMatrix f (A k) - quasiNewtonHessianMatrix f h.xStar) s‖ :=
            norm_add_le _ _
      _ ≤ ((γ : ℝ) / 2) * ‖s‖ ^ (2 : ℕ) + max (h.γ : ℝ) 0 * sigma k * ‖s‖ := by
            gcongr
      _ ≤ (γ : ℝ) * sigma k * ‖s‖ + max (h.γ : ℝ) 0 * sigma k * ‖s‖ := by
            gcongr
      _ = ((γ : ℝ) + max (h.γ : ℝ) 0) * sigma k * ‖s‖ := by
            ring
  -- Add one positive safety unit to make the coefficient visibly positive without changing the
  -- asymptotic scale.
  have hFinal :
      ‖(A.g (k + 1) - A.g k) -
          Matrix.toEuclideanLin (quasiNewtonHessianMatrix f h.xStar) s‖ ≤
        ((γ : ℝ) + max (h.γ : ℝ) 0 + 1) * sigma k * ‖s‖ := by
    nlinarith [hBaseBound, hsigma_nonneg, norm_nonneg s]
  simpa [s] using hFinal

/-- Helper for Chapter05 Theorem 5.4.16: transporting the frozen secant perturbation through the
fixed inverse square root gives the weighted secant defect bound needed before the `ψ` step. -/
theorem weightedSecantPerturbation_eventually
    (D : Set Point)
    (f : Point → ℝ)
    (h : HasQuasiNewtonStrongLocalMinimizerAssumptions D f)
    (A : GeneralQuasiNewtonMethod f)
    (h_tendsto : Tendsto A atTop (nhds h.xStar)) :
    let Gstar : Matrix (Fin n) (Fin n) ℝ := quasiNewtonHessianMatrix f h.xStar
    let S : Matrix (Fin n) (Fin n) ℝ := CFC.sqrt Gstar
    let sigma : ℕ → ℝ := fun k ↦ max ‖A k - h.xStar‖ ‖A (k + 1) - h.xStar‖
    ∃ c > 0, ∀ᶠ k in atTop,
      ‖Matrix.toEuclideanLin S⁻¹ (A.g (k + 1) - A.g k) -
          Matrix.toEuclideanLin S (A (k + 1) - A k)‖ ≤
        c * sigma k * ‖A (k + 1) - A k‖ := by
  dsimp
  set Gstar : Matrix (Fin n) (Fin n) ℝ := quasiNewtonHessianMatrix f h.xStar
  set S : Matrix (Fin n) (Fin n) ℝ := CFC.sqrt Gstar
  let sigma : ℕ → ℝ := fun k ↦ max ‖A k - h.xStar‖ ‖A (k + 1) - h.xStar‖
  have hGstarPos : Gstar.PosDef := by
    simpa [Gstar] using h.xStar_hessian_posDef
  have hSunit : IsUnit S := by
    -- The fixed square-root weight stays invertible because `G*` is positive definite.
    simpa [S] using
      (CFC.isUnit_sqrt_iff Gstar hGstarPos.posSemidef.nonneg).2 hGstarPos.isUnit
  have hSdet : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det S).mp hSunit
  let _ := hSdet.invertible
  rcases frozenSecantPerturbation_eventually D f h A h_tendsto with ⟨c0, hc0, hTail⟩
  refine ⟨‖S⁻¹‖ * c0 + 1, by positivity, ?_⟩
  filter_upwards [hTail] with k hk
  have hTransportNorm :
      ‖Matrix.toEuclideanLin S⁻¹
          ((A.g (k + 1) - A.g k) -
            Matrix.toEuclideanLin Gstar (A (k + 1) - A k))‖ ≤
        ‖S⁻¹‖ *
          ‖(A.g (k + 1) - A.g k) -
              Matrix.toEuclideanLin Gstar (A (k + 1) - A k)‖ := by
    -- The fixed inverse square root contributes only its operator norm to the transported
    -- weighted defect.
    simpa [Matrix.toEuclideanLin_apply] using
      Matrix.l2_opNorm_mulVec
        S⁻¹
        ((A.g (k + 1) - A.g k) -
          Matrix.toEuclideanLin Gstar (A (k + 1) - A k))
  have hsigma_nonneg : 0 ≤ sigma k := by
    dsimp [sigma]
    positivity
  have hFinal :
      ‖Matrix.toEuclideanLin S⁻¹ (A.g (k + 1) - A.g k) -
          Matrix.toEuclideanLin S (A (k + 1) - A k)‖ ≤
        (‖S⁻¹‖ * c0 + 1) * sigma k * ‖A (k + 1) - A k‖ := by
    calc
      ‖Matrix.toEuclideanLin S⁻¹ (A.g (k + 1) - A.g k) -
          Matrix.toEuclideanLin S (A (k + 1) - A k)‖
          =
        ‖Matrix.toEuclideanLin S⁻¹
            ((A.g (k + 1) - A.g k) -
              Matrix.toEuclideanLin Gstar (A (k + 1) - A k))‖ := by
            rw [sqrtWeightedSecantDiff_transport (f := f) (h := h) (A := A) (k := k)]
      _ ≤ ‖S⁻¹‖ *
            ‖(A.g (k + 1) - A.g k) -
                Matrix.toEuclideanLin Gstar (A (k + 1) - A k)‖ :=
          hTransportNorm
      _ ≤ ‖S⁻¹‖ * (c0 * sigma k * ‖A (k + 1) - A k‖) := by
            gcongr
      _ ≤ (‖S⁻¹‖ * c0 + 1) * sigma k * ‖A (k + 1) - A k‖ := by
            nlinarith [hsigma_nonneg, norm_nonneg (A (k + 1) - A k)]
  simpa [Gstar, S, sigma] using hFinal

/-- Helper for Chapter05 Theorem 5.4.16: exact line search identifies the weighted BFGS
quadratic pairing `sTildeₖᵀ Btildeₖ sTildeₖ` with the weighted secant curvature
`sTildeₖᵀ yTildeₖ`. -/
theorem weightedStepPair_eq_weightedSecantCurvature
    (D : Set Point)
    (f : Point → ℝ)
    (h : HasQuasiNewtonStrongLocalMinimizerAssumptions D f)
    (A : GeneralQuasiNewtonMethod f)
    (hBFGS : A.IsFullStepBFGSOn D)
    (h_lineSearch : A.HasExactLineSearchOnNonnegativeRay)
    (h_tendsto : Tendsto A atTop (nhds h.xStar))
    (hNoHit : ¬ ∃ k0 : ℕ, A k0 = h.xStar) :
    let Gstar : Matrix (Fin n) (Fin n) ℝ := quasiNewtonHessianMatrix f h.xStar
    let S : Matrix (Fin n) (Fin n) ℝ := CFC.sqrt Gstar
    let Btilde : ℕ → Matrix (Fin n) (Fin n) ℝ := fun k ↦ S⁻¹ * A.hessian k * S⁻¹
    let sTilde : ℕ → Point := fun k ↦ Matrix.toEuclideanLin S (A (k + 1) - A k)
    let yTilde : ℕ → Point := fun k ↦ Matrix.toEuclideanLin S⁻¹ (A.g (k + 1) - A.g k)
    ∀ k : ℕ,
      dotProduct (sTilde k) (Matrix.toEuclideanLin (Btilde k) (sTilde k)) =
        dotProduct (sTilde k) (yTilde k) := by
  dsimp
  set Gstar : Matrix (Fin n) (Fin n) ℝ := quasiNewtonHessianMatrix f h.xStar
  set S : Matrix (Fin n) (Fin n) ℝ := CFC.sqrt Gstar
  let Btilde : ℕ → Matrix (Fin n) (Fin n) ℝ := fun k ↦ S⁻¹ * A.hessian k * S⁻¹
  let sTilde : ℕ → Point := fun k ↦ Matrix.toEuclideanLin S (A (k + 1) - A k)
  let yTilde : ℕ → Point := fun k ↦ Matrix.toEuclideanLin S⁻¹ (A.g (k + 1) - A.g k)
  have hHessianStage :
      ∀ k : ℕ,
        (A.hessian k).PosDef ∧
          A (k + 1) - A k ≠ 0 ∧
          0 < dotProduct (A (k + 1) - A k) (A.g (k + 1) - A.g k) ∧
          Matrix.toEuclideanLin (A.hessian k) (A (k + 1) - A k) = -A.g k :=
    noHit_hessianStageData D f h A hBFGS h_tendsto hNoHit
  have hWeightedStage :
      ∀ k : ℕ,
        (Btilde k).PosDef ∧
          sTilde k ≠ 0 ∧
          0 < dotProduct (sTilde k) (yTilde k) ∧
          Matrix.toEuclideanLin (Btilde k) (sTilde k) =
            Matrix.toEuclideanLin S⁻¹ (-A.g k) := by
    intro k
    have hStage := hHessianStage k
    -- Package the weighted stage data once so the pairing rewrite stays in one spelling world.
    simpa [Btilde, sTilde, yTilde, S, Gstar] using
      sqrtConjugatedStageCore D f h A hBFGS hStage.2.1 hStage.2.2.1
  have hGstarPos : Gstar.PosDef := by
    simpa [Gstar] using h.xStar_hessian_posDef
  have hSunit : IsUnit S := by
    -- The fixed square root weight is invertible because the frozen Hessian is positive
    -- definite.
    simpa [S] using
      (CFC.isUnit_sqrt_iff Gstar hGstarPos.posSemidef.nonneg).2 hGstarPos.isUnit
  have hSdet : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det S).mp hSunit
  let _ := hSdet.invertible
  have hStrans : S.transpose = S := by
    -- Over `ℝ`, the positive square root is symmetric.
    simpa [S, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      (CFC.sqrt_nonneg Gstar).star_eq
  have hSsymm : S.IsSymm := hStrans
  intro k
  have hOrth :
      dotProduct (A.g (k + 1)) (A (k + 1) - A k) = 0 :=
    exactLineSearch_stepOrthogonal f A h_lineSearch k
  have hOrth' : dotProduct (A (k + 1) - A k) (A.g (k + 1)) = 0 := by
    simpa [dotProduct_comm] using hOrth
  rcases hWeightedStage k with ⟨_hPos, _hsNe, _hCurv, hAction⟩
  have hActionPair :
      dotProduct (sTilde k) (Matrix.toEuclideanLin (Btilde k) (sTilde k)) =
        dotProduct (A (k + 1) - A k) (-A.g k) := by
    -- Rewrite the weighted Hessian action through the transported negative gradient.
    calc
      dotProduct (sTilde k) (Matrix.toEuclideanLin (Btilde k) (sTilde k))
          = dotProduct (sTilde k) (Matrix.toEuclideanLin S⁻¹ (-A.g k)) := by rw [hAction]
      _ = dotProduct (A (k + 1) - A k) (-A.g k) := by
            simpa [sTilde, S] using
              dotProduct_weightedStep_weightedSecant_eq
                hSdet hSsymm (A (k + 1) - A k) (-A.g k)
  have hSecantPair :
      dotProduct (sTilde k) (yTilde k) =
        dotProduct (A (k + 1) - A k) (A.g (k + 1) - A.g k) := by
    -- The same fixed-weight transport preserves the secant pairing exactly.
    simpa [sTilde, yTilde, S] using
      dotProduct_weightedStep_weightedSecant_eq
        hSdet hSsymm (A (k + 1) - A k) (A.g (k + 1) - A.g k)
  calc
    dotProduct (sTilde k) (Matrix.toEuclideanLin (Btilde k) (sTilde k))
        = dotProduct (A (k + 1) - A k) (-A.g k) := hActionPair
    _ = dotProduct (A (k + 1) - A k) (A.g (k + 1) - A.g k) := by
          calc
            dotProduct (A (k + 1) - A k) (-A.g k)
                = dotProduct (A (k + 1) - A k)
                    ((A.g (k + 1) - A.g k) - A.g (k + 1)) := by
                      abel
            _ =
                dotProduct (A (k + 1) - A k) (A.g (k + 1) - A.g k) -
                  dotProduct (A (k + 1) - A k) (A.g (k + 1)) := by
                    rw [dotProduct_sub]
            _ = dotProduct (A (k + 1) - A k) (A.g (k + 1) - A.g k) := by
                  rw [hOrth', sub_zero]
    _ = dotProduct (sTilde k) (yTilde k) := hSecantPair.symm

/-- Helper for Chapter05 Theorem 5.4.16: transporting the frozen-Hessian secant defect into the
fixed square-root coordinates gives a relative weighted secant-error bound
`‖yTildeₖ - sTildeₖ‖ ≤ c σₖ ‖sTildeₖ‖`. -/
theorem weightedSecantRelativeBound_eventually
    (D : Set Point)
    (f : Point → ℝ)
    (h : HasQuasiNewtonStrongLocalMinimizerAssumptions D f)
    (A : GeneralQuasiNewtonMethod f)
    (h_tendsto : Tendsto A atTop (nhds h.xStar)) :
    let Gstar : Matrix (Fin n) (Fin n) ℝ := quasiNewtonHessianMatrix f h.xStar
    let S : Matrix (Fin n) (Fin n) ℝ := CFC.sqrt Gstar
    let sigma : ℕ → ℝ := fun k ↦ max ‖A k - h.xStar‖ ‖A (k + 1) - h.xStar‖
    let sTilde : ℕ → Point := fun k ↦ Matrix.toEuclideanLin S (A (k + 1) - A k)
    let yTilde : ℕ → Point := fun k ↦ Matrix.toEuclideanLin S⁻¹ (A.g (k + 1) - A.g k)
    ∃ c > 0, ∀ᶠ k in atTop,
      ‖yTilde k - sTilde k‖ ≤ c * sigma k * ‖sTilde k‖ := by
  dsimp
  set Gstar : Matrix (Fin n) (Fin n) ℝ := quasiNewtonHessianMatrix f h.xStar
  set S : Matrix (Fin n) (Fin n) ℝ := CFC.sqrt Gstar
  let sigma : ℕ → ℝ := fun k ↦ max ‖A k - h.xStar‖ ‖A (k + 1) - h.xStar‖
  let sTilde : ℕ → Point := fun k ↦ Matrix.toEuclideanLin S (A (k + 1) - A k)
  let yTilde : ℕ → Point := fun k ↦ Matrix.toEuclideanLin S⁻¹ (A.g (k + 1) - A.g k)
  have hGstarPos : Gstar.PosDef := by
    simpa [Gstar] using h.xStar_hessian_posDef
  have hSunit : IsUnit S := by
    -- The fixed square-root weight is invertible because the frozen Hessian is positive
    -- definite.
    simpa [S] using
      (CFC.isUnit_sqrt_iff Gstar hGstarPos.posSemidef.nonneg).2 hGstarPos.isUnit
  have hSdet : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det S).mp hSunit
  let _ := hSdet.invertible
  rcases weightedSecantPerturbation_eventually D f h A h_tendsto with ⟨c0, hc0, hTail⟩
  refine ⟨‖S⁻¹‖ * c0 + 1, by positivity, ?_⟩
  filter_upwards [hTail] with k hk
  have hRecover :
      Matrix.toEuclideanLin S⁻¹ (sTilde k) = A (k + 1) - A k := by
    -- Collapse the fixed square-root transport back to the realized step once.
    simpa [sTilde, S] using sqrtWeightedStep_recover f h A k
  have hStepNorm :
      ‖A (k + 1) - A k‖ ≤ ‖S⁻¹‖ * ‖sTilde k‖ := by
    -- The inverse square-root contributes only its operator norm to the recovered step.
    calc
      ‖A (k + 1) - A k‖ = ‖Matrix.toEuclideanLin S⁻¹ (sTilde k)‖ := by
            rw [hRecover]
      _ ≤ ‖S⁻¹‖ * ‖sTilde k‖ := by
            simpa [Matrix.toEuclideanLin_apply] using Matrix.l2_opNorm_mulVec S⁻¹ (sTilde k)
  have hsigma_nonneg : 0 ≤ sigma k := by
    dsimp [sigma]
    positivity
  have hFinal :
      ‖yTilde k - sTilde k‖ ≤
        (‖S⁻¹‖ * c0 + 1) * sigma k * ‖sTilde k‖ := by
    calc
      ‖yTilde k - sTilde k‖ ≤ c0 * sigma k * ‖A (k + 1) - A k‖ := by
            simpa [sigma, sTilde, yTilde, S] using hk
      _ ≤ c0 * sigma k * (‖S⁻¹‖ * ‖sTilde k‖) := by
            gcongr
      _ ≤ (‖S⁻¹‖ * c0 + 1) * sigma k * ‖sTilde k‖ := by
            nlinarith [hsigma_nonneg, norm_nonneg (sTilde k)]
  simpa [Gstar, S, sigma, sTilde, yTilde] using hFinal

/-- Helper for Chapter05 Theorem 5.4.16: a relative secant perturbation bound
`‖v - u‖ ≤ a ‖u‖` forces the normalized slope `⟪u, v⟫ / ‖u‖²` to stay above `1 - a`. -/
theorem oneSubLe_dotProductDivNormSq_of_norm_sub_le
    {u v : Point}
    {a : ℝ}
    (hu : u ≠ 0)
    (hsub : ‖v - u‖ ≤ a * ‖u‖) :
    1 - a ≤ dotProduct u v / ‖u‖ ^ (2 : ℕ) := by
  have hunorm_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hunorm_sq_pos : 0 < ‖u‖ ^ (2 : ℕ) := by positivity
  have hnorm_sq :
      dotProduct u u = ‖u‖ ^ (2 : ℕ) := by
    simpa [dotProduct, pow_two] using (EuclideanSpace.real_norm_sq_eq u).symm
  have hsplit :
      dotProduct u v = ‖u‖ ^ (2 : ℕ) + dotProduct u (v - u) := by
    calc
      dotProduct u v = dotProduct u ((v - u) + u) := by
          congr 1
          abel
      _ = dotProduct u (v - u) + dotProduct u u := by rw [dotProduct_add]
      _ = ‖u‖ ^ (2 : ℕ) + dotProduct u (v - u) := by rw [hnorm_sq, add_comm]
  have hinner :
      inner ℝ u (v - u) = dotProduct u (v - u) := by
    simpa [dotProduct, mul_comm] using EuclideanSpace.inner_eq_star_dotProduct u (v - u)
  have habs :
      |dotProduct u (v - u)| ≤ ‖u‖ * ‖v - u‖ := by
    rw [← hinner]
    simpa using abs_real_inner_le_norm u (v - u)
  have hlower :
      -(a * ‖u‖ ^ (2 : ℕ)) ≤ dotProduct u (v - u) := by
    have hneg :
        -(‖u‖ * ‖v - u‖) ≤ dotProduct u (v - u) := by
      exact neg_le_of_abs_le habs
    have hbound :
        ‖u‖ * ‖v - u‖ ≤ a * ‖u‖ ^ (2 : ℕ) := by
      calc
        ‖u‖ * ‖v - u‖ ≤ ‖u‖ * (a * ‖u‖) := by
              exact mul_le_mul_of_nonneg_left hsub (norm_nonneg _)
        _ = a * ‖u‖ ^ (2 : ℕ) := by
              ring
    linarith
  have hnum :
      (1 - a) * ‖u‖ ^ (2 : ℕ) ≤ dotProduct u v := by
    calc
      (1 - a) * ‖u‖ ^ (2 : ℕ) = ‖u‖ ^ (2 : ℕ) + -(a * ‖u‖ ^ (2 : ℕ)) := by
            ring
      _ ≤ ‖u‖ ^ (2 : ℕ) + dotProduct u (v - u) := by
            gcongr
      _ = dotProduct u v := hsplit.symm
  exact (le_div_iff₀ hunorm_sq_pos).2 hnum

/-- Helper for Chapter05 Theorem 5.4.16: a relative secant perturbation bound
`‖v - u‖ ≤ a ‖u‖` also forces the normalized slope `⟪u, v⟫ / ‖u‖²` to stay below `1 + a`. -/
theorem dotProductDivNormSq_le_oneAdd_of_norm_sub_le
    {u v : Point}
    {a : ℝ}
    (hu : u ≠ 0)
    (hsub : ‖v - u‖ ≤ a * ‖u‖) :
    dotProduct u v / ‖u‖ ^ (2 : ℕ) ≤ 1 + a := by
  have hunorm_sq_pos : 0 < ‖u‖ ^ (2 : ℕ) := by
    have hunorm_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
    positivity
  have hInner :
      inner ℝ u v = dotProduct u v := by
    simpa [dotProduct, mul_comm] using EuclideanSpace.inner_eq_star_dotProduct u v
  have hDotLe :
      dotProduct u v ≤ ‖u‖ * ‖v‖ := by
    have hAbs :
        |dotProduct u v| ≤ ‖u‖ * ‖v‖ := by
      rw [← hInner]
      simpa using abs_real_inner_le_norm u v
    exact le_trans (le_abs_self _) hAbs
  have hvNormUpper :
      ‖v‖ ≤ (1 + a) * ‖u‖ := by
    have hTriangle :
        ‖v‖ ≤ ‖v - u‖ + ‖u‖ := by
      calc
        ‖v‖ = ‖(v - u) + u‖ := by
          congr 1
          abel
        _ ≤ ‖v - u‖ + ‖u‖ := norm_add_le _ _
    nlinarith
  apply (div_le_iff₀ hunorm_sq_pos).2
  calc
    dotProduct u v ≤ ‖u‖ * ‖v‖ := hDotLe
    _ ≤ ‖u‖ * ((1 + a) * ‖u‖) := by
          exact mul_le_mul_of_nonneg_left hvNormUpper (norm_nonneg _)
    _ = (1 + a) * ‖u‖ ^ (2 : ℕ) := by
          ring

/-- Helper for Chapter05 Theorem 5.4.16: if the weighted secant pairings
`dotProduct s (B s)` and `dotProduct s y` agree, then the corresponding scalar
defect quotient is nonnegative by Cauchy-Schwarz. -/
theorem weightedSecantDelta_nonneg
    (B : Matrix (Fin n) (Fin n) ℝ)
    (s y : Point)
    (hs : s ≠ 0)
    (hCurv : 0 < dotProduct s y)
    (hPair : dotProduct s (Matrix.toEuclideanLin B s) = dotProduct s y) :
    0 ≤
      ‖Matrix.toEuclideanLin B s‖ ^ (2 : ℕ) / dotProduct s (Matrix.toEuclideanLin B s) -
        dotProduct s y / ‖s‖ ^ (2 : ℕ) := by
  let bs : Point := Matrix.toEuclideanLin B s
  have hCurvBs : 0 < dotProduct s bs := by
    rw [hPair]
    exact hCurv
  have hsSqPos : 0 < ‖s‖ ^ (2 : ℕ) := by
    have hsNormPos : 0 < ‖s‖ := norm_pos_iff.mpr hs
    positivity
  have hInner :
      inner ℝ s bs = dotProduct s bs := by
    simpa [dotProduct, mul_comm] using EuclideanSpace.inner_eq_star_dotProduct s bs
  have hAbs :
      |dotProduct s bs| ≤ ‖s‖ * ‖bs‖ := by
    rw [← hInner]
    simpa using abs_real_inner_le_norm s bs
  have hCauchy :
      (dotProduct s bs) ^ (2 : ℕ) ≤ ‖s‖ ^ (2 : ℕ) * ‖bs‖ ^ (2 : ℕ) := by
    have hSq :
        (dotProduct s bs) ^ (2 : ℕ) ≤ (‖s‖ * ‖bs‖) ^ (2 : ℕ) := by
      rw [sq_le_sq]
      have hMulNonneg : 0 ≤ ‖s‖ * ‖bs‖ := by positivity
      simpa [abs_of_nonneg hMulNonneg] using hAbs
    calc
      (dotProduct s bs) ^ (2 : ℕ) ≤ (‖s‖ * ‖bs‖) ^ (2 : ℕ) := hSq
      _ = ‖s‖ ^ (2 : ℕ) * ‖bs‖ ^ (2 : ℕ) := by ring
  apply sub_nonneg.mpr
  apply (div_le_div_iff₀ hsSqPos hCurvBs).2
  rw [← hPair]
  simpa [bs, pow_two, mul_comm, mul_left_comm, mul_assoc] using hCauchy

/-- Helper for Chapter05 Theorem 5.4.16: on the no-hit branch, the relative weighted secant
error forces the weighted secant slope
`dotProduct (sTildeₖ) (yTildeₖ) / ‖sTildeₖ‖²` to stay above `1 - c σₖ` eventually. -/
theorem weightedSecantSlopeLowerBound_eventually
    (D : Set Point)
    (f : Point → ℝ)
    (h : HasQuasiNewtonStrongLocalMinimizerAssumptions D f)
    (A : GeneralQuasiNewtonMethod f)
    (hBFGS : A.IsFullStepBFGSOn D)
    (h_tendsto : Tendsto A atTop (nhds h.xStar))
    (hNoHit : ¬ ∃ k0 : ℕ, A k0 = h.xStar) :
    let Gstar : Matrix (Fin n) (Fin n) ℝ := quasiNewtonHessianMatrix f h.xStar
    let S : Matrix (Fin n) (Fin n) ℝ := CFC.sqrt Gstar
    let sigma : ℕ → ℝ := fun k ↦ max ‖A k - h.xStar‖ ‖A (k + 1) - h.xStar‖
    let sTilde : ℕ → Point := fun k ↦ Matrix.toEuclideanLin S (A (k + 1) - A k)
    let yTilde : ℕ → Point := fun k ↦ Matrix.toEuclideanLin S⁻¹ (A.g (k + 1) - A.g k)
    ∃ c > 0, ∀ᶠ k in atTop,
      1 - c * sigma k ≤ dotProduct (sTilde k) (yTilde k) / ‖sTilde k‖ ^ (2 : ℕ) := by
  dsimp
  set Gstar : Matrix (Fin n) (Fin n) ℝ := quasiNewtonHessianMatrix f h.xStar
  set S : Matrix (Fin n) (Fin n) ℝ := CFC.sqrt Gstar
  let sigma : ℕ → ℝ := fun k ↦ max ‖A k - h.xStar‖ ‖A (k + 1) - h.xStar‖
  let sTilde : ℕ → Point := fun k ↦ Matrix.toEuclideanLin S (A (k + 1) - A k)
  let yTilde : ℕ → Point := fun k ↦ Matrix.toEuclideanLin S⁻¹ (A.g (k + 1) - A.g k)
  have hHessianStage :
      ∀ k : ℕ,
        (A.hessian k).PosDef ∧
          A (k + 1) - A k ≠ 0 ∧
          0 < dotProduct (A (k + 1) - A k) (A.g (k + 1) - A.g k) ∧
          Matrix.toEuclideanLin (A.hessian k) (A (k + 1) - A k) = -A.g k :=
    noHit_hessianStageData D f h A hBFGS h_tendsto hNoHit
  have hWeightedStage :
      ∀ k : ℕ,
        (S⁻¹ * A.hessian k * S⁻¹).PosDef ∧
          sTilde k ≠ 0 ∧
          0 < dotProduct (sTilde k) (yTilde k) ∧
          Matrix.toEuclideanLin (S⁻¹ * A.hessian k * S⁻¹) (sTilde k) =
            Matrix.toEuclideanLin S⁻¹ (-A.g k) := by
    intro k
    have hStage := hHessianStage k
    -- Reuse the fixed square-root weighted stage package so the scalar slope proof sees only
    -- the nonzero weighted step and the relative secant perturbation.
    simpa [sTilde, yTilde, S, Gstar] using
      sqrtConjugatedStageCore D f h A hBFGS hStage.2.1 hStage.2.2.1
  rcases weightedSecantRelativeBound_eventually D f h A h_tendsto with ⟨c, hc, hTail⟩
  refine ⟨c, hc, ?_⟩
  filter_upwards [hTail] with k hk
  have hs_ne : sTilde k ≠ 0 := (hWeightedStage k).2.1
  have hk' : ‖yTilde k - sTilde k‖ ≤ (c * sigma k) * ‖sTilde k‖ := by
    -- Repackage the transported secant bound into the exact `a * ‖u‖` shape consumed by the
    -- scalar Cauchy-Schwarz lemma.
    simpa [sigma, sTilde, yTilde, sub_eq_add_neg, mul_assoc] using hk
  -- The relative weighted secant defect is now exactly the input of the normalized
  -- Cauchy-Schwarz lower bound.
  exact
    oneSubLe_dotProductDivNormSq_of_norm_sub_le
      (u := sTilde k)
      (v := yTilde k)
      (a := c * sigma k)
      hs_ne
      hk'

/-- Helper for Chapter05 Theorem 5.4.16: a nonnegative scalar sequence is summable when it
eventually sits below a summable majorant up to a telescoping correction `ψₖ - ψₖ₊₁`
with `ψₖ ≥ 0`. -/
theorem summable_of_nonneg_of_eventually_le_add_telescoping
    (delta psi bad major : ℕ → ℝ)
    (hDeltaNonneg : ∀ n : ℕ, 0 ≤ delta n)
    (hPsiNonneg : ∀ n : ℕ, 0 ≤ psi n)
    (hStep : ∀ n : ℕ, delta n = bad n + (psi n - psi (n + 1)))
    (hBadTail : ∀ᶠ n in atTop, bad n ≤ major n)
    (hMajorNonneg : ∀ n : ℕ, 0 ≤ major n)
    (hMajorSummable : Summable major) :
    Summable delta := by
  rcases (eventually_atTop.mp hBadTail) with ⟨K, hK⟩
  have hPsiTelescoping :
      ∀ N : ℕ, K ≤ N →
        (Finset.Ico K N).sum (fun i ↦ psi i - psi (i + 1)) = psi K - psi N := by
    intro N hKN
    induction N with
    | zero =>
        have hK0 : K = 0 := by omega
        subst hK0
        simp
    | succ N ih =>
        by_cases hKN' : K ≤ N
        · calc
            (Finset.Ico K (N + 1)).sum (fun i ↦ psi i - psi (i + 1))
                = (Finset.Ico K N).sum (fun i ↦ psi i - psi (i + 1)) + (psi N - psi (N + 1)) := by
                    rw [Finset.sum_Ico_succ_top hKN']
            _ = psi K - psi (N + 1) := by
                  rw [ih hKN']
                  ring
        · have hKS : K = N + 1 := by omega
          subst hKS
          simp
  have hDeltaIcoBound :
      ∀ N : ℕ, K ≤ N →
        (Finset.Ico K N).sum delta ≤ psi K + ∑' i, major i := by
    intro N hKN
    have hDecomp :
        (Finset.Ico K N).sum delta =
          (Finset.Ico K N).sum bad + (psi K - psi N) := by
      calc
        (Finset.Ico K N).sum delta
            = (Finset.Ico K N).sum (fun i ↦ bad i + (psi i - psi (i + 1))) := by
                refine Finset.sum_congr rfl ?_
                intro i _hi
                rw [hStep i]
        _ =
            (Finset.Ico K N).sum bad +
              (Finset.Ico K N).sum (fun i ↦ psi i - psi (i + 1)) := by
                rw [Finset.sum_add_distrib]
        _ = (Finset.Ico K N).sum bad + (psi K - psi N) := by
              rw [hPsiTelescoping N hKN]
    have hBadIco :
        (Finset.Ico K N).sum bad ≤ (Finset.Ico K N).sum major := by
      refine Finset.sum_le_sum ?_
      intro i hi
      exact hK i (Finset.mem_Ico.mp hi).1
    calc
      (Finset.Ico K N).sum delta
          = (Finset.Ico K N).sum bad + (psi K - psi N) := hDecomp
      _ ≤ (Finset.Ico K N).sum major + (psi K - psi N) := by
            gcongr
      _ ≤ psi K + (Finset.Ico K N).sum major := by
            nlinarith [hPsiNonneg N]
      _ ≤ psi K + ∑' i, major i := by
            have hMajorIco :
                (Finset.Ico K N).sum major ≤ ∑' i, major i := by
              exact hMajorSummable.sum_le_tsum (Finset.Ico K N) fun _ _ ↦ hMajorNonneg _
            nlinarith
  let bound : ℝ :=
    (Finset.range K).sum delta + (psi K + ∑' i, major i)
  have hDeltaRangeBound :
      ∀ N : ℕ, (Finset.range N).sum delta ≤ bound := by
    intro N
    by_cases hKN : K ≤ N
    · calc
        (Finset.range N).sum delta
            = (Finset.range K).sum delta + (Finset.Ico K N).sum delta := by
                symm
                exact Finset.sum_range_add_sum_Ico delta hKN
        _ ≤ (Finset.range K).sum delta + (psi K + ∑' i, major i) := by
              gcongr
              exact hDeltaIcoBound N hKN
        _ = bound := by
              rfl
    · have hNK : N ≤ K := le_of_not_ge hKN
      have hPrefix :
          (Finset.range N).sum delta ≤ (Finset.range K).sum delta := by
        exact Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.range_mono hNK)
          (fun i _hi _hi' ↦ hDeltaNonneg i)
      have hBoundNonneg :
          (Finset.range K).sum delta ≤ bound := by
        dsimp [bound]
        have hTsumNonneg : 0 ≤ ∑' i, major i := by
          exact tsum_nonneg hMajorNonneg
        nlinarith [hPsiNonneg K, hTsumNonneg]
      exact hPrefix.trans hBoundNonneg
  exact summable_of_sum_range_le hDeltaNonneg hDeltaRangeBound

/-- Helper for Chapter05 Theorem 5.4.16: the squared weighted defect ratio expands as
`q * δ + (q - 1)^2` after rewriting the transported defect action and the secant pairing. -/
theorem weightedRatioSq_eq_qMulDelta_add_sq
    (B : Matrix (Fin n) (Fin n) ℝ)
    (s y : Point)
    (hs : s ≠ 0)
    (hCurv : 0 < dotProduct s y)
    (hPair : dotProduct s (Matrix.toEuclideanLin B s) = dotProduct s y) :
    (‖Matrix.toEuclideanLin (B - 1) s‖ / ‖s‖) ^ (2 : ℕ) =
      (dotProduct s y / ‖s‖ ^ (2 : ℕ)) *
        (‖Matrix.toEuclideanLin B s‖ ^ (2 : ℕ) / dotProduct s (Matrix.toEuclideanLin B s) -
          dotProduct s y / ‖s‖ ^ (2 : ℕ)) +
      (dotProduct s y / ‖s‖ ^ (2 : ℕ) - 1) ^ (2 : ℕ) := by
  let bs : Point := Matrix.toEuclideanLin B s
  have hsNormNe : ‖s‖ ≠ 0 := norm_ne_zero_iff.mpr hs
  have hInnerBs :
      inner ℝ bs s = dotProduct s bs := by
    calc
      inner ℝ bs s = dotProduct bs s := by
        simpa [dotProduct, mul_comm] using EuclideanSpace.inner_eq_star_dotProduct bs s
      _ = dotProduct s bs := by
        rw [dotProduct_comm]
  have hDefectAct :
      Matrix.toEuclideanLin (B - 1) s = bs - s := by
    simp [bs, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.sub_mulVec]
  calc
    (‖Matrix.toEuclideanLin (B - 1) s‖ / ‖s‖) ^ (2 : ℕ)
        = (‖Matrix.toEuclideanLin (B - 1) s‖ ^ (2 : ℕ)) / ‖s‖ ^ (2 : ℕ) := by
            field_simp [hsNormNe]
    _ =
        (‖bs‖ ^ (2 : ℕ) - 2 * dotProduct s bs + ‖s‖ ^ (2 : ℕ)) /
          ‖s‖ ^ (2 : ℕ) := by
            rw [hDefectAct, norm_sub_sq_real, hInnerBs]
    _ =
        (‖bs‖ ^ (2 : ℕ) - 2 * dotProduct s y + ‖s‖ ^ (2 : ℕ)) /
          ‖s‖ ^ (2 : ℕ) := by
            rw [hPair]
    _ =
        (dotProduct s y / ‖s‖ ^ (2 : ℕ)) *
          (‖Matrix.toEuclideanLin B s‖ ^ (2 : ℕ) / dotProduct s (Matrix.toEuclideanLin B s) -
            dotProduct s y / ‖s‖ ^ (2 : ℕ)) +
        (dotProduct s y / ‖s‖ ^ (2 : ℕ) - 1) ^ (2 : ℕ) := by
          rw [hPair]
          field_simp [bs, hsNormNe, hCurv.ne']
          ring

/-- Helper for Chapter05 Theorem 5.4.16: an invertible square-root coordinate change bounds the
original defect ratio by the weighted defect ratio up to the fixed factor `‖S‖²`. -/
theorem defectRatio_le_weightedRatio_of_isUnit
    (S : Matrix (Fin n) (Fin n) ℝ)
    (hSunit : IsUnit S)
    (step defectOrig defectWeighted weightedStep : Point)
    (hWeightedStep : weightedStep = Matrix.toEuclideanLin S step)
    (hDefect :
      defectWeighted = Matrix.toEuclideanLin S⁻¹ defectOrig)
    (hStepNe : step ≠ 0)
    (hWeightedStepNe : weightedStep ≠ 0) :
    ‖defectOrig‖ / ‖step‖ ≤ ‖S‖ ^ (2 : ℕ) * (‖defectWeighted‖ / ‖weightedStep‖) := by
  have hSdet : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det S).mp hSunit
  have hWeightedStepNormPos : 0 < ‖weightedStep‖ := norm_pos_iff.mpr hWeightedStepNe
  have hStepNormPos : 0 < ‖step‖ := norm_pos_iff.mpr hStepNe
  have hRecoverOrig :
      Matrix.toEuclideanLin S (Matrix.toEuclideanLin S⁻¹ defectOrig) = defectOrig := by
    apply WithLp.ofLp_injective
    have hmul :
        (S * S⁻¹).mulVec defectOrig.ofLp =
          (1 : Matrix (Fin n) (Fin n) ℝ).mulVec defectOrig.ofLp := by
      simpa using
        congrArg
          (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M.mulVec defectOrig.ofLp)
          (Matrix.mul_nonsing_inv_cancel_right
            (A := S)
            (B := (1 : Matrix (Fin n) (Fin n) ℝ))
            hSdet)
    simpa [Matrix.ofLp_toLpLin (p := (2 : ENNReal)) (q := (2 : ENNReal)), Matrix.mulVec_mulVec]
      using hmul
  have hNum :
      ‖defectOrig‖ ≤ ‖S‖ * ‖defectWeighted‖ := by
    calc
      ‖defectOrig‖ =
          ‖Matrix.toEuclideanLin S (Matrix.toEuclideanLin S⁻¹ defectOrig)‖ := by
            rw [hRecoverOrig]
      _ = ‖Matrix.toEuclideanLin S defectWeighted‖ := by
            rw [← hDefect]
      _ ≤ ‖S‖ * ‖defectWeighted‖ := by
            simpa [Matrix.toEuclideanLin_apply] using Matrix.l2_opNorm_mulVec S defectWeighted
  have hWeightedStepUpper :
      ‖weightedStep‖ ≤ ‖S‖ * ‖step‖ := by
    rw [hWeightedStep]
    simpa [Matrix.toEuclideanLin_apply] using Matrix.l2_opNorm_mulVec S step
  have hInvStep :
      ‖step‖⁻¹ ≤ ‖S‖ * ‖weightedStep‖⁻¹ := by
    have hDiv :
        ‖weightedStep‖ / ‖step‖ ≤ ‖S‖ := by
      exact (div_le_iff₀ hStepNormPos).2 hWeightedStepUpper
    calc
      ‖step‖⁻¹ = (‖weightedStep‖ / ‖step‖) * ‖weightedStep‖⁻¹ := by
            field_simp [hWeightedStepNormPos.ne']
      _ ≤ ‖S‖ * ‖weightedStep‖⁻¹ := by
            gcongr
  calc
    ‖defectOrig‖ / ‖step‖ = ‖defectOrig‖ * ‖step‖⁻¹ := by rw [div_eq_mul_inv]
    _ ≤ (‖S‖ * ‖defectWeighted‖) * ‖step‖⁻¹ := by
          gcongr
    _ ≤ (‖S‖ * ‖defectWeighted‖) * (‖S‖ * ‖weightedStep‖⁻¹) := by
          gcongr
    _ = ‖S‖ ^ (2 : ℕ) * (‖defectWeighted‖ / ‖weightedStep‖) := by
          field_simp [div_eq_mul_inv, hWeightedStepNormPos.ne']

/-- Helper for Chapter05 Theorem 5.4.16: the pointwise fixed-coordinate defect-ratio bound can be
applied uniformly along a sequence once the weighted-step and defect transports are packaged as
named sequence data. -/
theorem defectRatio_bound_of_transport
    (S : Matrix (Fin n) (Fin n) ℝ)
    (hSunit : IsUnit S)
    (step defectOrig defectWeighted weightedStep : ℕ → Point)
    (hWeightedStep : ∀ k : ℕ, weightedStep k = Matrix.toEuclideanLin S (step k))
    (hDefect : ∀ k : ℕ, defectWeighted k = Matrix.toEuclideanLin S⁻¹ (defectOrig k))
    (hStepNe : ∀ k : ℕ, step k ≠ 0)
    (hWeightedStepNe : ∀ k : ℕ, weightedStep k ≠ 0) :
    ∀ k : ℕ,
      ‖defectOrig k‖ / ‖step k‖ ≤ ‖S‖ ^ (2 : ℕ) * (‖defectWeighted k‖ / ‖weightedStep k‖) := by
  intro k
  exact
    defectRatio_le_weightedRatio_of_isUnit
      S
      hSunit
      (step k)
      (defectOrig k)
      (defectWeighted k)
      (weightedStep k)
      (hWeightedStep k)
      (hDefect k)
      (hStepNe k)
      (hWeightedStepNe k)

private theorem tailSigma_sq_summable (z : Point) (x : ℕ → Point)
    (hs : Summable (fun k => ‖x k - z‖ ^ 2)) :
    Summable (fun k => (max ‖x k - z‖ ‖x (k+1) - z‖)^2) := by
  refine (hs.add ((summable_nat_add_iff 1).mpr hs)).of_nonneg_of_le
    (fun _ => sq_nonneg _) fun k => ?_
  rcases le_total ‖x k - z‖ ‖x (k+1) - z‖ with h | h
  · rw [max_eq_right h]
    exact le_add_of_nonneg_left (sq_nonneg _)
  · rw [max_eq_left h]
    exact le_add_of_nonneg_right (sq_nonneg _)

private theorem sq_summable (z : Point) (x : ℕ → Point)
    (hs : Summable (fun k => ‖x k - z‖)) :
    Summable (fun k => ‖x k - z‖ ^ 2) := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hs.tendsto_atTop_zero.eventually (gt_mem_nhds zero_lt_one))
  apply (summable_nat_add_iff N).mp
  refine ((summable_nat_add_iff N).mpr hs).of_nonneg_of_le (fun k => sq_nonneg _) fun k => ?_
  exact pow_le_of_le_one (norm_nonneg _) (le_of_lt (hN _ (Nat.le_add_left _ _))) (by decide)

/-- The trace and log determinant increments control the weighted defect.
The two curvature denominators in (5.4.106) may be different. -/
theorem weightedRatio_tendstoZero_of_squareSummableSigma
    (sigma : ℕ → ℝ)
    (Btilde : ℕ → Matrix (Fin n) (Fin n) ℝ)
    (sTilde yTilde : ℕ → Point)
    (hTailSigma : Summable (fun k => sigma k ^ 2))
    (hWeightedStage :
      ∀ k : ℕ, (Btilde k).PosDef ∧ sTilde k ≠ 0 ∧ 0 < dotProduct (sTilde k) (yTilde k))
    (hWeightedSecantRelative :
      ∃ c > 0, ∀ᶠ k in atTop, ‖yTilde k - sTilde k‖ ≤ c * sigma k * ‖sTilde k‖)
    (hBtildeUpdate :
      ∀ k : ℕ, Btilde (k + 1) = bfgsHessianUpdate (Btilde k) (sTilde k) (yTilde k)) :
    Tendsto
      (fun k ↦ ‖Matrix.toEuclideanLin (Btilde k - 1) (sTilde k)‖ / ‖sTilde k‖)
      atTop
      (nhds 0) := by
  let psi : ℕ → ℝ := fun k ↦ Matrix.trace (Btilde k) - Real.log (Matrix.det (Btilde k))
  let M : ℕ → ℝ :=
    fun k ↦ ‖yTilde k‖ ^ (2 : ℕ) / dotProduct (sTilde k) (yTilde k)
  let r : ℕ → ℝ :=
    fun k ↦
      ‖Matrix.toEuclideanLin (Btilde k) (sTilde k)‖ ^ (2 : ℕ) /
        dotProduct (sTilde k) (Matrix.toEuclideanLin (Btilde k) (sTilde k))
  have hTraceStep :
      ∀ k : ℕ, Matrix.trace (Btilde (k + 1)) = Matrix.trace (Btilde k) + M k - r k := by
    intro k
    have hPos := (hWeightedStage k).1
    have hTraceExact :
        Matrix.trace (bfgsHessianUpdate (Btilde k) (sTilde k) (yTilde k)) =
          Matrix.trace (Btilde k) +
            ‖yTilde k‖ ^ (2 : ℕ) / dotProduct (sTilde k) (yTilde k) -
            ‖Matrix.toEuclideanLin (Btilde k) (sTilde k)‖ ^ (2 : ℕ) /
              dotProduct (sTilde k) (Matrix.toEuclideanLin (Btilde k) (sTilde k)) := by
      rw [bfgsHessianUpdate_eq_explicitBase
        (Btilde k)
        hPos.isHermitian
        (sTilde k)
        (yTilde k)]
      simp [sub_eq_add_neg, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_vecMulVec,
        EuclideanSpace.real_norm_sq_eq, dotProduct, div_eq_mul_inv, Matrix.toEuclideanLin,
        Matrix.toLpLin_apply]
      ring
    calc
      Matrix.trace (Btilde (k + 1))
          = Matrix.trace (bfgsHessianUpdate (Btilde k) (sTilde k) (yTilde k)) := by
              rw [hBtildeUpdate]
      _ =
          Matrix.trace (Btilde k) +
            ‖yTilde k‖ ^ (2 : ℕ) / dotProduct (sTilde k) (yTilde k) -
            ‖Matrix.toEuclideanLin (Btilde k) (sTilde k)‖ ^ (2 : ℕ) /
              dotProduct (sTilde k) (Matrix.toEuclideanLin (Btilde k) (sTilde k)) :=
            hTraceExact
      _ = Matrix.trace (Btilde k) + M k - r k := by
            simp [M, r]
  let P (k : ℕ) := Matrix.toEuclideanLin (Btilde k) (sTilde k)
  have hd (x y : Point) : inner ℝ x y = dotProduct x y := by
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  have hy (k : ℕ) : 0 < inner ℝ (sTilde k) (yTilde k) := by
    rw [hd]
    exact (hWeightedStage k).2.2
  have hp (k : ℕ) : 0 < inner ℝ (sTilde k) (P k) := by
    have hs : (sTilde k).ofLp ≠ 0 := by simpa using (hWeightedStage k).2.1
    rw [hd]
    simpa [dotProduct,P] using (hWeightedStage k).1.dotProduct_mulVec_pos hs
  have hs (k : ℕ) : psi (k+1) - psi k ≤
      ‖yTilde k‖^2 / inner ℝ (sTilde k) (yTilde k) - ‖P k‖^2 / inner ℝ (sTilde k) (P k) -
        Real.log (inner ℝ (sTilde k) (yTilde k) / inner ℝ (sTilde k) (P k)) := by
    have hpos := (hWeightedStage k).1
    have hdet := bfgsHessianUpdate_det_eq_secantCurvatureRatio (Btilde k) hpos
      (sTilde k) (yTilde k) (hWeightedStage k).2.2
    rw [← hBtildeUpdate] at hdet
    have hl : 0 < dotProduct (sTilde k) (P k) := by simpa only [hd] using hp k
    have hf := div_pos (hWeightedStage k).2.2 hl
    unfold psi
    rw [hTraceStep k, hdet, Real.log_mul hpos.det_pos.ne' hf.ne', hd, hd]
    unfold M r P
    linarith only
  obtain ⟨c, _, hc⟩ := hWeightedSecantRelative
  have hsum : Summable (fun k => (c * sigma k)^2) := by
    simpa only [mul_pow] using hTailSigma.mul_left (c^2)
  have ht := QuasiNewton.BFGS.directional_error hp hy (Φ := psi)
    (fun k => posDefTraceSubLogDetNonnegLocal (Btilde k) (hWeightedStage k).1)
    hs (QuasiNewton.BFGS.summable_secant_error hy hsum hc)
  simpa [P, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.sub_mulVec] using ht

/-- Helper for Chapter05 Theorem 5.4.16: on the no-hit branch, the primitive
source-facing task is the pure Hessian-model defect ratio
`‖(A.hessian k - G*) (A (k + 1) - A k)‖ / ‖A (k + 1) - A k‖ → 0`. -/
theorem hessianDefectRatio_tendstoZero_of_squareSummableDist_noHit
    (D : Set Point)
    (f : Point → ℝ)
    (h : HasQuasiNewtonStrongLocalMinimizerAssumptions D f)
    (A : GeneralQuasiNewtonMethod f)
    (hBFGS : A.IsFullStepBFGSOn D)
    (h_tendsto : Tendsto A atTop (nhds h.xStar))
    (h_summable : Summable (fun k ↦ ‖A k - h.xStar‖ ^ 2))
    (hNoHit : ¬ ∃ k0 : ℕ, A k0 = h.xStar) :
    Tendsto
      (fun k ↦
        ‖Matrix.toEuclideanLin (A.hessian k - quasiNewtonHessianMatrix f h.xStar)
            (A (k + 1) - A k)‖ /
          ‖A (k + 1) - A k‖)
      atTop
      (nhds 0) := by
  let Gstar : Matrix (Fin n) (Fin n) ℝ := quasiNewtonHessianMatrix f h.xStar
  let S : Matrix (Fin n) (Fin n) ℝ := CFC.sqrt Gstar
  let sigma : ℕ → ℝ := fun k ↦ max ‖A k - h.xStar‖ ‖A (k + 1) - h.xStar‖
  let Htilde : ℕ → Matrix (Fin n) (Fin n) ℝ := fun k ↦ S * A.matrix k * S
  let Btilde : ℕ → Matrix (Fin n) (Fin n) ℝ := fun k ↦ S⁻¹ * A.hessian k * S⁻¹
  let sTilde : ℕ → Point := fun k ↦ Matrix.toEuclideanLin S (A (k + 1) - A k)
  let yTilde : ℕ → Point := fun k ↦ Matrix.toEuclideanLin S⁻¹ (A.g (k + 1) - A.g k)
  -- Route correction: move the unresolved weighted `ψ` argument onto the Hessian-defect ratio,
  -- which is the genuine primitive output of the source proof. The next-gradient theorem below
  -- is then just the already-proved local remainder bound plus this defect limit.
  have hNotStopped : ∀ k : ℕ, A.ε < ‖A.g k‖ :=
    noHit_forces_notStopped D f h A h_tendsto hNoHit
  have hInverseStage :
      ∀ k : ℕ,
        A k ∈ D ∧
          (A.matrix k).PosDef ∧
          A (k + 1) = A k - (A.matrix k).toEuclideanLin (A.g k) ∧
          0 < dotProduct (A (k + 1) - A k) (A.g (k + 1) - A.g k) ∧
          A.matrix (k + 1) =
            bfgsInverseUpdate
              (A.matrix k) (A (k + 1) - A k) (A.g (k + 1) - A.g k) :=
    noHit_inverseStageSpec D f h A hBFGS h_tendsto hNoHit
  have hHessianStage :
      ∀ k : ℕ,
        (A.hessian k).PosDef ∧
          A (k + 1) - A k ≠ 0 ∧
          0 < dotProduct (A (k + 1) - A k) (A.g (k + 1) - A.g k) ∧
          Matrix.toEuclideanLin (A.hessian k) (A (k + 1) - A k) = -A.g k :=
    noHit_hessianStageData D f h A hBFGS h_tendsto hNoHit
  have hTailSigma : Summable (fun k => sigma k ^ 2) :=
    tailSigma_sq_summable h.xStar A h_summable
  have hWeightedStage :
      ∀ k : ℕ,
        (Btilde k).PosDef ∧
          sTilde k ≠ 0 ∧
          0 < dotProduct (sTilde k) (yTilde k) ∧
          Matrix.toEuclideanLin (Btilde k) (sTilde k) =
            Matrix.toEuclideanLin S⁻¹ (-A.g k) := by
    intro k
    have hStage := hHessianStage k
    -- Package the conjugated stage data once so the weighted tail proof can reuse it as a
    -- stable interface instead of reopening the transport algebra at each step.
    simpa [Btilde, sTilde, yTilde, S, Gstar] using
      sqrtConjugatedStageCore D f h A hBFGS hStage.2.1 hStage.2.2.1
  have hDefectTransport :
      ∀ k : ℕ,
        Matrix.toEuclideanLin (Btilde k - 1) (sTilde k) =
          Matrix.toEuclideanLin S⁻¹
            (Matrix.toEuclideanLin (A.hessian k - Gstar) (A (k + 1) - A k)) := by
    intro k
    -- Keep the original-to-weighted defect comparison behind the dedicated transport lemma.
    simpa [Btilde, sTilde, S, Gstar] using sqrtConjugatedDefect_transport f h A k
  have hFrozenSecant :
      ∃ c > 0, ∀ᶠ k in atTop,
        ‖(A.g (k + 1) - A.g k) - Matrix.toEuclideanLin Gstar (A (k + 1) - A k)‖ ≤
          c * sigma k * ‖A (k + 1) - A k‖ := by
    -- The source-facing secant perturbation is now isolated from the later weighted `ψ` step.
    simpa [Gstar, sigma] using frozenSecantPerturbation_eventually D f h A h_tendsto
  have hWeightedSecant :
      ∃ c > 0, ∀ᶠ k in atTop,
        ‖yTilde k - sTilde k‖ ≤ c * sigma k * ‖A (k + 1) - A k‖ := by
    -- Transport the frozen secant perturbation once through the fixed square-root coordinates.
    simpa [Gstar, S, sigma, yTilde, sTilde] using
      weightedSecantPerturbation_eventually D f h A h_tendsto
  have hWeightedSecantRelative :
      ∃ c > 0, ∀ᶠ k in atTop,
        ‖yTilde k - sTilde k‖ ≤ c * sigma k * ‖sTilde k‖ := by
    -- Normalize the transported secant defect to the weighted step size once, so the remaining
    -- scalar bounds no longer have to shuttle through `‖A (k + 1) - A k‖`.
    simpa [Gstar, S, sigma, sTilde, yTilde] using
      weightedSecantRelativeBound_eventually D f h A h_tendsto
  have hGstarPos : Gstar.PosDef := by
    simpa [Gstar] using h.xStar_hessian_posDef
  have hSunit : IsUnit S := by
    -- The fixed square-root weight is invertible because the frozen Hessian is positive
    -- definite.
    simpa [S] using
      (CFC.isUnit_sqrt_iff Gstar hGstarPos.posSemidef.nonneg).2 hGstarPos.isUnit
  have hSdet : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det S).mp hSunit
  let _ := hSdet.invertible
  have hStrans : S.transpose = S := by
    -- Over `ℝ`, the positive square root is symmetric.
    simpa [S, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      (CFC.sqrt_nonneg Gstar).star_eq
  have hSsymm : S.IsSymm := by
    exact hStrans
  have hSinvDet : IsUnit (S⁻¹).det := Matrix.isUnit_nonsing_inv_det (A := S) hSdet
  have hHtildeInverseUpdate :
      ∀ k : ℕ,
        Htilde (k + 1) = bfgsInverseUpdate (Htilde k) (sTilde k) (yTilde k) := by
    intro k
    rcases hInverseStage k with ⟨_hMem, _hPos, _hStep, _hCurv, hUpdate⟩
    -- Route correction: prove the weighted inverse recursion once in the `Htilde` spelling
    -- before crossing to the Hessian-side `Btilde` update.
    calc
      Htilde (k + 1)
          = S *
              bfgsInverseUpdate
                (A.matrix k)
                (A (k + 1) - A k)
                (A.g (k + 1) - A.g k) *
              S := by
                simpa [Htilde] using congrArg (fun M : Matrix (Fin n) (Fin n) ℝ ↦ S * M * S) hUpdate
      _ = bfgsInverseUpdate (Htilde k) (sTilde k) (yTilde k) := by
            rw [bfgsInverseUpdate_conjugate_weighted hSdet hSsymm]
  have hHtildePos :
      ∀ k : ℕ, (Htilde k).PosDef := by
    intro k
    have hStage := hInverseStage k
    -- Conjugating a positive-definite inverse Hessian by the fixed square root preserves
    -- positive definiteness.
    simpa [Htilde, Matrix.conjTranspose_eq_transpose_of_trivial, hSsymm.eq] using
      hStage.2.1.conjTranspose_mul_mul_same
        (B := S)
        (Matrix.mulVec_injective_of_isUnit hSunit)
  have hBtilde_eq_Htilde_inv :
      ∀ k : ℕ, Btilde k = (Htilde k)⁻¹ := by
    intro k
    have hHdet : IsUnit (A.matrix k).det := by
      exact isUnit_iff_ne_zero.mpr (ne_of_gt (hInverseStage k).2.1.det_pos)
    -- The weighted Hessian model is exactly the inverse of the weighted inverse model after one
    -- fixed square-root conjugation calculation.
    calc
      Btilde k = S⁻¹ * (A.matrix k)⁻¹ * S⁻¹ := by
            simp [Btilde, GeneralQuasiNewtonMethod.hessian]
      _ = (S * A.matrix k * S)⁻¹ := by
            rw [matrix_inverse_conjugate_squareRootCoordinates hSdet hHdet]
      _ = (Htilde k)⁻¹ := by
            simp [Htilde]
  have hBtildeUpdate :
      ∀ k : ℕ,
        Btilde (k + 1) = bfgsHessianUpdate (Btilde k) (sTilde k) (yTilde k) := by
    intro k
    have hStage := hWeightedStage k
    -- Cross from the weighted inverse recursion to the weighted Hessian recursion exactly once
    -- through the inverse/Hessian bridge.
    calc
      Btilde (k + 1) = (Htilde (k + 1))⁻¹ := by rw [hBtilde_eq_Htilde_inv]
      _ = (bfgsInverseUpdate (Htilde k) (sTilde k) (yTilde k))⁻¹ := by
            rw [hHtildeInverseUpdate]
      _ = bfgsHessianUpdate ((Htilde k)⁻¹) (sTilde k) (yTilde k) := by
            exact
              bfgsInverseUpdate_inv_eq_bfgsHessianUpdate_local
                (Htilde k) (hHtildePos k) (sTilde k) (yTilde k) hStage.2.2.1
      _ = bfgsHessianUpdate (Btilde k) (sTilde k) (yTilde k) := by
            rw [hBtilde_eq_Htilde_inv]
  let weightedRatio : ℕ → ℝ :=
    fun k ↦
      ‖Matrix.toEuclideanLin (Btilde k - 1) (sTilde k)‖ /
        ‖sTilde k‖
  have hWeightedZero : Tendsto weightedRatio atTop (nhds 0) := by
    exact
      weightedRatio_tendstoZero_of_squareSummableSigma
        sigma
        Btilde
        sTilde
        yTilde
        hTailSigma
        (fun k ↦ ⟨(hWeightedStage k).1, (hWeightedStage k).2.1, (hWeightedStage k).2.2.1⟩)
        hWeightedSecantRelative
        hBtildeUpdate
  have hStepNeAll :
      ∀ k : ℕ, A (k + 1) - A k ≠ 0 := by
    intro k
    exact (hHessianStage k).2.1
  have hWeightedStepNeAll :
      ∀ k : ℕ, sTilde k ≠ 0 := by
    intro k
    exact (hWeightedStage k).2.1
  let stepSeq : ℕ → Point := fun k ↦ A (k + 1) - A k
  let defectOrigSeq : ℕ → Point :=
    fun k ↦ Matrix.toEuclideanLin (A.hessian k - Gstar) (stepSeq k)
  let defectWeightedSeq : ℕ → Point :=
    fun k ↦ Matrix.toEuclideanLin (Btilde k - 1) (sTilde k)
  have hWeightedStepSeq :
      ∀ k : ℕ, sTilde k = Matrix.toEuclideanLin S (stepSeq k) := by
    intro k
    rfl
  have hDefectSeqTransport :
      ∀ k : ℕ, defectWeightedSeq k = Matrix.toEuclideanLin S⁻¹ (defectOrigSeq k) := by
    intro k
    simpa [stepSeq, defectOrigSeq, defectWeightedSeq] using hDefectTransport k
  have hStepSeqNe :
      ∀ k : ℕ, stepSeq k ≠ 0 := by
    intro k
    simpa [stepSeq] using hStepNeAll k
  have hOriginalBound :
      ∀ k : ℕ,
        ‖Matrix.toEuclideanLin (A.hessian k - Gstar) (A (k + 1) - A k)‖ /
          ‖A (k + 1) - A k‖ ≤
          ‖S‖ ^ (2 : ℕ) * weightedRatio k := by
    intro k
    have hBound :=
      defectRatio_bound_of_transport
        S
        hSunit
        stepSeq
        defectOrigSeq
        defectWeightedSeq
        sTilde
        hWeightedStepSeq
        hDefectSeqTransport
        hStepSeqNe
        hWeightedStepNeAll
        k
    simpa [stepSeq, defectOrigSeq, defectWeightedSeq, weightedRatio] using hBound
  have hNonneg :
      ∀ᶠ k in atTop,
        0 ≤
          ‖Matrix.toEuclideanLin (A.hessian k - Gstar) (A (k + 1) - A k)‖ /
            ‖A (k + 1) - A k‖ := by
    exact Eventually.of_forall fun k ↦ div_nonneg (norm_nonneg _) (norm_nonneg _)
  have hUpper :
      ∀ᶠ k in atTop,
        ‖Matrix.toEuclideanLin (A.hessian k - Gstar) (A (k + 1) - A k)‖ /
            ‖A (k + 1) - A k‖ ≤
          ‖S‖ ^ (2 : ℕ) * weightedRatio k := by
    exact Eventually.of_forall hOriginalBound
  have hMajor :
      Tendsto (fun k ↦ ‖S‖ ^ (2 : ℕ) * weightedRatio k) atTop (nhds 0) := by
    simpa using hWeightedZero.const_mul (‖S‖ ^ (2 : ℕ))
  -- The weighted scalar recursion controls the transported defect, and the fixed square-root
  -- coordinate change only contributes a harmless constant factor.
  exact squeeze_zero' hNonneg hUpper hMajor

/-- Helper for Chapter05 Theorem 5.4.16: on the no-hit branch, the primitive
source-facing next-gradient ratio tends to `0` once the local Hessian remainder and the pure
Hessian-model defect ratio are both known to vanish. -/
theorem nextGradientRatio_tendstoZero_of_squareSummableDist_noHit
    (D : Set Point)
    (f : Point → ℝ)
    (h : HasQuasiNewtonStrongLocalMinimizerAssumptions D f)
    (A : GeneralQuasiNewtonMethod f)
    (hBFGS : A.IsFullStepBFGSOn D)
    (h_tendsto : Tendsto A atTop (nhds h.xStar))
    (h_summable : Summable (fun k ↦ ‖A k - h.xStar‖ ^ 2))
    (hNoHit : ¬ ∃ k0 : ℕ, A k0 = h.xStar) :
    Tendsto (fun k ↦ ‖A.g (k + 1)‖ / ‖A (k + 1) - A k‖) atTop (nhds 0) := by
  have hRemainder :
      Tendsto
        (fun k ↦
          ‖(A.g (k + 1) - A.g k) -
              Matrix.toEuclideanLin (quasiNewtonHessianMatrix f h.xStar) (A (k + 1) - A k)‖ /
            ‖A (k + 1) - A k‖)
        atTop
        (nhds 0) :=
    normalizedGradientSecantError_tendstoZero D f h A h_tendsto
  have hDefect :
      Tendsto
        (fun k ↦
          ‖Matrix.toEuclideanLin (A.hessian k - quasiNewtonHessianMatrix f h.xStar)
              (A (k + 1) - A k)‖ /
            ‖A (k + 1) - A k‖)
        atTop
        (nhds 0) :=
    hessianDefectRatio_tendstoZero_of_squareSummableDist_noHit
      D f h A hBFGS h_tendsto h_summable hNoHit
  have hNonneg :
      ∀ᶠ k in atTop, 0 ≤ ‖A.g (k + 1)‖ / ‖A (k + 1) - A k‖ := by
    exact Eventually.of_forall fun k ↦ div_nonneg (norm_nonneg _) (norm_nonneg _)
  have hUpper :
      ∀ᶠ k in atTop,
        ‖A.g (k + 1)‖ / ‖A (k + 1) - A k‖ ≤
          ‖(A.g (k + 1) - A.g k) -
              Matrix.toEuclideanLin (quasiNewtonHessianMatrix f h.xStar) (A (k + 1) - A k)‖ /
            ‖A (k + 1) - A k‖ +
          ‖Matrix.toEuclideanLin (A.hessian k - quasiNewtonHessianMatrix f h.xStar)
              (A (k + 1) - A k)‖ /
            ‖A (k + 1) - A k‖ := by
    exact Eventually.of_forall fun k ↦
      nextGradientRatio_le_normalizedSecantError_add_hessianDefect D f h A hBFGS k
  have hMajor :
      Tendsto
        (fun k ↦
          ‖(A.g (k + 1) - A.g k) -
              Matrix.toEuclideanLin (quasiNewtonHessianMatrix f h.xStar) (A (k + 1) - A k)‖ /
            ‖A (k + 1) - A k‖ +
          ‖Matrix.toEuclideanLin (A.hessian k - quasiNewtonHessianMatrix f h.xStar)
              (A (k + 1) - A k)‖ /
            ‖A (k + 1) - A k‖)
        atTop
        (nhds 0) := by
    simpa using hRemainder.add hDefect
  -- The pointwise split reduces the next-gradient ratio to the local Hessian remainder plus the
  -- weighted Hessian-model defect, both of which now tend to `0`.
  exact squeeze_zero' hNonneg hUpper hMajor

/-- Helper for Chapter05 Theorem 5.4.16: on the no-hit branch, the remaining BFGS-specific task
is the pure Hessian-model defect ratio
`‖(A.hessian k - G*) (A (k + 1) - A k)‖ / ‖A (k + 1) - A k‖ → 0`. -/
theorem weightedHessianDefectRatio_tendstoZero_of_squareSummableDist
    (D : Set Point)
    (f : Point → ℝ)
    (h : HasQuasiNewtonStrongLocalMinimizerAssumptions D f)
    (A : GeneralQuasiNewtonMethod f)
    (hBFGS : A.IsFullStepBFGSOn D)
    (h_tendsto : Tendsto A atTop (nhds h.xStar))
    (h_summable : Summable (fun k ↦ ‖A k - h.xStar‖ ^ 2))
    (hNoHit : ¬ ∃ k0 : ℕ, A k0 = h.xStar) :
    Tendsto
      (fun k ↦
        ‖Matrix.toEuclideanLin (A.hessian k - quasiNewtonHessianMatrix f h.xStar)
            (A (k + 1) - A k)‖ /
          ‖A (k + 1) - A k‖)
      atTop
      (nhds 0) := by
  -- The weighted defect ratio is now the primitive no-hit theorem-local target, so this later
  -- compatibility wrapper only forwards to that dedicated result.
  exact
    hessianDefectRatio_tendstoZero_of_squareSummableDist_noHit
      D f h A hBFGS h_tendsto h_summable hNoHit

/-- Helper for Chapter05 Theorem 5.4.16: after the canonical secant/residual reduction, the only
remaining source-specific step is the BFGS estimate
`‖A.g (k + 1)‖ / ‖A (k + 1) - A k‖ → 0` under the summable-distance hypothesis. -/
theorem nextGradientRatio_tendstoZero_of_squareSummableDist
    (D : Set Point)
    (f : Point → ℝ)
    (h : HasQuasiNewtonStrongLocalMinimizerAssumptions D f)
    (A : GeneralQuasiNewtonMethod f)
    (hBFGS : A.IsFullStepBFGSOn D)
    (h_tendsto : Tendsto A atTop (nhds h.xStar))
    (h_summable : Summable (fun k ↦ ‖A k - h.xStar‖ ^ 2)) :
    Tendsto (fun k ↦ ‖A.g (k + 1)‖ / ‖A (k + 1) - A k‖) atTop (nhds 0) := by
  by_cases hHit : ∃ k0 : ℕ, A k0 = h.xStar
  · rcases hHit with ⟨k0, hk0⟩
    -- The exact-hit branch is already a frozen tail, so the quotient is eventually zero.
    exact nextGradientRatio_tendstoZero_of_hit_xStar D f h A hBFGS hk0
  · exact
      nextGradientRatio_tendstoZero_of_squareSummableDist_noHit
        D f h A hBFGS h_tendsto h_summable hHit

/-- Helper for Chapter05 Theorem 5.4.16: the source inequalities `(5.4.103)`-`(5.4.111)` show
that the Hessian-side secant-error ratio for the full-step BFGS run tends to
`0` whenever `A ⟶ h.xStar` and `∑' k, ‖A k - h.xStar‖ ^ 2 < ∞`. -/
theorem bfgs_hessianSecantError_tendsto_zero_of_tendsto_and_squareSummable
    (D : Set Point)
    (f : Point → ℝ)
    (h : HasQuasiNewtonStrongLocalMinimizerAssumptions D f)
    (A : GeneralQuasiNewtonMethod f)
    (hBFGS : A.IsFullStepBFGSOn D)
    (h_tendsto : Tendsto A atTop (nhds h.xStar))
    (h_summable : Summable (fun k ↦ ‖A k - h.xStar‖ ^ 2)) :
    Tendsto (quasiNewtonHessianSecantErrorRatio f h.xStar A.hessian A) atTop (nhds 0) := by
  -- Route correction: Theorem 5.4.3 already reduces the Hessian-side secant limit to the
  -- residual ratio, so the only missing source-specific step is the tail bound.
  exact
    (bfgs_hessianSecantError_tendsto_zero_iff_nextGradientRatio_tendsto_zero
      D f h A hBFGS h_tendsto).2 <|
      nextGradientRatio_tendstoZero_of_squareSummableDist
        D f h A hBFGS h_tendsto h_summable

end SunYuanBFGS

open SunYuanBFGS

/-- Chapter05 Theorem 5.4.16: let `f : ℝ^n → ℝ` satisfy the standing Chapter 5 strong-local
minimizer assumptions `HasQuasiNewtonStrongLocalMinimizerAssumptions D f`. If `A` is a full-step
BFGS run on `D`, `A ⟶ h.xStar`, and
`∑' k, ‖A k - h.xStar‖ ^ 2 < ∞`,
then `A` converges to `h.xStar` at a superlinear rate. -/
theorem bfgs_hasSuperlinearConvergenceTo_of_tendsto_minimizer_and_squareSummable_dist
    (D : Set Point)
    (f : Point → ℝ)
    (h : HasQuasiNewtonStrongLocalMinimizerAssumptions D f)
    (A : GeneralQuasiNewtonMethod f)
    (hBFGS : A.IsFullStepBFGSOn D)
    (h_tendsto : Tendsto A atTop (nhds h.xStar))
    (h_summable : Summable (fun k ↦ ‖A k - h.xStar‖ ^ 2)) :
    HasSuperlinearConvergenceTo A h.xStar := by
  -- First convert the source summability hypothesis into the Hessian-side secant-error limit.
  have hSecant :
      Tendsto (quasiNewtonHessianSecantErrorRatio f h.xStar A.hessian A) atTop (nhds 0) :=
    bfgs_hessianSecantError_tendsto_zero_of_tendsto_and_squareSummable
      D f h A hBFGS h_tendsto h_summable
  -- Then use the earlier Chapter 5 secant-ratio theorem to obtain `Q`-superlinear convergence.
  have hQ : HasQSuperlinearConvergenceTo A h.xStar :=
    bfgs_qSuperlinear_of_hessianSecantError_tendsto_zero D f h A hBFGS h_tendsto hSecant
  -- Finally upgrade `Q`-superlinear convergence to the Chapter 3 little-`o` owner using the
  -- frozen-tail property at exact hits of `h.xStar`.
  exact
    hasSuperlinearConvergenceTo_of_hasQSuperlinearConvergenceTo_and_step_stable hQ
      (bfgs_next_eq_xStar_of_eq_xStar D f h A hBFGS)

/-- The summability assumption (5.4.102) implies the square summability
used in the stronger full-step result. -/
theorem bfgs_hasSuperlinearConvergenceTo_of_tendsto_minimizer_and_summable_dist
    (D : Set Point)
    (f : Point → ℝ)
    (h : HasQuasiNewtonStrongLocalMinimizerAssumptions D f)
    (A : GeneralQuasiNewtonMethod f)
    (hBFGS : A.IsFullStepBFGSOn D)
    (h_tendsto : Tendsto A atTop (nhds h.xStar))
    (h_summable : Summable (fun k ↦ ‖A k - h.xStar‖)) :
    HasSuperlinearConvergenceTo A h.xStar :=
  bfgs_hasSuperlinearConvergenceTo_of_tendsto_minimizer_and_squareSummable_dist
    D f h A hBFGS h_tendsto (sq_summable h.xStar A h_summable)

/-- The original distance-ratio conclusion also holds if the method stops. -/
theorem bfgs_hasQSuperlinearConvergenceTo_of_tendsto_minimizer_and_summable_dist
    (D : Set Point) (f : Point → ℝ)
    (h : HasQuasiNewtonStrongLocalMinimizerAssumptions D f)
    (A : GeneralQuasiNewtonMethod f) (hBFGS : A.IsFullStepBFGSOn D)
    (h_tendsto : Tendsto A atTop (nhds h.xStar))
    (h_summable : Summable (fun k ↦ ‖A k - h.xStar‖)) :
    HasQSuperlinearConvergenceTo A h.xStar :=
  bfgs_qSuperlinear_of_hessianSecantError_tendsto_zero D f h A hBFGS h_tendsto
    (bfgs_hessianSecantError_tendsto_zero_of_tendsto_and_squareSummable
      D f h A hBFGS h_tendsto (sq_summable h.xStar A h_summable))

end Chapter05Theorem5416
