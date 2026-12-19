/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter05.Assumption_5_4_2
import SunYuanOptimizationTheoryMethods.Chapter05.Theorem_5_4_3
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Order.Filter.Basic

noncomputable section

open Filter
open scoped Matrix.Norms.L2Operator

section Chapter05Theorem546

variable {n : ℕ}

local notation "Point" => EuclideanSpace ℝ (Fin n)
local notation "MatrixN" => Matrix (Fin n) (Fin n) ℝ

-- Domain sampling:
-- * primary domain: local quasi-Newton superlinear convergence for smooth objectives on the
--   Euclidean matrix model of `ℝ^n`.
-- * sampled owner declarations in this domain:
--   `quasiNewtonSecantErrorRatio` from `Theorem_5_4_3`,
--   `HasQSuperlinearConvergenceTo` from `Chapter01.Definition_1_5_extra_1`,
--   `quasiNewtonHessianMatrix` from `Assumption_5_4_2`,
--   `Matrix.toEuclideanLin` / `Matrix.toEuclideanCLM` for the concrete matrix action bridge.
-- * best owner abstraction: `quasiNewtonSecantErrorRatio` is the core/canonical secant-error
--   owner; the Hessian-side ratio below is only a source-facing matrix-model bridge/view.
-- * primitive data for the theorem: the objective `f`, the Assumption 5.4.2 package `h`, the
--   Hessian-approximation sequence `B`, the iterate sequence `x`, and the quasi-Newton update.
-- * derived API: the Hessian-side secant-error ratio expressed by reusing the canonical owner
--   from `Theorem_5_4_3`.

/-- The Hessian-side secant-error ratio
`‖(B k - quasiNewtonHessianMatrix f xStar) (x (k + 1) - x k)‖ / ‖x (k + 1) - x k‖`,
presented as the Euclidean matrix-model view of the canonical secant-error owner
`quasiNewtonSecantErrorRatio` from `Theorem_5_4_3`. -/
abbrev quasiNewtonHessianSecantErrorRatio
    (f : Point → ℝ)
    (xStar : Point)
    (B : ℕ → MatrixN)
    (x : ℕ → Point) : ℕ → ℝ :=
  quasiNewtonSecantErrorRatio (gradient f) xStar
    (fun k ↦
      (Matrix.toEuclideanCLM : MatrixN ≃⋆ₐ[ℝ] Point →L[ℝ] Point) (B k))
    x

/-- `quasiNewtonHessianSecantErrorRatio` is exactly the Chapter 5 matrix-model specialization of
the canonical secant-error owner `quasiNewtonSecantErrorRatio`. -/
@[simp] theorem quasiNewtonHessianSecantErrorRatio_eq_secantErrorRatio
    (f : Point → ℝ)
    (xStar : Point)
    (B : ℕ → MatrixN)
    (x : ℕ → Point) :
    quasiNewtonHessianSecantErrorRatio f xStar B x =
      quasiNewtonSecantErrorRatio (gradient f) xStar
        (fun k ↦
          (Matrix.toEuclideanCLM : MatrixN ≃⋆ₐ[ℝ] Point →L[ℝ] Point) (B k))
        x :=
  rfl

/-- Evaluating `quasiNewtonHessianSecantErrorRatio f xStar B x` at `k` returns the textbook
ratio on the step `x (k + 1) - x k`. -/
@[simp] theorem quasiNewtonHessianSecantErrorRatio_apply
    (f : Point → ℝ)
    (xStar : Point)
    (B : ℕ → MatrixN)
    (x : ℕ → Point)
    (k : ℕ) :
    quasiNewtonHessianSecantErrorRatio f xStar B x k =
      ‖Matrix.toEuclideanLin
          (B k - quasiNewtonHessianMatrix f xStar) (x (k + 1) - x k)‖ /
        ‖x (k + 1) - x k‖ := by
  rw [quasiNewtonHessianSecantErrorRatio_eq_secantErrorRatio, quasiNewtonSecantErrorRatio_apply]
  have hHessian :
      (Matrix.toEuclideanCLM : MatrixN ≃⋆ₐ[ℝ] Point →L[ℝ] Point)
          (quasiNewtonHessianMatrix f xStar) =
        fderiv ℝ (gradient f) xStar := by
    rw [quasiNewtonHessianMatrix_eq]
    simp [hessianAt]
  have hCLM :
      (Matrix.toEuclideanCLM : MatrixN ≃⋆ₐ[ℝ] Point →L[ℝ] Point)
          (B k - quasiNewtonHessianMatrix f xStar) =
        (Matrix.toEuclideanCLM : MatrixN ≃⋆ₐ[ℝ] Point →L[ℝ] Point) (B k) -
          fderiv ℝ (gradient f) xStar := by
    rw [map_sub, hHessian]
  rw [← hCLM]
  simpa using
    congrArg
      (fun T : Point →ₗ[ℝ] Point ↦ ‖T (x (k + 1) - x k)‖ / ‖x (k + 1) - x k‖)
      (Matrix.coe_toEuclideanCLM_eq_toEuclideanLin (B k - quasiNewtonHessianMatrix f xStar))

/-- Helper for Chapter05 Theorem 5.4.6: convergence of the iterate sequence to `h.xStar`
forces a tail of the run to stay inside the source ball `Metric.ball h.xStar h.ε`. -/
lemma tailEventuallyInSourceBall
    {D : Set Point}
    (h : HasQuasiNewtonStrongLocalMinimizerAssumptions D f)
    (x : ℕ → Point)
    (hx : Tendsto x atTop (nhds h.xStar)) :
    ∃ N : ℕ, ∀ k : ℕ, x (N + k) ∈ Metric.ball h.xStar h.ε := by
  -- Convert convergence to eventual membership in the local source ball.
  have hEventually :
      ∀ᶠ k in atTop, x k ∈ Metric.ball h.xStar h.ε := by
    exact hx.eventually (Metric.ball_mem_nhds h.xStar h.ε_pos)
  rcases Filter.eventually_atTop.1 hEventually with ⟨N, hN⟩
  refine ⟨N, ?_⟩
  intro k
  exact hN (N + k) (Nat.le_add_right N k)

/-- Helper for Chapter05 Theorem 5.4.6: positive-definite Hessian approximations become
invertible Euclidean operators after applying `Matrix.toEuclideanCLM`. -/
lemma matrixToEuclideanIsInvertibleOfPosDef
    (B : ℕ → MatrixN)
    (N : ℕ)
    (hB_posDef : ∀ k : ℕ, (B k).PosDef) :
    ∀ k : ℕ,
      ((Matrix.toEuclideanCLM : MatrixN ≃⋆ₐ[ℝ] Point →L[ℝ] Point)
        (B (N + k))).IsInvertible := by
  intro k
  -- Transport the matrix inverse identities to the Euclidean operator model.
  -- Local instance justification (instance): positive definiteness gives an invertible matrix,
  -- and the induced inverse is needed only for the matrix-side simplifications below.
  let _ : Invertible (B (N + k)) := (hB_posDef (N + k)).isUnit.invertible
  refine ContinuousLinearMap.IsInvertible.of_inverse
    (g := (Matrix.toEuclideanCLM : MatrixN ≃⋆ₐ[ℝ] Point →L[ℝ] Point) ((B (N + k))⁻¹)) ?_ ?_
  · ext x i
    change ((Matrix.toEuclideanLin (B (N + k)))
        (Matrix.toEuclideanLin ((B (N + k))⁻¹) x)).ofLp i = x.ofLp i
    simp [Matrix.mulVec_mulVec]
  · ext x i
    change ((Matrix.toEuclideanLin ((B (N + k))⁻¹))
        (Matrix.toEuclideanLin (B (N + k)) x)).ofLp i = x.ofLp i
    simp [Matrix.mulVec_mulVec]

/-- Helper for Chapter05 Theorem 5.4.6: after transporting a positive-definite matrix to the
Euclidean operator model, its canonical inverse is the transported matrix inverse. -/
lemma matrixToEuclideanInverse_eq_matrixInverse
    (B : ℕ → MatrixN)
    (N : ℕ)
    (hB_posDef : ∀ k : ℕ, (B k).PosDef) :
    ∀ k : ℕ,
      (((Matrix.toEuclideanCLM : MatrixN ≃⋆ₐ[ℝ] Point →L[ℝ] Point)
          (B (N + k))).inverse =
        (Matrix.toEuclideanCLM : MatrixN ≃⋆ₐ[ℝ] Point →L[ℝ] Point)
          ((B (N + k))⁻¹)) := by
  intro k
  -- Reuse the same matrix inverse identities, now packaged in the `.inverse` spelling.
  -- Local instance justification (instance): positive definiteness gives an invertible matrix,
  -- and the induced inverse is needed only for the matrix-side simplifications below.
  let _ : Invertible (B (N + k)) := (hB_posDef (N + k)).isUnit.invertible
  have hLeft :
      ((Matrix.toEuclideanCLM : MatrixN ≃⋆ₐ[ℝ] Point →L[ℝ] Point) (B (N + k))) ∘L
          (Matrix.toEuclideanCLM : MatrixN ≃⋆ₐ[ℝ] Point →L[ℝ] Point)
            ((B (N + k))⁻¹) =
        ContinuousLinearMap.id ℝ Point := by
    ext x i
    change ((Matrix.toEuclideanLin (B (N + k)))
        (Matrix.toEuclideanLin ((B (N + k))⁻¹) x)).ofLp i = x.ofLp i
    simp [Matrix.mulVec_mulVec]
  have hRight :
      ((Matrix.toEuclideanCLM : MatrixN ≃⋆ₐ[ℝ] Point →L[ℝ] Point) ((B (N + k))⁻¹)) ∘L
          (Matrix.toEuclideanCLM : MatrixN ≃⋆ₐ[ℝ] Point →L[ℝ] Point)
            (B (N + k)) =
        ContinuousLinearMap.id ℝ Point := by
    ext x i
    change ((Matrix.toEuclideanLin ((B (N + k))⁻¹))
        (Matrix.toEuclideanLin (B (N + k)) x)).ofLp i = x.ofLp i
    simp [Matrix.mulVec_mulVec]
  exact ContinuousLinearMap.inverse_eq hLeft hRight

/-- Helper for Chapter05 Theorem 5.4.6: `Q`-superlinear convergence is unchanged after dropping
a finite prefix of the iterate sequence. -/
lemma hasQSuperlinearConvergenceTo_natShift
    {x : ℕ → Point}
    {xStar : Point}
    (N : ℕ)
    (h : HasQSuperlinearConvergenceTo x xStar) :
    HasQSuperlinearConvergenceTo (fun k ↦ x (N + k)) xStar := by
  rw [hasQSuperlinearConvergenceTo_iff] at h ⊢
  refine ⟨?_, ?_⟩
  · -- A finite prefix does not affect convergence of the iterates themselves.
    have hTail :
        Tendsto (fun k : ℕ ↦ x (k + N)) atTop (nhds xStar) := by
      exact (Filter.tendsto_add_atTop_iff_nat N).2 h.1
    simpa [Nat.add_comm] using hTail
  · -- The same finite-shift transport applies to the Chapter 1 error ratio.
    have hTailRatio :
        Tendsto (fun k : ℕ ↦ qErrorRatio x xStar 1 (k + N)) atTop (nhds 0) := by
      exact (Filter.tendsto_add_atTop_iff_nat N).2 h.2
    convert hTailRatio using 1
    ext k
    simp [qErrorRatio_apply, Nat.add_assoc, Nat.add_comm]

/-- Chapter05 Theorem 5.4.6: let `f : ℝ^n → ℝ` satisfy
`HasQuasiNewtonStrongLocalMinimizerAssumptions D f`. Consider the quasi-Newton iteration
`x (k + 1) = x k - B k⁻¹ ∇f(x k)`, where the Hessian approximations `B k` are positive
definite. If `x` converges to the limit
point `h.xStar`, then `x` converges to `h.xStar` `Q`-superlinearly exactly when the Hessian-side
secant-error ratio
`‖(B k - quasiNewtonHessianMatrix f h.xStar) (x (k + 1) - x k)‖ / ‖x (k + 1) - x k‖`
tends to `0`. -/
theorem quasiNewton_superlinear_iff_hessianSecantErrorRatio_tendsto_zero
    {D : Set Point}
    (f : Point → ℝ)
    (h : HasQuasiNewtonStrongLocalMinimizerAssumptions D f)
    (B : ℕ → MatrixN)
    (x : ℕ → Point)
    (hB_posDef : ∀ k : ℕ, (B k).PosDef)
    (h_update :
      ∀ k : ℕ, x (k + 1) = x k - Matrix.toEuclideanLin ((B k)⁻¹) (gradient f (x k)))
    (hx : Tendsto x atTop (nhds h.xStar)) :
    HasQSuperlinearConvergenceTo x h.xStar ↔
      Tendsto (quasiNewtonHessianSecantErrorRatio f h.xStar B x) atTop (nhds 0) := by
  -- Route correction: Assumption 5.4.2 only controls the Hessian on the local source ball, so
  -- first cut to a tail that stays in that ball and then invoke Theorem 5.4.3 there.
  let hLocal :
      HasQuasiNewtonLocalConvergenceAssumptions (Metric.ball h.xStar h.ε) (gradient f) :=
    h.toHasScaledQuasiNewtonLocalAssumptions.toHasQuasiNewtonLocalConvergenceAssumptions
      h.gradient_eq_zero
  rcases tailEventuallyInSourceBall h x hx with ⟨N, hTailBall⟩
  let xTail : ℕ → Point := fun k ↦ x (N + k)
  let BTail : ℕ → Point →L[ℝ] Point := fun k ↦
    (Matrix.toEuclideanCLM : MatrixN ≃⋆ₐ[ℝ] Point →L[ℝ] Point) (B (N + k))
  have hBTailInvertible : ∀ k : ℕ, (BTail k).IsInvertible := by
    intro k
    simpa [BTail] using matrixToEuclideanIsInvertibleOfPosDef B N hB_posDef k
  have hTailUpdate :
      ∀ k : ℕ, xTail (k + 1) = xTail k - (BTail k).inverse (gradient f (xTail k)) := by
    intro k
    -- Normalize the matrix inverse into the operator inverse spelling used by Theorem 5.4.3.
    rw [matrixToEuclideanInverse_eq_matrixInverse B N hB_posDef k]
    change
      x (N + (k + 1)) =
        x (N + k) -
          Matrix.toEuclideanLin ((B (N + k))⁻¹) (gradient f (x (N + k)))
    simpa [xTail, BTail, Nat.add_assoc] using h_update (N + k)
  have hTailMem : ∀ k : ℕ, xTail k ∈ Metric.ball h.xStar h.ε := by
    -- The chosen tail stays entirely inside the local source ball.
    intro k
    simpa [xTail] using hTailBall k
  have hxTail : Tendsto xTail atTop (nhds h.xStar) := by
    -- Removing a finite prefix preserves the convergence of the iterates.
    simpa [xTail, Nat.add_comm] using (Filter.tendsto_add_atTop_iff_nat N).2 hx
  have hTailRatioEq :
      quasiNewtonSecantErrorRatio (gradient f) h.xStar BTail xTail =
        fun k ↦ quasiNewtonHessianSecantErrorRatio f h.xStar B x (N + k) := by
    -- The shifted operator-side ratio is exactly the original Hessian-side ratio on the tail.
    funext k
    simp [quasiNewtonHessianSecantErrorRatio, xTail, BTail, quasiNewtonSecantErrorRatio_apply,
      Nat.add_assoc]
  constructor
  · intro hQSuper
    have hTailQSuper : HasQSuperlinearConvergenceTo xTail h.xStar :=
      hasQSuperlinearConvergenceTo_natShift N hQSuper
    have hTailSecant :
        Tendsto (quasiNewtonSecantErrorRatio (gradient f) h.xStar BTail xTail) atTop (nhds 0) :=
      (quasiNewton_superlinear_iff_secantErrorRatio_tendsto_zero
        (gradient f) hLocal BTail xTail hBTailInvertible hTailUpdate hTailMem hxTail).1
        hTailQSuper
    have hShiftedSecant :
        Tendsto (fun k ↦ quasiNewtonHessianSecantErrorRatio f h.xStar B x (N + k))
          atTop
          (nhds 0) := by
      simpa [hTailRatioEq] using hTailSecant
    exact (Filter.tendsto_add_atTop_iff_nat N).1 <| by
      simpa [Nat.add_comm] using hShiftedSecant
  · intro hSecant
    have hShiftedSecant :
        Tendsto (fun k ↦ quasiNewtonHessianSecantErrorRatio f h.xStar B x (N + k))
          atTop
          (nhds 0) := by
      simpa [Nat.add_comm] using (Filter.tendsto_add_atTop_iff_nat N).2 hSecant
    have hTailSecant :
        Tendsto (quasiNewtonSecantErrorRatio (gradient f) h.xStar BTail xTail) atTop (nhds 0) := by
      simpa [hTailRatioEq] using hShiftedSecant
    have hTailQSuper : HasQSuperlinearConvergenceTo xTail h.xStar :=
      (quasiNewton_superlinear_iff_secantErrorRatio_tendsto_zero
        (gradient f) hLocal BTail xTail hBTailInvertible hTailUpdate hTailMem hxTail).2
        hTailSecant
    exact hasQSuperlinearConvergenceTo_of_natShift N hTailQSuper

end Chapter05Theorem546
