/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter05.Assumption_5_3_1
import SunYuanOptimizationTheoryMethods.Chapter02.Definition_2_2_extra_1
import SunYuanOptimizationTheoryMethods.Chapter02.Definition_2_5_extra_3
import SunYuanOptimizationTheoryMethods.Chapter02.Theorem_2_5_4
import SunYuanOptimizationTheoryMethods.Chapter02.Theorem_2_5_5
import SunYuanOptimizationTheoryMethods.Chapter05.Algorithm_5_1_1
import SunYuanOptimizationTheoryMethods.Chapter05.Definition_5_1_extra_4
import SunYuanOptimizationTheoryMethods.Chapter05.Lemma_5_3_2
import SunYuanOptimizationTheoryMethods.Chapter05.Lemma_5_3_3
import SunYuanOptimizationTheoryMethods.Chapter01.Theorem_1_3_13
import SunYuanOptimizationTheoryMethods.Chapter01.Theorem_1_3_17
import SunYuanOptimizationTheoryMethods.Chapter01.Theorem_1_4_4
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Convex.Extrema
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.Order.MonotoneConvergence

noncomputable section

open Filter

section Chapter05Theorem536

variable {n : ℕ}

local notation "Point" => EuclideanSpace ℝ (Fin n)
local notation "MatrixN" => Matrix (Fin n) (Fin n) ℝ

-- Domain sampling for this refine pass:
-- * primary domain: Hessian-side BFGS runs with Wolfe-Powell line search on `ℝ^n`;
-- * sampled project declarations in the same owner family:
--   `GeneralQuasiNewtonMethod` and `GeneralQuasiNewtonMethod.stepSpec` from
--   `Algorithm_5_1_1`,
--   `WolfePowellCondition` and `WolfePowellParameters` from Chapter 2,
--   `GeneralQuasiNewtonMethod.IsFullStepBFGSOn`,
--   `bfgsHessianUpdate`,
--   `HasQuasiNewtonGlobalConvergenceAssumptions`;
-- * layer triage:
--   source-facing theorem: `bfgsWithWolfePowell_tendsto_to_minimizer`;
--   core/canonical owner: `GeneralQuasiNewtonMethod`;
--   bridge/view data here: `GeneralQuasiNewtonMethod.HessianBFGSOn`, adding the theorem-specific
--   Wolfe-Powell line-search data and the Hessian-side BFGS secant-curvature and update laws;
-- * primitive data owned upstream by `GeneralQuasiNewtonMethod`: the iterate / inverse-operator
--   / gradient / direction / step-size sequences and the quasi-Newton step data;
-- * primitive data added here: iterate membership in `D`, positive-definite Hessian-side
--   matrices, Wolfe-Powell parameters and accepted-step inequalities, and the Hessian-side BFGS
--   secant-curvature positivity and update `(5.1.45)`.

namespace GeneralQuasiNewtonMethod

/-- A Hessian-side BFGS/Wolfe-Powell quasi-Newton run on `D` records that every iterate stays in
`D`, every Hessian-side matrix `A.hessian k` is positive definite, each nonterminal accepted step
satisfies the Chapter 2 Wolfe-Powell inequalities on `LineSearch.profile f (A k) (A.d k)`, and
the Hessian approximations satisfy the BFGS update `(5.1.45)` together with positive secant
curvature. -/
structure HessianBFGSOn
    {f : Point → ℝ} (D : Set Point) (A : GeneralQuasiNewtonMethod f) where
  iterates_mem : ∀ k : ℕ, A k ∈ D
  hessian_posDef : ∀ k : ℕ, (A.hessian k).PosDef
  rho : ℝ
  sigma : ℝ
  wolfeParameters : WolfePowellParameters rho sigma
  wolfe (k : ℕ) (_ : A.ε < ‖A.g k‖) :
    WolfePowellCondition
      (LineSearch.profile f (A k) (A.d k))
      (deriv (LineSearch.profile f (A k) (A.d k)))
      rho sigma (A.α k)
  secant_curvature_pos :
    ∀ k : ℕ, 0 < dotProduct (A (k + 1) - A k) (A.g (k + 1) - A.g k)
  bfgs_update :
    ∀ k : ℕ,
      A.hessian (k + 1) =
        bfgsHessianUpdate
          (A.hessian k) (A (k + 1) - A k) (A.g (k + 1) - A.g k)

namespace HessianBFGSOn

/-- Every nonterminal Hessian-side BFGS/Wolfe-Powell stage carries the iterate-in-domain,
positive-definite Hessian matrix, positive step size, Wolfe-Powell line-search inequalities,
secant-curvature positivity, and BFGS Hessian-update data recorded by
`GeneralQuasiNewtonMethod.HessianBFGSOn`. -/
theorem stepSpec
    {f : Point → ℝ} {D : Set Point} {A : GeneralQuasiNewtonMethod f}
    (hA : A.HessianBFGSOn D) {k : ℕ} (hNotStopped : A.ε < ‖A.g k‖) :
    A k ∈ D ∧
      (A.hessian k).PosDef ∧
      0 < A.α k ∧
      A (k + 1) = A k - A.α k • (A.matrix k).toEuclideanLin (A.g k) ∧
      f (A (k + 1)) ≤
        f (A k) -
          hA.rho * A.α k * dotProduct (A.g k) ((A.matrix k).toEuclideanLin (A.g k)) ∧
      dotProduct (A.g (k + 1)) ((A.matrix k).toEuclideanLin (A.g k)) ≤
        hA.sigma * dotProduct (A.g k) ((A.matrix k).toEuclideanLin (A.g k)) ∧
      0 < dotProduct (A (k + 1) - A k) (A.g (k + 1) - A.g k) ∧
      A.hessian (k + 1) =
        bfgsHessianUpdate
          (A.hessian k) (A (k + 1) - A k) (A.g (k + 1) - A.g k) := by
  rcases A.stepSpec hNotStopped with ⟨_hd, _hα, hx, _hQN⟩
  have hWolfe := hA.wolfe k hNotStopped
  have hDerivZero :
      deriv (LineSearch.profile f (A.x k) (A.d k)) 0 =
        inner ℝ (A.g k) (A.d k) := by
    have hDiff : DifferentiableAt ℝ f (A.x k + (0 : ℝ) • A.d k) := by
      simpa using (A.hasGradientAt k).differentiableAt
    simpa [zero_smul, add_zero, (A.hasGradientAt k).gradient] using
      deriv_lineSearchObjective_apply f (A.x k) (A.d k) (0 : ℝ) hDiff
  have hDerivStep :
      deriv (LineSearch.profile f (A.x k) (A.d k)) (A.α k) =
        inner ℝ (A.g (k + 1)) (A.d k) := by
    have hGrad :
        HasGradientAt f (A.g (k + 1)) (A.x k + A.α k • A.d k) := by
      simpa [hx] using A.hasGradientAt (k + 1)
    simpa using hGrad.deriv_lineSearchObjective_apply
  have hStep :
      A (k + 1) = A k - A.α k • (A.matrix k).toEuclideanLin (A.g k) := by
    rw [hx, A.direction_eq_matrix hNotStopped]
    simp [sub_eq_add_neg, smul_neg]
  have hArmijo :
      f (A (k + 1)) ≤
        f (A k) - hA.rho * A.α k * dotProduct (A.g k) ((A.matrix k).toEuclideanLin (A.g k)) := by
    have hArmijo' :
        f (A (k + 1)) ≤ f (A k) + hA.rho * A.α k * inner ℝ (A.g k) (A.d k) := by
      simpa [LineSearch.profile_apply, LineSearch.profile_zero, hx, hDerivZero] using
        hWolfe.sufficientDecrease
    have hdir :
        A.d k = -(A.matrix k).toEuclideanLin (A.g k) :=
      A.direction_eq_matrix hNotStopped
    have hinnerk :
        inner ℝ (A.g k) (A.d k) =
          -dotProduct (A.g k) ((A.matrix k).toEuclideanLin (A.g k)) := by
      rw [hdir]
      simp [PiLp.inner_apply, dotProduct, mul_comm]
    calc
      f (A (k + 1)) ≤ f (A k) + hA.rho * A.α k * inner ℝ (A.g k) (A.d k) := hArmijo'
      _ =
          f (A k) +
            hA.rho * A.α k *
              (-dotProduct (A.g k) ((A.matrix k).toEuclideanLin (A.g k))) := by
        rw [hinnerk]
      _ = f (A k) - hA.rho * A.α k * dotProduct (A.g k) ((A.matrix k).toEuclideanLin (A.g k)) := by
        ring
  have hCurvature :
      dotProduct (A.g (k + 1)) ((A.matrix k).toEuclideanLin (A.g k)) ≤
        hA.sigma * dotProduct (A.g k) ((A.matrix k).toEuclideanLin (A.g k)) := by
    have hCurvature' :
        hA.sigma * inner ℝ (A.g k) (A.d k) ≤ inner ℝ (A.g (k + 1)) (A.d k) := by
      simpa [hDerivZero, hDerivStep] using hWolfe.curvature
    have hdir :
        A.d k = -(A.matrix k).toEuclideanLin (A.g k) :=
      A.direction_eq_matrix hNotStopped
    have hinnerk :
        inner ℝ (A.g k) (A.d k) =
          -dotProduct (A.g k) ((A.matrix k).toEuclideanLin (A.g k)) := by
      rw [hdir]
      simp [PiLp.inner_apply, dotProduct, mul_comm]
    have hinnerkp1 :
        inner ℝ (A.g (k + 1)) (A.d k) =
          -dotProduct (A.g (k + 1)) ((A.matrix k).toEuclideanLin (A.g k)) := by
      rw [hdir]
      simp [PiLp.inner_apply, dotProduct, mul_comm]
    rw [hinnerk, hinnerkp1] at hCurvature'
    linarith
  exact ⟨hA.iterates_mem k, hA.hessian_posDef k, hWolfe.step_pos, hStep, hArmijo, hCurvature,
    hA.secant_curvature_pos k,
    hA.bfgs_update k⟩

end HessianBFGSOn

end GeneralQuasiNewtonMethod

/-- Helper for Chapter05 Theorem 5.3.6: the positive secant-curvature hypothesis rules out the
frozen-tail termination branch at every stage of the Hessian-side BFGS/Wolfe run. -/
lemma notStopped_all
    (f : Point → ℝ) (D : Set Point)
    (A : GeneralQuasiNewtonMethod f)
    (hA : A.HessianBFGSOn D) :
    ∀ k : ℕ, A.ε < ‖A.g k‖ := by
  intro k
  by_contra hStopped
  have hTerm : A.terminatedAt k := by
    simpa [GeneralQuasiNewtonMethod.terminatedAt] using not_lt.mp hStopped
  have hx : A (k + 1) = A k := A.x_eq_succ_of_terminatedAt hTerm
  have hg : A.g (k + 1) = A.g k := A.g_eq_succ_of_terminatedAt hTerm
  -- The secant curvature becomes `0 < 0` on the frozen tail, contradiction.
  have hCurv : 0 < dotProduct (A (k + 1) - A k) (A.g (k + 1) - A.g k) :=
    hA.secant_curvature_pos k
  simpa [hx, hg] using hCurv

/-- Helper for Chapter05 Theorem 5.3.6: every Hessian-side BFGS search direction is a strict
descent direction because the inverse Hessian matrix stays positive definite. -/
lemma searchDirectionDotProduct_neg
    (f : Point → ℝ) (D : Set Point)
    (A : GeneralQuasiNewtonMethod f)
    (hA : A.HessianBFGSOn D) :
    ∀ k : ℕ, dotProduct (A.g k) (A.d k) < 0 := by
  intro k
  have hk : A.ε < ‖A.g k‖ := notStopped_all f D A hA k
  have hMatrixPosDef : (A.matrix k).PosDef := by
    -- Invert the stored positive-definite Hessian-side matrix back to the inverse-form matrix.
    simpa [GeneralQuasiNewtonMethod.hessian] using (hA.hessian_posDef k).inv
  have hg_norm : 0 < ‖A.g k‖ := lt_of_le_of_lt A.epsilon_nonneg hk
  have hg_ne : A.g k ≠ 0 := by
    exact norm_ne_zero_iff.mp (ne_of_gt hg_norm)
  have hQuad :
      0 < dotProduct (A.g k) (A.H k (A.g k)) := by
    have hg_ne' : (A.g k).1 ≠ 0 := by
      simpa using hg_ne
    have hQuadMul :
        0 < dotProduct (A.g k) ((A.matrix k).mulVec (A.g k)) := by
      simpa using hMatrixPosDef.dotProduct_mulVec_pos hg_ne'
    have hHv :
        (A.H k (A.g k)).ofLp = (A.matrix k).mulVec (A.g k).ofLp := by
      calc
        (A.H k (A.g k)).ofLp = (((A.matrix k).toEuclideanLin) (A.g k)).ofLp := by
          rw [A.matrix_toEuclideanLin k]
        _ = (A.matrix k).mulVec (A.g k).ofLp := by
          rw [Matrix.ofLp_toEuclideanLin_apply]
    simpa [dotProduct, hHv] using hQuadMul
  have hDir :
      A.d k = -(A.H k (A.g k)) :=
    A.direction_eq k hk
  -- Rewrite the direction through the inverse matrix and negate the positive quadratic form.
  have hNeg :
      -dotProduct (A.g k) (A.H k (A.g k)) < 0 := by
    linarith
  simpa [hDir, PiLp.inner_apply, dotProduct, mul_comm] using hNeg

/-- Helper for Chapter05 Theorem 5.3.6: the Wolfe-Powell sufficient-decrease inequality keeps
every iterate inside the Chapter 5 level set `quasiNewtonLevelSet f A.x0`. -/
lemma iterates_mem_quasiNewtonLevelSet
    (f : Point → ℝ) (D : Set Point)
    (A : GeneralQuasiNewtonMethod f)
    (hA : A.HessianBFGSOn D) :
    ∀ k : ℕ, A k ∈ quasiNewtonLevelSet f A.x0 := by
  intro k
  induction k with
  | zero =>
      -- The initial iterate belongs to its own lower level set by definition.
      simpa using mem_quasiNewtonLevelSet_self f A.x0
  | succ k ih =>
      have hk : A.ε < ‖A.g k‖ := notStopped_all f D A hA k
      rcases hA.stepSpec hk with
        ⟨_, _, hα, _, hArmijo, _, _, _⟩
      have hRho : 0 < hA.rho := hA.wolfeParameters.rho_pos
      have hDescent : dotProduct (A.g k) (A.d k) < 0 :=
        searchDirectionDotProduct_neg f D A hA k
      have hQuadPos :
          0 < dotProduct (A.g k) ((A.matrix k).toEuclideanLin (A.g k)) := by
        have hMatrixPosDef : (A.matrix k).PosDef := by
          simpa [GeneralQuasiNewtonMethod.hessian] using (hA.hessian_posDef k).inv
        have hg_norm : 0 < ‖A.g k‖ := lt_of_le_of_lt A.epsilon_nonneg hk
        have hg_ne : A.g k ≠ 0 := norm_ne_zero_iff.mp (ne_of_gt hg_norm)
        have hg_ne' : (A.g k).1 ≠ 0 := by
          simpa using hg_ne
        have hQuadMul :
            0 < dotProduct (A.g k) ((A.matrix k).mulVec (A.g k)) := by
          simpa using hMatrixPosDef.dotProduct_mulVec_pos hg_ne'
        have hQuadOwner :
            0 < dotProduct (A.g k) (A.H k (A.g k)) := by
          have hHv :
              (A.H k (A.g k)).ofLp = (A.matrix k).mulVec (A.g k).ofLp := by
            calc
              (A.H k (A.g k)).ofLp = (((A.matrix k).toEuclideanLin) (A.g k)).ofLp := by
                rw [A.matrix_toEuclideanLin k]
              _ = (A.matrix k).mulVec (A.g k).ofLp := by
                rw [Matrix.ofLp_toEuclideanLin_apply]
          simpa [dotProduct, hHv] using hQuadMul
        simpa [A.matrix_toEuclideanLin k] using hQuadOwner
      have hDecrease : f (A (k + 1)) ≤ f (A k) := by
        -- The Wolfe-Powell Armijo term is strictly negative, so the objective cannot increase.
        have hTermNonneg :
            0 ≤ hA.rho * A.α k *
              dotProduct (A.g k) ((A.matrix k).toEuclideanLin (A.g k)) := by
          positivity
        linarith
      rw [mem_quasiNewtonLevelSet] at ih ⊢
      exact le_trans hDecrease ih

/-- Helper for Chapter05 Theorem 5.3.6: a minimizer on the Chapter 5 level set is already a
minimizer on the ambient domain `D`, hence the gradient vanishes there. -/
private lemma gradient_eq_zero_of_isMinOn_quasiNewtonLevelSet
    (f : Point → ℝ) (D : Set Point)
    (A : GeneralQuasiNewtonMethod f)
    (h_assumption : HasQuasiNewtonGlobalConvergenceAssumptions D f A.x0)
    (xStar : Point)
    (hxStar : IsMinOn f (quasiNewtonLevelSet f A.x0) xStar) :
    gradient f xStar = 0 := by
  have hxStar_mem_level : xStar ∈ quasiNewtonLevelSet f A.x0 :=
    isMinOn_mem_quasiNewtonLevelSet hxStar
  have hxStar_mem_D : xStar ∈ D := h_assumption.levelSet_subset hxStar_mem_level
  have hC1xStar : ContDiffAt ℝ 1 f xStar := by
    -- Restrict the recorded `C²` regularity on `D` to the minimizing point.
    exact
      (h_assumption.contDiffOn.contDiffAt
        (h_assumption.open_domain.mem_nhds hxStar_mem_D)).of_le (by norm_num)
  have hMinOnD : IsMinOn f D xStar := by
    -- Split the ambient-domain comparison into the level-set and outside-level-set branches.
    rw [isMinOn_iff]
    intro y hyD
    by_cases hyLevel : y ∈ quasiNewtonLevelSet f A.x0
    · exact (isMinOn_iff.mp hxStar) y hyLevel
    · have hx0_lower : f xStar ≤ f A.x0 := by
        exact (isMinOn_iff.mp hxStar) A.x0 (mem_quasiNewtonLevelSet_self f A.x0)
      have hy_gt : f A.x0 < f y := by
        have hy_not_le : ¬ f y ≤ f A.x0 := by
          simpa [mem_quasiNewtonLevelSet] using hyLevel
        linarith
      linarith
  -- Route correction: prove stationarity on the open ambient domain `D`, not on the non-open
  -- level set itself.
  exact
    gradient_eq_zero_of_isLocalMinOn D f xStar
      h_assumption.open_domain
      hxStar_mem_D
      hC1xStar.differentiableAt_one
      hMinOnD.localize

/-- Helper for Chapter05 Theorem 5.3.6: strong convexity on the ambient domain `D` gives a
uniform quadratic lower bound on the objective gap above the minimizer `xStar`. -/
private lemma suboptimalityControlsDistanceSq
    (f : Point → ℝ) (D : Set Point)
    (A : GeneralQuasiNewtonMethod f)
    (h_assumption : HasQuasiNewtonGlobalConvergenceAssumptions D f A.x0)
    (xStar : Point)
    (hxStar : IsMinOn f (quasiNewtonLevelSet f A.x0) xStar) :
    ∃ c > 0, ∀ x ∈ quasiNewtonLevelSet f A.x0,
      c * ‖x - xStar‖ ^ (2 : ℕ) ≤ f x - f xStar := by
  have hxStar_mem_level : xStar ∈ quasiNewtonLevelSet f A.x0 :=
    isMinOn_mem_quasiNewtonLevelSet hxStar
  have hxStar_mem_D : xStar ∈ D := h_assumption.levelSet_subset hxStar_mem_level
  have hGradStarZero :
      gradient f xStar = 0 :=
    gradient_eq_zero_of_isMinOn_quasiNewtonLevelSet f D A h_assumption xStar hxStar
  rcases h_assumption.lower_hessian with ⟨m, hm, hLower⟩
  have hStrongD : StrongConvexOn D m f := by
    exact
      (strongConvexOn_iff_iteratedFDeriv_lower_bound
        h_assumption.open_domain h_assumption.convex_domain h_assumption.contDiffOn m).2 hLower
  have hDiff : DifferentiableOn ℝ f D :=
    h_assumption.contDiffOn.differentiableOn (by norm_num : (2 : WithTop ℕ∞) ≠ 0)
  obtain ⟨c, hc, hSupport⟩ :=
    (exists_strongConvexOn_iff_ge_gradient_inner_sub_add_sq
      (S := D) (f := f) h_assumption.open_domain h_assumption.convex_domain hDiff).1
      ⟨m, hm, hStrongD⟩
  refine ⟨c / 2, by positivity, ?_⟩
  intro x hx
  have hxD : x ∈ D := h_assumption.levelSet_subset hx
  have hSupportAt :
      f xStar + inner ℝ (gradient f xStar) (x - xStar) +
          (c / 2) * ‖x - xStar‖ ^ (2 : ℕ) ≤
        f x := by
    -- Specialize the strong-convexity support inequality at the minimizing point `xStar`.
    simpa [add_assoc, add_left_comm, add_comm] using hSupport xStar hxStar_mem_D x hxD
  rw [hGradStarZero] at hSupportAt
  simp at hSupportAt
  linarith

/-- Helper for Chapter05 Theorem 5.3.6: if a positive multiple of `u k ^ 2` is dominated by a
sequence tending to `0`, then `u k` also tends to `0`. -/
private lemma tendsto_zero_of_mul_sq_le_of_tendsto_zero
    {a : ℝ} (ha : 0 < a) {u v : ℕ → ℝ}
    (hbound : ∀ k, a * u k ^ (2 : ℕ) ≤ v k)
    (hv : Tendsto v atTop (nhds 0)) :
    Tendsto u atTop (nhds 0) := by
  have hauSq : Tendsto (fun k ↦ a * u k ^ (2 : ℕ)) atTop (nhds 0) := by
    -- First squeeze the scaled squared sequence between `0` and the given vanishing upper bound.
    refine squeeze_zero ?_ hbound hv
    intro k
    positivity
  have huSq : Tendsto (fun k ↦ u k ^ (2 : ℕ)) atTop (nhds 0) := by
    -- Cancel the positive scalar before taking square roots.
    simpa [one_div, ha.ne', mul_assoc] using
      ((tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ 1 / a) atTop (nhds (1 / a))).mul hauSq)
  have huAbs : Tendsto (fun k ↦ |u k|) atTop (nhds 0) := by
    -- Square-rooting the squared convergence gives absolute-value convergence.
    simpa [Real.sqrt_sq_eq_abs] using Filter.Tendsto.sqrt huSq
  exact (tendsto_zero_iff_abs_tendsto_zero _).2 huAbs

/-- Helper for Chapter05 Theorem 5.3.6: applying the inverse matrix to the forward
`Matrix.toEuclideanLin` action recovers the original Euclidean vector. -/
lemma nonsingInv_toEuclideanLin_apply
    (M : MatrixN) (hMdet : IsUnit M.det) (s : Point) :
    Matrix.toEuclideanLin (M⁻¹) (Matrix.toEuclideanLin M s) = s := by
  -- Apply `ofLp` once so the inverse relation becomes the matrix identity `M⁻¹ * M = 1`.
  apply WithLp.ofLp_injective
  have hmul :
      (M⁻¹ * M).mulVec s.ofLp = (1 : MatrixN).mulVec s.ofLp := by
    simpa using congrArg (fun A : MatrixN ↦ A.mulVec s.ofLp) (Matrix.nonsing_inv_mul M hMdet)
  simpa [Matrix.ofLp_toLpLin (p := (2 : ENNReal)) (q := (2 : ENNReal)), Matrix.mulVec_mulVec]
    using hmul

/-- Helper for Chapter05 Theorem 5.3.6: applying a nonsingular matrix after its inverse action
recovers the original Euclidean vector. -/
lemma toEuclideanLin_nonsingInv_apply
    (M : MatrixN) (hMdet : IsUnit M.det) (s : Point) :
    Matrix.toEuclideanLin M (Matrix.toEuclideanLin (M⁻¹) s) = s := by
  -- Apply `ofLp` once so the forward-after-inverse relation becomes `(M * M⁻¹) * s = s`.
  apply WithLp.ofLp_injective
  have hmul :
      (M * M⁻¹).mulVec s.ofLp = (1 : MatrixN).mulVec s.ofLp := by
    simpa using
      congrArg (fun A : MatrixN ↦ A.mulVec s.ofLp)
        (Matrix.mul_nonsing_inv_cancel_right (A := M) (B := (1 : MatrixN)) hMdet)
  simpa [Matrix.ofLp_toLpLin (p := (2 : ENNReal)) (q := (2 : ENNReal)), Matrix.mulVec_mulVec]
    using hmul

/-- Helper for Chapter05 Theorem 5.3.6: pairing the row vector `sᵀ B` with `z` matches the
Euclidean dot product `s ⋅ (B z)`. -/
lemma vecMul_dotProduct_toEuclideanLin
    (B : MatrixN) (s z : Point) :
    dotProduct (Matrix.vecMul s B) z = dotProduct s (Matrix.toEuclideanLin B z) := by
  -- Rewrite the row-by-column contraction through `Matrix.dotProduct_mulVec`.
  simpa [Matrix.vecMul, Matrix.toEuclideanLin, Matrix.toLpLin_apply, dotProduct] using
    (Matrix.dotProduct_mulVec s.ofLp B z.ofLp).symm

/-- Helper for Chapter05 Theorem 5.3.6: the Hessian-side BFGS update is a rank-two perturbation
`B + U * V`, where the two columns of `U` are the secant vector `y` and the realized Hessian
action `B s`. This is the determinant-friendly normal form needed for the source scalar
recurrence. -/
lemma bfgsHessianUpdate_eq_addMul_rankTwo
    (B : MatrixN) (s y : Point) :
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

/-- Helper for Chapter05 Theorem 5.3.6: under nonzero secant and curvature denominators, the
`2 × 2` correction determinant coming from the rank-two BFGS matrix determinant lemma collapses
to the secant-curvature ratio. -/
lemma bfgsRankTwoDetCorrection_eq_secantRatio
    (B : MatrixN) (hBdet : IsUnit B.det) (s y : Point)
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
    -- The second column of `B⁻¹ * U` is exactly the original step `s`.
    simpa [bs] using nonsingInv_toEuclideanLin_apply B hBdet s
  have hForwardInvY : Matrix.toEuclideanLin B (Matrix.toEuclideanLin (B⁻¹) y) = y := by
    -- The first column is controlled by the forward-after-inverse cancellation.
    simpa using toEuclideanLin_nonsingInv_apply B hBdet y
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
            have hcancelRight : dotProduct s bs * (dotProduct s bs)⁻¹ = (1 : ℝ) :=
              mul_inv_cancel₀ hsbs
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
        _ = dotProduct s y := by rw [hForwardInvY]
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

/-- Helper for Chapter05 Theorem 5.3.6: once the Hessian-side BFGS update is rewritten in the
search-direction normal form, taking the matrix trace gives the textbook scalar identity. -/
lemma bfgsHessianUpdate_trace_eq_searchDirectionForm
    {B : MatrixN} {s y g d : Point} {α : ℝ}
    (hB : B.IsSymm) (hsd : s = α • d) (hα : α ≠ 0)
    (hBd : Matrix.toEuclideanLin B d = -g) :
    Matrix.trace (bfgsHessianUpdate B s y) =
      Matrix.trace B + ‖g‖ ^ (2 : ℕ) / dotProduct g d +
        ‖y‖ ^ (2 : ℕ) / (α * dotProduct y d) := by
  -- Freeze the search-direction form first so the trace only sees rank-one terms.
  rw [bfgsHessianUpdate_eq_searchDirectionForm B s y g d α hB hsd hα hBd]
  -- The two rank-one traces collapse to the Euclidean norm squares of `g` and `y`.
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  simp [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_vecMulVec, dotProduct,
    mul_comm, mul_left_comm, div_eq_mul_inv]
  ring_nf

/-- Helper for Chapter05 Theorem 5.3.6: the source potential
`ψ(B) = Matrix.trace B - Real.log (Matrix.det B)` is nonnegative on positive-definite matrices. -/
lemma posDef_trace_sub_log_det_nonneg
    (B : MatrixN) (hB : B.PosDef) :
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

/-- Helper for Chapter05 Theorem 5.3.6: at every realized Hessian-side BFGS stage, the trace of
`A.hessian (k + 1)` satisfies the search-direction scalar identity behind `(5.3.34)`. -/
lemma bfgsTraceStep_eq
    (f : Point → ℝ) (D : Set Point)
    (A : GeneralQuasiNewtonMethod f)
    (hA : A.HessianBFGSOn D) (k : ℕ) :
    Matrix.trace (A.hessian (k + 1)) =
      Matrix.trace (A.hessian k) + ‖A.g k‖ ^ (2 : ℕ) / dotProduct (A.g k) (A.d k) +
        ‖A.g (k + 1) - A.g k‖ ^ (2 : ℕ) /
          (A.α k * dotProduct (A.g (k + 1) - A.g k) (A.d k)) := by
  have hk : A.ε < ‖A.g k‖ := notStopped_all f D A hA k
  rcases hA.stepSpec hk with ⟨_, hBpos, hαpos, hStep, _, _, _, hBfgs⟩
  have hBsymm : (A.hessian k).IsSymm := by
    simpa using hBpos.isHermitian
  have hαne : A.α k ≠ 0 := ne_of_gt hαpos
  have hMatrixPosDef : (A.matrix k).PosDef := by
    -- Inverting the positive-definite Hessian view recovers the inverse-form matrix.
    simpa [GeneralQuasiNewtonMethod.hessian] using hBpos.inv
  have hMatrixDet : IsUnit (A.matrix k).det := by
    exact isUnit_iff_ne_zero.mpr (ne_of_gt hMatrixPosDef.det_pos)
  have hsd : A (k + 1) - A k = A.α k • A.d k := by
    rcases A.stepSpec hk with ⟨_, _, hUpdate, _⟩
    -- Rewrite the realized step displacement through the owner-level quasi-Newton update.
    calc
      A (k + 1) - A k = (A k + A.α k • A.d k) - A k := by rw [hUpdate]
      _ = A.α k • A.d k := by abel
  have hBd :
      Matrix.toEuclideanLin (A.hessian k) (A.d k) = -A.g k := by
    have hDir :
        A.d k = -Matrix.toEuclideanLin (A.matrix k) (A.g k) :=
      A.direction_eq_matrix hk
    have hCancel :
        Matrix.toEuclideanLin (A.hessian k) (Matrix.toEuclideanLin (A.matrix k) (A.g k)) =
          A.g k := by
        -- The Hessian-side matrix is the inverse of the stored inverse-form matrix.
        simpa [GeneralQuasiNewtonMethod.hessian] using
          nonsingInv_toEuclideanLin_apply (A.matrix k) hMatrixDet (A.g k)
    have hCancel' :
        Matrix.toEuclideanLin (A.hessian k) (A.H k (A.g k)) = A.g k := by
      simpa [A.matrix_toEuclideanLin k] using hCancel
    -- Apply the inverse Hessian to the search direction and collapse the inverse pair.
    calc
      Matrix.toEuclideanLin (A.hessian k) (A.d k)
          = Matrix.toEuclideanLin (A.hessian k)
              (-Matrix.toEuclideanLin (A.matrix k) (A.g k)) := by rw [hDir]
      _ = -A.g k := by simpa [A.matrix_toEuclideanLin k, hCancel']
  -- Route correction: keep the full BFGS expansion behind the owner-level trace helper.
  rw [hBfgs]
  exact bfgsHessianUpdate_trace_eq_searchDirectionForm hBsymm hsd hαne hBd

/-- Helper for Chapter05 Theorem 5.3.6: the one-step determinant recurrence for the
Hessian-side BFGS update is the source secant-curvature ratio `(5.3.35)`. -/
lemma bfgsDetStep_eq_secantCurvatureRatio
    (f : Point → ℝ) (D : Set Point)
    (A : GeneralQuasiNewtonMethod f)
    (hA : A.HessianBFGSOn D) (k : ℕ) :
    Matrix.det (A.hessian (k + 1)) =
      Matrix.det (A.hessian k) *
        (dotProduct (A (k + 1) - A k) (A.g (k + 1) - A.g k) /
          dotProduct (A (k + 1) - A k)
            (Matrix.toEuclideanLin (A.hessian k) (A (k + 1) - A k))) := by
  let s := A (k + 1) - A k
  let y := A.g (k + 1) - A.g k
  let U : Matrix (Fin n) (Fin 2) ℝ :=
    fun i j ↦
      Fin.cases
        (y i)
        (fun _ ↦ Matrix.toEuclideanLin (A.hessian k) s i)
        j
  let V : Matrix (Fin 2) (Fin n) ℝ :=
    fun i j ↦
      Fin.cases
        ((dotProduct y s)⁻¹ * y j)
        (fun _ ↦
          -((dotProduct s (Matrix.toEuclideanLin (A.hessian k) s))⁻¹ *
            Matrix.vecMul s (A.hessian k) j))
        i
  have hDetPos : 0 < Matrix.det (A.hessian k) := Matrix.PosDef.det_pos (hA.hessian_posDef k)
  have hDetUnit : IsUnit (A.hessian k).det := isUnit_iff_ne_zero.mpr (ne_of_gt hDetPos)
  have hs_ne : s ≠ 0 := by
    intro hs
    have hCurv : 0 < dotProduct s y := by
      simpa [s, y] using hA.secant_curvature_pos k
    simpa [hs] using hCurv
  have hys_ne : dotProduct y s ≠ 0 := by
    have hCurv : 0 < dotProduct s y := by
      simpa [s, y] using hA.secant_curvature_pos k
    rw [dotProduct_comm]
    exact ne_of_gt hCurv
  have hsbs_pos : 0 < dotProduct s (Matrix.toEuclideanLin (A.hessian k) s) := by
    have hs_ne' : s.1 ≠ 0 := by
      simpa using hs_ne
    simpa [dotProduct] using (hA.hessian_posDef k).dotProduct_mulVec_pos hs_ne'
  have hsbs_ne : dotProduct s (Matrix.toEuclideanLin (A.hessian k) s) ≠ 0 :=
    ne_of_gt hsbs_pos
  have hCorrection :
      Matrix.det (1 + V * (A.hessian k)⁻¹ * U) =
        dotProduct y s / dotProduct s (Matrix.toEuclideanLin (A.hessian k) s) := by
    simpa [s, y, U, V] using
      (bfgsRankTwoDetCorrection_eq_secantRatio (A.hessian k) hDetUnit s y hys_ne hsbs_ne)
  have hUpdate :
      A.hessian (k + 1) = A.hessian k + U * V := by
    -- Rewrite the BFGS update once into the determinant-friendly rank-two normal form.
    rw [hA.bfgs_update k]
    simpa [s, y, U, V] using bfgsHessianUpdate_eq_addMul_rankTwo (A.hessian k) s y
  -- Apply the matrix determinant lemma at the owner-normalized rank-two update.
  calc
    Matrix.det (A.hessian (k + 1))
        = Matrix.det (A.hessian k + U * V) := by rw [hUpdate]
    _ = Matrix.det (A.hessian k) * Matrix.det (1 + V * (A.hessian k)⁻¹ * U) := by
          rw [Matrix.det_add_mul U V hDetUnit]
    _ = Matrix.det (A.hessian k) *
          (dotProduct y s / dotProduct s (Matrix.toEuclideanLin (A.hessian k) s)) := by
          rw [hCorrection]
    _ = Matrix.det (A.hessian k) *
          (dotProduct (A (k + 1) - A k) (A.g (k + 1) - A.g k) /
            dotProduct (A (k + 1) - A k)
              (Matrix.toEuclideanLin (A.hessian k) (A (k + 1) - A k))) := by
          simp [s, y, dotProduct_comm]

/-- Helper for Chapter05 Theorem 5.3.6: positive secant curvature rules out a zero realized
step at every Hessian-side BFGS stage. -/
lemma bfgsStep_ne_zero
    (f : Point → ℝ) (D : Set Point)
    (A : GeneralQuasiNewtonMethod f)
    (hA : A.HessianBFGSOn D) :
    ∀ k : ℕ, A (k + 1) - A k ≠ 0 := by
  intro k hs
  have hCurv : 0 < dotProduct (A (k + 1) - A k) (A.g (k + 1) - A.g k) :=
    hA.secant_curvature_pos k
  simp [hs] at hCurv

/-- Helper for Chapter05 Theorem 5.3.6: the same positive secant curvature also forces the
gradient secant `A.g (k + 1) - A.g k` to be nonzero at every stage. -/
lemma bfgsGradientSecant_ne_zero
    (f : Point → ℝ) (D : Set Point)
    (A : GeneralQuasiNewtonMethod f)
    (hA : A.HessianBFGSOn D) :
    ∀ k : ℕ, A.g (k + 1) - A.g k ≠ 0 := by
  intro k hy
  have hg : A.g (k + 1) = A.g k := sub_eq_zero.mp hy
  have hCurv : 0 < dotProduct (A (k + 1) - A k) (A.g (k + 1) - A.g k) :=
    hA.secant_curvature_pos k
  simp [hg] at hCurv

/-- Helper for Chapter05 Theorem 5.3.6: every realized BFGS direction makes an acute angle with
the negative gradient, so the source cosine factor is strictly positive. -/
lemma directionCos_pos
    (f : Point → ℝ) (D : Set Point)
    (A : GeneralQuasiNewtonMethod f)
    (hA : A.HessianBFGSOn D) :
    ∀ k : ℕ, 0 < Real.cos (InnerProductGeometry.angle (A.d k) (-A.g k)) := by
  intro k
  have hk : A.ε < ‖A.g k‖ := notStopped_all f D A hA k
  have hg_norm : 0 < ‖A.g k‖ := lt_of_le_of_lt A.epsilon_nonneg hk
  have hdesc : dotProduct (A.g k) (A.d k) < 0 :=
    searchDirectionDotProduct_neg f D A hA k
  have hd_ne : A.d k ≠ 0 := by
    intro hd
    simpa [hd] using hdesc
  have hd_norm : 0 < ‖A.d k‖ := norm_pos_iff.mpr hd_ne
  have hinner_neg : inner ℝ (A.g k) (A.d k) < 0 := by
    simpa [PiLp.inner_apply, dotProduct, mul_comm] using hdesc
  have hcos_id :
      ‖A.g k‖ * Real.cos (InnerProductGeometry.angle (A.d k) (-A.g k)) =
        -(inner ℝ (A.g k) (A.d k) / ‖A.d k‖) := by
    -- Rewrite the source cosine factor through the normalized directional derivative.
    simpa [(A.hasGradientAt k).gradient] using
      gradientNorm_mul_cos_angle_searchDirection_negGradient_eq_neg_gradientInner_div_norm
        f (A k) (A.d k)
  have hrhs_pos : 0 < -(inner ℝ (A.g k) (A.d k) / ‖A.d k‖) := by
    have hdiv_neg : inner ℝ (A.g k) (A.d k) / ‖A.d k‖ < 0 :=
      div_neg_of_neg_of_pos hinner_neg hd_norm
    linarith
  have hprod_pos :
      0 < ‖A.g k‖ * Real.cos (InnerProductGeometry.angle (A.d k) (-A.g k)) := by
    simpa [hcos_id] using hrhs_pos
  nlinarith [hg_norm, hprod_pos]

/-- Helper for Chapter05 Theorem 5.3.6: the realized BFGS potential is the source quantity
`ψ(Bₖ) = trace(Bₖ) - log(det(Bₖ))` evaluated on the stored Hessian-side matrices. -/
def bfgsPotential
    {f : Point → ℝ} (A : GeneralQuasiNewtonMethod f) (k : ℕ) : ℝ :=
  Matrix.trace (A.hessian k) - Real.log (Matrix.det (A.hessian k))

/-- Helper for Chapter05 Theorem 5.3.6: the Hessian quadratic ratio
`(sₖᵀ Bₖ sₖ) / ‖sₖ‖²` matches the source scalar `tₖ cos² θₖ`, where
`tₖ = ‖gₖ‖² / (-gₖᵀ dₖ)`. -/
lemma bfgsHessianStepRatio_eq_gradientRatio_mul_cosSq
    (f : Point → ℝ) (D : Set Point)
    (A : GeneralQuasiNewtonMethod f)
    (hA : A.HessianBFGSOn D) (k : ℕ) :
    dotProduct (A (k + 1) - A k)
        (Matrix.toEuclideanLin (A.hessian k) (A (k + 1) - A k)) /
        ‖A (k + 1) - A k‖ ^ (2 : ℕ) =
      (‖A.g k‖ ^ (2 : ℕ) / (-dotProduct (A.g k) (A.d k))) *
        (Real.cos (InnerProductGeometry.angle (A.d k) (-A.g k))) ^ (2 : ℕ) := by
  have hk : A.ε < ‖A.g k‖ := notStopped_all f D A hA k
  rcases hA.stepSpec hk with ⟨_, hBpos, hαpos, hStep, _, _, _, _⟩
  have hαne : A.α k ≠ 0 := ne_of_gt hαpos
  have hdesc : dotProduct (A.g k) (A.d k) < 0 :=
    searchDirectionDotProduct_neg f D A hA k
  have hdesc_pos : 0 < -dotProduct (A.g k) (A.d k) := by
    linarith
  have hd_ne : A.d k ≠ 0 := by
    intro hd
    simpa [hd] using hdesc
  have hd_norm_pos : 0 < ‖A.d k‖ := norm_pos_iff.mpr hd_ne
  have hsd : A (k + 1) - A k = A.α k • A.d k := by
    -- Rewrite the realized step through the accepted quasi-Newton update.
    calc
      A (k + 1) - A k
          = (A k - A.α k • Matrix.toEuclideanLin (A.matrix k) (A.g k)) - A k := by
              rw [hStep]
      _ = A.α k • A.d k := by
            rw [A.direction_eq_matrix hk]
            simpa [smul_smul] using
              (show
                -A.α k • Matrix.toEuclideanLin (A.matrix k) (A.g k) =
                  A.α k • (-Matrix.toEuclideanLin (A.matrix k) (A.g k)) by
                    simp [smul_smul])
  have hMatrixPosDef : (A.matrix k).PosDef := by
    -- Inverting the positive-definite Hessian view recovers the stored inverse-form matrix.
    simpa [GeneralQuasiNewtonMethod.hessian] using hBpos.inv
  have hMatrixDet : IsUnit (A.matrix k).det := by
    exact isUnit_iff_ne_zero.mpr (ne_of_gt hMatrixPosDef.det_pos)
  have hBd :
      Matrix.toEuclideanLin (A.hessian k) (A.d k) = -A.g k := by
    have hDir :
        A.d k = -Matrix.toEuclideanLin (A.matrix k) (A.g k) :=
      A.direction_eq_matrix hk
    have hCancel :
        Matrix.toEuclideanLin (A.hessian k) (Matrix.toEuclideanLin (A.matrix k) (A.g k)) =
          A.g k := by
      simpa [GeneralQuasiNewtonMethod.hessian] using
        nonsingInv_toEuclideanLin_apply (A.matrix k) hMatrixDet (A.g k)
    have hCancel' :
        Matrix.toEuclideanLin (A.hessian k) (A.H k (A.g k)) = A.g k := by
      simpa [A.matrix_toEuclideanLin k] using hCancel
    -- Collapse the Hessian/inverse-Hessian pair on the realized search direction.
    calc
      Matrix.toEuclideanLin (A.hessian k) (A.d k)
          = Matrix.toEuclideanLin (A.hessian k)
              (-Matrix.toEuclideanLin (A.matrix k) (A.g k)) := by rw [hDir]
      _ = -A.g k := by simpa [A.matrix_toEuclideanLin k, hCancel']
  have hratio_step :
      dotProduct (A (k + 1) - A k)
          (Matrix.toEuclideanLin (A.hessian k) (A (k + 1) - A k)) /
          ‖A (k + 1) - A k‖ ^ (2 : ℕ) =
        (-dotProduct (A.g k) (A.d k)) / ‖A.d k‖ ^ (2 : ℕ) := by
    -- The realized step ratio is invariant under the positive scalar `αₖ`.
    rw [hsd]
    have hnum :
        dotProduct (A.α k • A.d k)
            (Matrix.toEuclideanLin (A.hessian k) (A.α k • A.d k)) =
          (A.α k) ^ (2 : ℕ) * (-(dotProduct (A.g k) (A.d k))) := by
      rw [map_smul, hBd]
      simp [dotProduct, smul_eq_mul, pow_two, mul_comm, mul_left_comm, mul_assoc,
        Finset.mul_sum]
    have hden :
        ‖A.α k • A.d k‖ ^ (2 : ℕ) = (A.α k) ^ (2 : ℕ) * ‖A.d k‖ ^ (2 : ℕ) := by
      simp [norm_smul, Real.norm_of_nonneg hαpos.le, pow_two, mul_comm, mul_left_comm,
        mul_assoc]
    calc
      dotProduct (A.α k • A.d k)
          (Matrix.toEuclideanLin (A.hessian k) (A.α k • A.d k)) /
          ‖A.α k • A.d k‖ ^ (2 : ℕ)
          = ((A.α k) ^ (2 : ℕ) * (-(dotProduct (A.g k) (A.d k)))) /
              ((A.α k) ^ (2 : ℕ) * ‖A.d k‖ ^ (2 : ℕ)) := by
              rw [hnum, hden]
      _ = (-dotProduct (A.g k) (A.d k)) / ‖A.d k‖ ^ (2 : ℕ) := by
            field_simp [hαne]
  have hCosSq :
      (-(dotProduct (A.g k) (A.d k)) / ‖A.d k‖) ^ (2 : ℕ) =
        ‖A.g k‖ ^ (2 : ℕ) *
          (Real.cos (InnerProductGeometry.angle (A.d k) (-A.g k))) ^ (2 : ℕ) := by
    -- Square the Chapter 2 cosine identity once on the realized gradient/direction pair.
    have hcos :=
      gradientNorm_mul_cos_angle_searchDirection_negGradient_eq_neg_gradientInner_div_norm
        f (A k) (A.d k)
    have hsq := congrArg (fun t : ℝ ↦ t ^ (2 : ℕ)) hcos
    calc
      (-(dotProduct (A.g k) (A.d k)) / ‖A.d k‖) ^ (2 : ℕ)
          = (-(dotProduct (A.g k) (A.d k) / ‖A.d k‖)) ^ (2 : ℕ) := by
              ring_nf
      _ = (‖A.g k‖ *
            Real.cos (InnerProductGeometry.angle (A.d k) (-A.g k))) ^ (2 : ℕ) := by
            simpa [(A.hasGradientAt k).gradient, PiLp.inner_apply, dotProduct, mul_comm] using
              hsq.symm
      _ = ‖A.g k‖ ^ (2 : ℕ) *
            (Real.cos (InnerProductGeometry.angle (A.d k) (-A.g k))) ^ (2 : ℕ) := by
            ring
  have hratio_dir :
      (-(dotProduct (A.g k) (A.d k))) / ‖A.d k‖ ^ (2 : ℕ) =
        (‖A.g k‖ ^ (2 : ℕ) / (-dotProduct (A.g k) (A.d k))) *
          (Real.cos (InnerProductGeometry.angle (A.d k) (-A.g k))) ^ (2 : ℕ) := by
    -- Divide the squared cosine identity by the positive descent denominator.
    have hgoal :
        (-(dotProduct (A.g k) (A.d k))) / ‖A.d k‖ ^ (2 : ℕ) =
          (‖A.g k‖ ^ (2 : ℕ) *
              (Real.cos (InnerProductGeometry.angle (A.d k) (-A.g k))) ^ (2 : ℕ)) /
            (-(dotProduct (A.g k) (A.d k))) := by
      apply (eq_div_iff hdesc_pos.ne').2
      calc
        ((-(dotProduct (A.g k) (A.d k))) / ‖A.d k‖ ^ (2 : ℕ)) * (-(dotProduct (A.g k) (A.d k)))
            = (-(dotProduct (A.g k) (A.d k)) / ‖A.d k‖) ^ (2 : ℕ) := by
                  field_simp [pow_two, hd_norm_pos.ne', hdesc_pos.ne']
        _ = ‖A.g k‖ ^ (2 : ℕ) *
              (Real.cos (InnerProductGeometry.angle (A.d k) (-A.g k))) ^ (2 : ℕ) := by
              exact hCosSq
    simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hgoal
  -- Assemble the step-normalized identity with the Chapter 2 cosine-square bridge.
  exact hratio_step.trans hratio_dir

/-- Helper for Chapter05 Theorem 5.3.6: the trace and determinant recurrences combine with the
Chapter 5 secant-ratio bounds into the one-step source `ψ` inequality. -/
lemma bfgsPsiStep_le_sourceConstant
    (f : Point → ℝ) (D : Set Point)
    (A : GeneralQuasiNewtonMethod f)
    (hA : A.HessianBFGSOn D)
    (h_assumption : HasQuasiNewtonGlobalConvergenceAssumptions D f A.x0) :
    ∃ m > 0, ∃ M > 0,
      ∀ k : ℕ,
        bfgsPotential A (k + 1) ≤
          bfgsPotential A k + (M - Real.log m - 1) +
            Real.log ((Real.cos (InnerProductGeometry.angle (A.d k) (-A.g k))) ^ (2 : ℕ)) := by
  rcases h_assumption.lower_hessianOn_levelSet with ⟨m, hm, hLower⟩
  rcases h_assumption.upper_hessianOn_levelSet with ⟨M, hM, hUpper⟩
  refine ⟨m, hm, M, hM, ?_⟩
  intro k
  let s : Point := A (k + 1) - A k
  let y : Point := A.g (k + 1) - A.g k
  let mk : ℝ := dotProduct s y / ‖s‖ ^ (2 : ℕ)
  let Mk : ℝ := ‖y‖ ^ (2 : ℕ) / dotProduct s y
  let tk : ℝ := ‖A.g k‖ ^ (2 : ℕ) / (-dotProduct (A.g k) (A.d k))
  let qk : ℝ := dotProduct s (Matrix.toEuclideanLin (A.hessian k) s) / ‖s‖ ^ (2 : ℕ)
  have hLevelk : A k ∈ quasiNewtonLevelSet f A.x0 :=
    iterates_mem_quasiNewtonLevelSet f D A hA k
  have hLevelk1 : A (k + 1) ∈ quasiNewtonLevelSet f A.x0 :=
    iterates_mem_quasiNewtonLevelSet f D A hA (k + 1)
  have hLevelk_add : A k + s ∈ quasiNewtonLevelSet f A.x0 := by
    -- The realized step endpoint is exactly the next iterate.
    dsimp [s]
    simpa using hLevelk1
  have hs_ne : s ≠ 0 := by
    simpa [s] using bfgsStep_ne_zero f D A hA k
  have hs_norm_sq_pos : 0 < ‖s‖ ^ (2 : ℕ) := by
    have hs_norm_pos : 0 < ‖s‖ := norm_pos_iff.mpr hs_ne
    positivity
  have hy_def : y = gradient f (A k + s) - gradient f (A k) := by
    -- Rewrite the realized secant in the form expected by the Chapter 5 ratio bounds.
    calc
      y = A.g (k + 1) - A.g k := by rfl
      _ = gradient f (A (k + 1)) - gradient f (A k) := by
            simp [(A.hasGradientAt (k + 1)).gradient, (A.hasGradientAt k).gradient]
      _ = gradient f (A k + s) - gradient f (A k) := by
            dsimp [s]
            congr 1
            abel
  have hm_le_mk : m ≤ mk := by
    -- The lower Hessian bound gives the source lower bound `m ≤ mₖ`.
    dsimp [mk]
    exact
      (le_div_iff₀ hs_norm_sq_pos).2 <|
        secantCurvature_lowerBound_of_lowerLevelHessianLowerBound
          f A.x0 (A k) s y h_assumption hLower hLevelk hLevelk_add hy_def
  have hmk_pos : 0 < mk := lt_of_lt_of_le hm hm_le_mk
  have hMk_le_M : Mk ≤ M := by
    -- The upper secant-ratio estimate yields the source bound `Mₖ ≤ M`.
    dsimp [Mk]
    exact
      secantNormSq_div_secantCurvature_le_M_of_lowerLevelHessianBounds
        f A.x0 (A k) s y hm h_assumption hLower hUpper hLevelk hLevelk_add hy_def hs_ne
  have hdesc : dotProduct (A.g k) (A.d k) < 0 :=
    searchDirectionDotProduct_neg f D A hA k
  have hdesc_pos : 0 < -dotProduct (A.g k) (A.d k) := by
    linarith
  have hk : A.ε < ‖A.g k‖ := notStopped_all f D A hA k
  have hgrad_norm_pos : 0 < ‖A.g k‖ := lt_of_le_of_lt A.epsilon_nonneg hk
  have htk_pos : 0 < tk := by
    dsimp [tk]
    positivity
  have hcos_pos :
      0 < Real.cos (InnerProductGeometry.angle (A.d k) (-A.g k)) :=
    directionCos_pos f D A hA k
  have hcos_sq_pos :
      0 <
        (Real.cos (InnerProductGeometry.angle (A.d k) (-A.g k))) ^ (2 : ℕ) := by
    positivity
  have hqk_eq :
      qk =
        tk *
          (Real.cos (InnerProductGeometry.angle (A.d k) (-A.g k))) ^ (2 : ℕ) := by
    -- Route correction: rewrite the Hessian quotient through the Chapter 2 cosine-square bridge.
    simpa [qk, tk, s] using
      bfgsHessianStepRatio_eq_gradientRatio_mul_cosSq f D A hA k
  have hqk_pos : 0 < qk := by
    rw [hqk_eq]
    positivity
  have hsecant_den :
      A.α k * dotProduct (A.g (k + 1) - A.g k) (A.d k) = dotProduct s y := by
    have hsd : s = A.α k • A.d k := by
      dsimp [s]
      calc
        A (k + 1) - A k
            = (A k - A.α k • Matrix.toEuclideanLin (A.matrix k) (A.g k)) - A k := by
                rw [(hA.stepSpec hk).2.2.2.1]
        _ = A.α k • A.d k := by
              rw [A.direction_eq_matrix hk]
              simpa [smul_smul] using
                (show
                  -A.α k • Matrix.toEuclideanLin (A.matrix k) (A.g k) =
                    A.α k • (-Matrix.toEuclideanLin (A.matrix k) (A.g k)) by
                      simp [smul_smul])
    rw [hsd]
    dsimp [y]
    rw [dotProduct, Finset.mul_sum]
    simp [dotProduct, smul_eq_mul, mul_comm]
    ring_nf
  have htrace_step :
      Matrix.trace (A.hessian (k + 1)) =
        Matrix.trace (A.hessian k) - tk + Mk := by
    have hfirst :
        ‖A.g k‖ ^ (2 : ℕ) / dotProduct (A.g k) (A.d k) = -tk := by
      dsimp [tk]
      field_simp [hdesc.ne']
    have hsecond :
        ‖A.g (k + 1) - A.g k‖ ^ (2 : ℕ) /
            (A.α k * dotProduct (A.g (k + 1) - A.g k) (A.d k)) = Mk := by
      dsimp [Mk]
      change ‖y‖ ^ (2 : ℕ) / (A.α k * dotProduct y (A.d k)) = ‖y‖ ^ (2 : ℕ) / dotProduct s y
      rw [hsecant_den]
    -- Replace the trace recurrence denominators by the source scalars `tₖ` and `Mₖ`.
    rw [bfgsTraceStep_eq f D A hA k, hfirst, hsecond]
    ring
  have hdet_step :
      Matrix.det (A.hessian (k + 1)) =
        Matrix.det (A.hessian k) * (mk / qk) := by
    -- Normalize the determinant recurrence by dividing numerator and denominator by `‖sₖ‖²`.
    calc
      Matrix.det (A.hessian (k + 1))
          = Matrix.det (A.hessian k) *
              (dotProduct s y / dotProduct s (Matrix.toEuclideanLin (A.hessian k) s)) := by
                simpa [s, y] using bfgsDetStep_eq_secantCurvatureRatio f D A hA k
      _ = Matrix.det (A.hessian k) * (mk / qk) := by
            dsimp [mk, qk]
            field_simp [hs_norm_sq_pos.ne']
  have hdet_pos : 0 < Matrix.det (A.hessian k) := (hA.hessian_posDef k).det_pos
  have hlog_qk :
      Real.log qk =
        Real.log tk +
          Real.log ((Real.cos (InnerProductGeometry.angle (A.d k) (-A.g k))) ^ (2 : ℕ)) := by
    rw [hqk_eq, Real.log_mul htk_pos.ne' hcos_sq_pos.ne']
  have hlog_m_le_mk : Real.log m ≤ Real.log mk := Real.log_le_log hm hm_le_mk
  have hmk_term :
      Mk - Real.log mk ≤ M - Real.log m := by
    linarith
  have htk_term : -tk + Real.log tk ≤ -1 := by
    linarith [Real.log_le_sub_one_of_pos htk_pos]
  have hpsi_eq :
      bfgsPotential A (k + 1) =
        bfgsPotential A k +
          (Mk - Real.log mk) +
            (-tk + Real.log tk) +
              Real.log ((Real.cos (InnerProductGeometry.angle (A.d k) (-A.g k))) ^ (2 : ℕ)) := by
    -- Combine the trace and determinant recurrences into the source `ψ` decomposition.
    unfold bfgsPotential
    rw [htrace_step, hdet_step,
      Real.log_mul hdet_pos.ne' (div_ne_zero hmk_pos.ne' hqk_pos.ne'),
      Real.log_div hmk_pos.ne' hqk_pos.ne', hlog_qk]
    ring
  -- Bound the normalized scalar part by the source constant `M - log m - 1`.
  linarith [hpsi_eq, hmk_term, htk_term]

/-- Helper for Chapter05 Theorem 5.3.6: iterating the one-step `ψ` inequality gives the
finite-sum upper bound needed for the source contradiction argument. -/
lemma bfgsPsiPartialSum_upper
    (f : Point → ℝ) (D : Set Point)
    (A : GeneralQuasiNewtonMethod f)
    {m M : ℝ}
    (hStep :
      ∀ k : ℕ,
        bfgsPotential A (k + 1) ≤
          bfgsPotential A k + (M - Real.log m - 1) +
            Real.log ((Real.cos (InnerProductGeometry.angle (A.d k) (-A.g k))) ^ (2 : ℕ))) :
    ∀ N : ℕ,
      bfgsPotential A N ≤
        bfgsPotential A 0 + (N : ℝ) * (M - Real.log m - 1) +
          Finset.sum (Finset.range N) fun j ↦
            Real.log ((Real.cos (InnerProductGeometry.angle (A.d j) (-A.g j))) ^ (2 : ℕ)) := by
  intro N
  induction N with
  | zero =>
      -- The empty sum and zero scalar term recover the initial potential exactly.
      simp [bfgsPotential]
  | succ N ih =>
      have hStepN := hStep N
      have hPrev :
          bfgsPotential A N + (M - Real.log m - 1) +
              Real.log ((Real.cos (InnerProductGeometry.angle (A.d N) (-A.g N))) ^ (2 : ℕ)) ≤
            bfgsPotential A 0 + ((N + 1 : ℕ) : ℝ) * (M - Real.log m - 1) +
              Finset.sum (Finset.range (N + 1)) fun j ↦
                Real.log ((Real.cos (InnerProductGeometry.angle (A.d j) (-A.g j))) ^ (2 : ℕ)) := by
        -- Add the new step contribution to the induction hypothesis and normalize the range sum.
        have := add_le_add_right ih
          ((M - Real.log m - 1) +
            Real.log ((Real.cos (InnerProductGeometry.angle (A.d N) (-A.g N))) ^ (2 : ℕ)))
        simpa [Finset.sum_range_succ, add_assoc, add_left_comm, add_comm, Nat.cast_add,
          Nat.cast_one, left_distrib, right_distrib, mul_add, add_mul] using this
      exact le_trans hStepN hPrev

/-- Helper for Chapter05 Theorem 5.3.6: a positive scalar sequence that does not tend to `0`
admits a strictly increasing subsequence bounded uniformly away from `0`. -/
lemma positiveSubsequence_lowerBound_of_not_tendsto_zero
    (u : ℕ → ℝ)
    (hu_pos : ∀ k : ℕ, 0 < u k)
    (hNot : ¬ Tendsto u atTop (nhds 0)) :
    ∃ δ > 0, ∃ t : ℕ → ℕ, StrictMono t ∧ ∀ i : ℕ, δ ≤ u (t i) := by
  obtain ⟨δ, hδ, hFreq⟩ :=
    frequently_norm_ge_of_not_tendsto_zero u hNot
  obtain ⟨t, htMono, htLarge⟩ := Filter.extraction_of_frequently_atTop hFreq
  refine ⟨δ, hδ, t, htMono, ?_⟩
  intro i
  have hAbs : δ ≤ |u (t i)| := by
    simpa using htLarge i
  -- Positivity removes the absolute value on the extracted subsequence.
  simpa [abs_of_pos (hu_pos (t i))] using hAbs

/-- Helper for Chapter05 Theorem 5.3.6: once the BFGS `ψ`-potential contradiction is established,
the positive cosine factors yield a subsequence bounded away from `0`. -/
lemma directionCosLowerBoundSubsequence
    (f : Point → ℝ) (D : Set Point)
    (A : GeneralQuasiNewtonMethod f)
    (hA : A.HessianBFGSOn D)
    (hNot :
      ¬ Tendsto
        (fun k ↦ Real.cos (InnerProductGeometry.angle (A.d k) (-A.g k)))
        atTop
        (nhds 0)) :
    ∃ δ > 0, ∃ t : ℕ → ℕ, StrictMono t ∧
      ∀ i : ℕ, δ ≤ Real.cos (InnerProductGeometry.angle (A.d (t i)) (-A.g (t i))) := by
  -- Package the Chapter 2 `frequently` extraction once so the main theorem stays short.
  exact
    positiveSubsequence_lowerBound_of_not_tendsto_zero
      (fun k ↦ Real.cos (InnerProductGeometry.angle (A.d k) (-A.g k)))
      (directionCos_pos f D A hA)
      hNot

/-- Helper for Chapter05 Theorem 5.3.6: the only remaining source-specific gap is to rule out
`cos θₖ → 0` using the BFGS determinant and `ψ` recurrences. -/
lemma directionCos_not_tendsto_zero
    (f : Point → ℝ) (D : Set Point)
    (A : GeneralQuasiNewtonMethod f)
    (hA : A.HessianBFGSOn D)
    (h_assumption : HasQuasiNewtonGlobalConvergenceAssumptions D f A.x0) :
    ¬ Tendsto
      (fun k ↦ Real.cos (InnerProductGeometry.angle (A.d k) (-A.g k)))
      atTop
      (nhds 0) := by
  -- Route correction: the trace and determinant one-step identities are now isolated above, so
  -- the remaining work is the scalar `ψ`-potential contradiction that combines them with the
  -- Chapter 5 secant-ratio bounds.
  by_contra hCos
  obtain ⟨m, hm, M, hM, hStep⟩ :=
    bfgsPsiStep_le_sourceConstant f D A hA h_assumption
  let C : ℝ := M - Real.log m - 1
  let logCos : ℕ → ℝ := fun j ↦
    Real.log ((Real.cos (InnerProductGeometry.angle (A.d j) (-A.g j))) ^ (2 : ℕ))
  let B : ℝ := 2 * |C| + 1
  have hCosSqZero :
      Tendsto
        (fun k ↦ (Real.cos (InnerProductGeometry.angle (A.d k) (-A.g k))) ^ (2 : ℕ))
        atTop
        (nhds 0) := by
    simpa [pow_two] using hCos.pow 2
  have hTailSmall :
      ∀ᶠ k in atTop,
        (Real.cos (InnerProductGeometry.angle (A.d k) (-A.g k))) ^ (2 : ℕ) < Real.exp (-B) := by
    exact hCosSqZero.eventually (Iio_mem_nhds (Real.exp_pos (-B)))
  have hTailLog : ∀ᶠ k in atTop, logCos k ≤ -B := by
    filter_upwards [hTailSmall] with k hk
    have hcos_pos :
        0 < Real.cos (InnerProductGeometry.angle (A.d k) (-A.g k)) :=
      directionCos_pos f D A hA k
    have hsq_pos :
        0 < (Real.cos (InnerProductGeometry.angle (A.d k) (-A.g k))) ^ (2 : ℕ) := by
      positivity
    have hlog_lt :
        Real.log ((Real.cos (InnerProductGeometry.angle (A.d k) (-A.g k))) ^ (2 : ℕ)) <
          Real.log (Real.exp (-B)) := by
      exact Real.log_lt_log hsq_pos hk
    simpa [logCos] using hlog_lt.le
  rcases (eventually_atTop.mp hTailLog) with ⟨K, hK⟩
  let R : ℝ := bfgsPotential A 0 + Finset.sum (Finset.range K) logCos + (K : ℝ) * B
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt R
  let N : ℕ := max K N₁
  have hKN : K ≤ N := by
    dsimp [N]
    exact le_max_left _ _
  have hRltN : R < (N : ℝ) := by
    have hN₁le : N₁ ≤ N := by
      dsimp [N]
      exact le_max_right _ _
    exact lt_of_lt_of_le hN₁ (Nat.cast_le.mpr hN₁le)
  have hTailSum_le :
      Finset.sum (Finset.Ico K N) logCos ≤ Finset.sum (Finset.Ico K N) (fun _ ↦ -B) := by
    refine Finset.sum_le_sum ?_
    intro j hj
    exact hK j (Finset.mem_Ico.mp hj).1
  have hPartial := bfgsPsiPartialSum_upper f D A (m := m) (M := M) hStep N
  have hUpper :
      bfgsPotential A N ≤
        bfgsPotential A 0 + (N : ℝ) * C + Finset.sum (Finset.range K) logCos +
          ((N - K : ℕ) : ℝ) * (-B) := by
    calc
      bfgsPotential A N ≤ bfgsPotential A 0 + (N : ℝ) * C + Finset.sum (Finset.range N) logCos := by
        simpa [C, logCos] using hPartial
      _ =
          bfgsPotential A 0 + (N : ℝ) * C +
            (Finset.sum (Finset.range K) logCos + Finset.sum (Finset.Ico K N) logCos) := by
              rw [← Finset.sum_range_add_sum_Ico logCos hKN]
      _ ≤
          bfgsPotential A 0 + (N : ℝ) * C +
            (Finset.sum (Finset.range K) logCos + Finset.sum (Finset.Ico K N) (fun _ ↦ -B)) := by
              have htail_add :
                  Finset.sum (Finset.range K) logCos + Finset.sum (Finset.Ico K N) logCos ≤
                    Finset.sum (Finset.range K) logCos +
                      Finset.sum (Finset.Ico K N) (fun _ ↦ -B) :=
                by
                  simpa [add_comm, add_left_comm, add_assoc] using
                    add_le_add_right hTailSum_le (Finset.sum (Finset.range K) logCos)
              simpa [add_assoc, add_left_comm, add_comm] using
                add_le_add_left htail_add (bfgsPotential A 0 + (N : ℝ) * C)
      _ =
          bfgsPotential A 0 + (N : ℝ) * C + Finset.sum (Finset.range K) logCos +
            ((N - K : ℕ) : ℝ) * (-B) := by
              simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm, mul_comm, mul_left_comm,
                mul_assoc]
  have hCoeff : C - B ≤ -1 := by
    dsimp [B]
    have hCabs : C ≤ |C| := le_abs_self C
    have hAbsNonneg : 0 ≤ |C| := abs_nonneg C
    linarith
  have hUpper' :
      bfgsPotential A N ≤ R + (N : ℝ) * (C - B) := by
    have hrewrite :
        bfgsPotential A 0 + (N : ℝ) * C + Finset.sum (Finset.range K) logCos +
            ((N - K : ℕ) : ℝ) * (-B) =
          R + (N : ℝ) * (C - B) := by
      dsimp [R]
      rw [Nat.cast_sub hKN]
      ring
    exact hUpper.trans_eq hrewrite
  have hUpper'' : bfgsPotential A N ≤ R + (N : ℝ) * (-1) := by
    have hN_nonneg : 0 ≤ (N : ℝ) := by positivity
    have hmul : (N : ℝ) * (C - B) ≤ (N : ℝ) * (-1) :=
      mul_le_mul_of_nonneg_left hCoeff hN_nonneg
    linarith
  have hNeg : R + (N : ℝ) * (-1) < 0 := by
    linarith
  have hPsiNonneg : 0 ≤ bfgsPotential A N := by
    exact posDef_trace_sub_log_det_nonneg (A.hessian N) (hA.hessian_posDef N)
  exact not_lt_of_ge hPsiNonneg (lt_of_le_of_lt hUpper'' hNeg)

/-- Helper for Chapter05 Theorem 5.3.6: strong monotonicity of `gradient f` on the Chapter 5
level set bounds the distance to the minimizer by the gradient norm. This is the exact
subsequence-closing estimate needed after the BFGS `ψ` contradiction produces
`‖A.g (t i)‖ → 0`. -/
lemma norm_sub_minimizer_le_invMul_gradientNorm_onLevelSet
    (f : Point → ℝ) (D : Set Point)
    (A : GeneralQuasiNewtonMethod f)
    (h_assumption : HasQuasiNewtonGlobalConvergenceAssumptions D f A.x0)
    (xStar : Point)
    (hxStar : IsMinOn f (quasiNewtonLevelSet f A.x0) xStar) :
    ∃ c > 0, ∀ x ∈ quasiNewtonLevelSet f A.x0,
      ‖x - xStar‖ ≤ (1 / c) * ‖gradient f x‖ := by
  rcases h_assumption.lower_hessian with ⟨m, hm, hLower⟩
  have hGradStarZero :
      gradient f xStar = 0 :=
    gradient_eq_zero_of_isMinOn_quasiNewtonLevelSet f D A h_assumption xStar hxStar
  have hxStarD : xStar ∈ D := by
    exact h_assumption.levelSet_subset (isMinOn_mem_quasiNewtonLevelSet hxStar)
  have hStrongMono :
      stronglyMonotoneOperatorOn (fun x : D ↦ gradient f x) Set.univ := by
    exact
      (gradientStrongMonotoneOn_iff_iteratedFDeriv_uniformly_pos
        (S := D) (f := f) h_assumption.open_domain h_assumption.convex_domain
        h_assumption.contDiffOn).2 ⟨m, hm, fun x hx u ↦ hLower x hx u⟩
  rcases hStrongMono with ⟨c, hc, hmono⟩
  refine ⟨c, hc, ?_⟩
  intro x hx
  have hxD : x ∈ D := h_assumption.levelSet_subset hx
  have hmono_x :
      c * ‖x - xStar‖ ^ (2 : ℕ) ≤
        inner ℝ (gradient f x - gradient f xStar) (x - xStar) := by
    -- Specialize strong monotonicity at the current level-set point and the minimizer.
    simpa [sub_eq_add_neg, mul_comm] using
      (hmono (x := (⟨x, hxD⟩ : D)) (y := (⟨xStar, hxStarD⟩ : D)) (by simp) (by simp))
  have hquad :
      c * ‖x - xStar‖ ^ (2 : ℕ) ≤ ‖gradient f x‖ * ‖x - xStar‖ := by
    -- Bound the monotonicity pairing by Cauchy-Schwarz before canceling one distance factor.
    have hinner_le :
        inner ℝ (gradient f x - gradient f xStar) (x - xStar) ≤
          ‖gradient f x - gradient f xStar‖ * ‖x - xStar‖ := by
      exact le_trans (le_abs_self _) (abs_real_inner_le_norm _ _)
    exact le_trans hmono_x <| by
      simpa [hGradStarZero, sub_eq_add_neg, mul_comm, mul_left_comm, mul_assoc] using hinner_le
  by_cases hdist_zero : ‖x - xStar‖ = 0
  · -- If the point already equals `xStar`, the estimate is immediate.
    simpa [hdist_zero] using (show 0 ≤ (1 / c) * ‖gradient f x‖ from by positivity)
  · have hdist_pos : 0 < ‖x - xStar‖ :=
      lt_of_le_of_ne (norm_nonneg _) (by simpa [eq_comm] using hdist_zero)
    have hlinear : c * ‖x - xStar‖ ≤ ‖gradient f x‖ := by
      nlinarith [hquad, hc, norm_nonneg (gradient f x), norm_nonneg (x - xStar)]
    have hdiv : ‖x - xStar‖ ≤ ‖gradient f x‖ / c := by
      exact (le_div_iff₀ hc).2 (by simpa [mul_comm] using hlinear)
    simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hdiv

/-- Helper for Chapter05 Theorem 5.3.6: once a subsequence keeps the source cosine factor
uniformly away from `0`, the Chapter 2 Wolfe product limit forces the corresponding BFGS
subsequence to converge to the minimizer `xStar`. -/
lemma tendsto_minimizer_along_subsequence_of_directionCosLowerBound
    (f : Point → ℝ) (D : Set Point)
    (A : GeneralQuasiNewtonMethod f)
    (hA : A.HessianBFGSOn D)
    (h_assumption : HasQuasiNewtonGlobalConvergenceAssumptions D f A.x0)
    (xStar : Point)
    (hxStar : IsMinOn f (quasiNewtonLevelSet f A.x0) xStar)
    (t : ℕ → ℕ) (htMono : StrictMono t)
    (δ : ℝ) (hδ : 0 < δ)
    (hCosLower :
      ∀ i : ℕ, δ ≤ Real.cos (InnerProductGeometry.angle (A.d (t i)) (-A.g (t i)))) :
    Tendsto (fun i ↦ A (t i)) atTop (nhds xStar) := by
  have hNotStopped : ∀ k : ℕ, A.ε < ‖A.g k‖ :=
    notStopped_all f D A hA
  have hLevel : ∀ k : ℕ, A k ∈ quasiNewtonLevelSet f A.x0 :=
    iterates_mem_quasiNewtonLevelSet f D A hA
  have hInitialEq :
      initialSublevelSet f A.x0 = quasiNewtonLevelSet f A.x0 := by
    ext x
    simp [initialSublevelSet, quasiNewtonLevelSet, lowerLevelSetOn]
  have hGlobalLower :
      BddBelow (Set.range f) := by
    refine ⟨f xStar, ?_⟩
    rintro z ⟨x, rfl⟩
    by_cases hxLevel : x ∈ quasiNewtonLevelSet f A.x0
    · exact (isMinOn_iff.mp hxStar) x hxLevel
    · have hx0Lower : f xStar ≤ f A.x0 := by
        exact (isMinOn_iff.mp hxStar) A.x0 (mem_quasiNewtonLevelSet_self f A.x0)
      have hx0Lt : f A.x0 < f x := by
        have hnot : ¬ f x ≤ f A.x0 := by
          simpa [mem_quasiNewtonLevelSet] using hxLevel
        linarith
      linarith
  have hHasGradient :
      ∀ y ∈ initialSublevelSet f A.x0, HasGradientAt f (gradient f y) y := by
    intro y hy
    have hyLevel : y ∈ quasiNewtonLevelSet f A.x0 := by
      simpa [hInitialEq] using hy
    have hyD : y ∈ D := h_assumption.levelSet_subset hyLevel
    -- Restrict the recorded `C²` regularity on `D` to the current level-set point.
    exact (((h_assumption.contDiffOn.contDiffAt
      (h_assumption.open_domain.mem_nhds hyD)).of_le (by norm_num)).differentiableAt_one.hasGradientAt)
  have hGradUniform :
      UniformContinuousOn (gradient f) (initialSublevelSet f A.x0) := by
    rcases h_assumption.lower_hessianOn_levelSet with ⟨m, hm, hLower⟩
    rcases h_assumption.upper_hessianOn_levelSet with ⟨M, hM, hUpper⟩
    have hDiff : ∀ z ∈ quasiNewtonLevelSet f A.x0, DifferentiableAt ℝ (gradient f) z := by
      intro z hz
      exact
        gradientDifferentiableAtOnDomain
          (A := A) (hA := h_assumption) (f := f) (z := z) (h_assumption.levelSet_subset hz)
    have hBound : ∀ z ∈ quasiNewtonLevelSet f A.x0, ‖fderiv ℝ (gradient f) z‖ ≤ M := by
      intro z hz
      exact
        fderivGradient_norm_le_of_levelHessianBounds
          (A := A) (hA := h_assumption) (f := f) hm hM.le hLower hUpper hz
    let L : NNReal := ⟨M, hM.le⟩
    have hLipschitz :
        LipschitzOnWith L (gradient f) (quasiNewtonLevelSet f A.x0) := by
      rw [lipschitzOnWith_iff_norm_sub_le]
      intro x hx y hy
      -- The level-set Hessian upper bound makes `gradient f` Lipschitz on the convex level set.
      have hxyReal :
          ‖gradient f x - gradient f y‖ ≤ M * ‖x - y‖ := by
        simpa [norm_sub_rev] using
          h_assumption.levelSet_convex.norm_image_sub_le_of_norm_fderiv_le
            (f := gradient f) hDiff hBound hy hx
      change ‖gradient f x - gradient f y‖ ≤ M * ‖x - y‖
      exact hxyReal
    simpa [hInitialEq] using hLipschitz.uniformContinuousOn
  have hUpdate :
      ∀ k : ℕ, A (k + 1) = A k + A.α k • A.d k := by
    intro k
    exact (A.stepSpec (hNotStopped k)).2.2.1
  have hDescent :
      ∀ k : ℕ, inner ℝ (gradient f (A k)) (A.d k) < 0 := by
    intro k
    simpa [(A.hasGradientAt k).gradient, dotProduct, PiLp.inner_apply, mul_comm] using
      searchDirectionDotProduct_neg f D A hA k
  have hWolfeStep :
      ∀ k,
        WolfePowellCondition
          (LineSearch.profile f (A k) (A.d k))
          (deriv (LineSearch.profile f (A k) (A.d k)))
          hA.rho hA.sigma (A.α k) := by
    intro k
    have hDerivZero :
        deriv (LineSearch.profile f (A k) (A.d k)) 0 =
          inner ℝ (gradient f (A k)) (A.d k) := by
      -- Differentiate the line-search profile at the current iterate.
      have hDiff0 : DifferentiableAt ℝ f (A k + (0 : ℝ) • A.d k) := by
        simpa [zero_smul] using (A.hasGradientAt k).differentiableAt
      simpa [LineSearch.profile_zero, (A.hasGradientAt k).gradient] using
        deriv_lineSearchObjective_apply f (A k) (A.d k) 0 hDiff0
    have hDerivStep :
        deriv (LineSearch.profile f (A k) (A.d k)) (A.α k) =
          inner ℝ (gradient f (A (k + 1))) (A.d k) := by
      -- Differentiate the same profile at the accepted Wolfe-Powell step.
      have hDiffStep : DifferentiableAt ℝ f (A k + A.α k • A.d k) := by
        simpa [hUpdate k] using (A.hasGradientAt (k + 1)).differentiableAt
      simpa [hUpdate k] using
        deriv_lineSearchObjective_apply f (A k) (A.d k) (A.α k) hDiffStep
    have hWolfe := hA.wolfe k (hNotStopped k)
    refine (wolfePowellCondition_iff).2 ?_
    refine ⟨hA.wolfeParameters, hWolfe.step_pos, ?_, ?_⟩
    · -- Rewrite the sufficient-decrease clause on the Chapter 2 profile surface.
      simpa [LineSearch.profile_apply, LineSearch.profile_zero, hUpdate k, hDerivZero,
        (A.hasGradientAt k).gradient] using hWolfe.sufficientDecrease
    · -- Rewrite the curvature inequality on that same one-dimensional profile.
      simpa [hDerivZero, hDerivStep, hUpdate k, (A.hasGradientAt k).gradient,
        (A.hasGradientAt (k + 1)).gradient] using hWolfe.curvature
  have hProduct :
      Tendsto
        (fun k : ℕ ↦
          ‖gradient f (A k)‖ *
            Real.cos (InnerProductGeometry.angle (A.d k) (-gradient f (A k))))
        atTop
        (nhds 0) := by
    -- Apply the Chapter 2 Wolfe product-limit theorem on the realized BFGS iterate data.
    exact
      wolfePowellLineSearch_gradientNorm_mul_cos_angle_tendsto_zero
        f A A.d A.α hA.rho hA.sigma hGlobalLower hHasGradient hGradUniform
        hUpdate hDescent hWolfeStep
  have hProductSub :
      Tendsto
        (fun i : ℕ ↦
          ‖gradient f (A (t i))‖ *
            Real.cos (InnerProductGeometry.angle (A.d (t i)) (-gradient f (A (t i)))))
        atTop
        (nhds 0) := by
    exact hProduct.comp htMono.tendsto_atTop
  have hCosLowerGrad :
      ∀ i : ℕ,
        δ ≤ Real.cos (InnerProductGeometry.angle (A.d (t i)) (-gradient f (A (t i)))) := by
    intro i
    simpa [(A.hasGradientAt (t i)).gradient] using hCosLower i
  have hGradNormSub :
      Tendsto (fun i : ℕ ↦ ‖A.g (t i)‖) atTop (nhds 0) := by
    have hBound :
        ∀ i : ℕ,
          ‖A.g (t i)‖ ≤
            (1 / δ) *
              (‖gradient f (A (t i))‖ *
                Real.cos (InnerProductGeometry.angle (A.d (t i)) (-gradient f (A (t i))))) := by
      intro i
      have hscale :
          ‖gradient f (A (t i))‖ * δ ≤
            ‖gradient f (A (t i))‖ *
              Real.cos (InnerProductGeometry.angle (A.d (t i)) (-gradient f (A (t i)))) := by
        exact mul_le_mul_of_nonneg_left (hCosLowerGrad i) (norm_nonneg _)
      have hdiv :
          ‖gradient f (A (t i))‖ ≤
            (‖gradient f (A (t i))‖ *
              Real.cos (InnerProductGeometry.angle (A.d (t i)) (-gradient f (A (t i))))) / δ := by
        exact (le_div_iff₀ hδ).2 (by simpa [mul_comm] using hscale)
      simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm,
        (A.hasGradientAt (t i)).gradient] using hdiv
    -- Squeeze the gradient norm between `0` and a constant multiple of the Wolfe product term.
    refine squeeze_zero (fun i ↦ norm_nonneg _) hBound ?_
    simpa [mul_assoc, mul_left_comm, mul_comm] using
      ((tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ 1 / δ) atTop (nhds (1 / δ))).mul hProductSub)
  obtain ⟨c, hc, hDistControl⟩ :=
    norm_sub_minimizer_le_invMul_gradientNorm_onLevelSet f D A h_assumption xStar hxStar
  have hDistSub :
      Tendsto (fun i : ℕ ↦ ‖A (t i) - xStar‖) atTop (nhds 0) := by
    refine
      squeeze_zero
        (f := fun i : ℕ ↦ ‖A (t i) - xStar‖)
        (g := fun i : ℕ ↦ (1 / c) * ‖A.g (t i)‖)
        (fun i ↦ norm_nonneg _) ?_ ?_
    · intro i
      have hLevelTi : A (t i) ∈ quasiNewtonLevelSet f A.x0 := hLevel (t i)
      simpa [(A.hasGradientAt (t i)).gradient] using hDistControl (A (t i)) hLevelTi
    · simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using
        ((tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ 1 / c) atTop (nhds (1 / c))).mul hGradNormSub)
  -- Vanishing distances to the minimizer are exactly subsequence convergence in the Euclidean
  -- ambient space.
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa using hDistSub

/-- Helper for Chapter05 Theorem 5.3.6: the remaining source-specific BFGS step is to extract a
strictly increasing subsequence of iterates converging to the minimizer `xStar`. -/
lemma bfgsSubsequence_tendsto_minimizer
    (f : Point → ℝ) (D : Set Point)
    (A : GeneralQuasiNewtonMethod f)
    (hA : A.HessianBFGSOn D)
    (h_assumption : HasQuasiNewtonGlobalConvergenceAssumptions D f A.x0)
    (xStar : Point)
    (hxStar : IsMinOn f (quasiNewtonLevelSet f A.x0) xStar) :
    ∃ t : ℕ → ℕ, StrictMono t ∧ Tendsto (fun i ↦ A (t i)) atTop (nhds xStar) := by
  have hNotStopped : ∀ k : ℕ, A.ε < ‖A.g k‖ :=
    notStopped_all f D A hA
  have hDescent : ∀ k : ℕ, dotProduct (A.g k) (A.d k) < 0 :=
    searchDirectionDotProduct_neg f D A hA
  have hLevel : ∀ k : ℕ, A k ∈ quasiNewtonLevelSet f A.x0 :=
    iterates_mem_quasiNewtonLevelSet f D A hA
  have hTraceStep : ∀ k : ℕ,
      Matrix.trace (A.hessian (k + 1)) =
        Matrix.trace (A.hessian k) + ‖A.g k‖ ^ (2 : ℕ) / dotProduct (A.g k) (A.d k) +
          ‖A.g (k + 1) - A.g k‖ ^ (2 : ℕ) /
            (A.α k * dotProduct (A.g (k + 1) - A.g k) (A.d k)) :=
    bfgsTraceStep_eq f D A hA
  have hPsiNonneg : ∀ k : ℕ,
      0 ≤ Matrix.trace (A.hessian k) - Real.log (Matrix.det (A.hessian k)) := by
    intro k
    -- Every stored Hessian matrix is positive definite, so the source potential is nonnegative.
    exact posDef_trace_sub_log_det_nonneg (A.hessian k) (hA.hessian_posDef k)
  have hCosNot :
      ¬ Tendsto
        (fun k ↦ Real.cos (InnerProductGeometry.angle (A.d k) (-A.g k)))
        atTop
        (nhds 0) :=
    directionCos_not_tendsto_zero f D A hA h_assumption
  obtain ⟨δ, hδ, t, htMono, hCosLower⟩ :=
    directionCosLowerBoundSubsequence f D A hA hCosNot
  -- Once the source cosine factor stays uniformly positive on a subsequence, the already-proved
  -- Chapter 2 Wolfe product limit closes convergence to the minimizer.
  exact
    ⟨t, htMono,
      tendsto_minimizer_along_subsequence_of_directionCosLowerBound
        f D A hA h_assumption xStar hxStar t htMono δ hδ hCosLower⟩

/-- Chapter05 Theorem 5.3.6: let `x₀` and `B₀` be a starting point and a symmetric positive
definite initial matrix, respectively. Suppose `f` satisfies Chapter05 Assumption 5.3.1. Then,
under the Wolfe-Powell inexact line-search inequalities `(2.5.3)` and `(2.5.7)`, the sequence
generated by the Hessian-side BFGS/Wolfe run `A` converges to the given minimizer `xStar` of
`f` on the level set `quasiNewtonLevelSet f A.x0`. The canonical run owner is
`GeneralQuasiNewtonMethod`; the additional Hessian-side BFGS/Wolfe content is the bridge
hypothesis `A.HessianBFGSOn D`. -/
theorem bfgsWithWolfePowell_tendsto_to_minimizer
    (f : Point → ℝ) (D : Set Point)
    (A : GeneralQuasiNewtonMethod f)
    (hA : A.HessianBFGSOn D)
    (h_assumption : HasQuasiNewtonGlobalConvergenceAssumptions D f A.x0)
    (xStar : Point) (hxStar : IsMinOn f (quasiNewtonLevelSet f A.x0) xStar) :
    Tendsto A atTop (nhds xStar) := by
  have hLevel : ∀ k : ℕ, A k ∈ quasiNewtonLevelSet f A.x0 :=
    iterates_mem_quasiNewtonLevelSet f D A hA
  obtain ⟨t, htMono, htTendsto⟩ :=
    bfgsSubsequence_tendsto_minimizer f D A hA h_assumption xStar hxStar
  have hxStar_mem_level : xStar ∈ quasiNewtonLevelSet f A.x0 :=
    isMinOn_mem_quasiNewtonLevelSet hxStar
  have hxStar_mem_D : xStar ∈ D := h_assumption.levelSet_subset hxStar_mem_level
  have hC1xStar : ContDiffAt ℝ 1 f xStar := by
    -- Restrict the recorded `C²` regularity on `D` to the minimizing point.
    exact
      (h_assumption.contDiffOn.contDiffAt
        (h_assumption.open_domain.mem_nhds hxStar_mem_D)).of_le (by norm_num)
  have hObjSubseq :
      Tendsto (fun i ↦ f (A (t i))) atTop (nhds (f xStar)) := by
    -- Continuity of `f` transports the subsequence convergence from `A (t i)` to objective
    -- values.
    exact hC1xStar.continuousAt.tendsto.comp htTendsto
  have hObjStep :
      ∀ k : ℕ, f (A (k + 1)) ≤ f (A k) := by
    intro k
    have hk : A.ε < ‖A.g k‖ := notStopped_all f D A hA k
    rcases hA.stepSpec hk with
      ⟨_, _, hα, _, hArmijo, _, _, _⟩
    have hRho : 0 < hA.rho := hA.wolfeParameters.rho_pos
    have hQuadPos :
        0 < dotProduct (A.g k) ((A.matrix k).toEuclideanLin (A.g k)) := by
      have hMatrixPosDef : (A.matrix k).PosDef := by
        simpa [GeneralQuasiNewtonMethod.hessian] using (hA.hessian_posDef k).inv
      have hg_norm : 0 < ‖A.g k‖ := lt_of_le_of_lt A.epsilon_nonneg hk
      have hg_ne : A.g k ≠ 0 := norm_ne_zero_iff.mp (ne_of_gt hg_norm)
      have hg_ne' : (A.g k).1 ≠ 0 := by
        simpa using hg_ne
      have hQuadMul :
          0 < dotProduct (A.g k) ((A.matrix k).mulVec (A.g k)) := by
        simpa using hMatrixPosDef.dotProduct_mulVec_pos hg_ne'
      have hQuadOwner :
          0 < dotProduct (A.g k) (A.H k (A.g k)) := by
        have hHv :
            (A.H k (A.g k)).ofLp = (A.matrix k).mulVec (A.g k).ofLp := by
          calc
            (A.H k (A.g k)).ofLp = (((A.matrix k).toEuclideanLin) (A.g k)).ofLp := by
              rw [A.matrix_toEuclideanLin k]
            _ = (A.matrix k).mulVec (A.g k).ofLp := by
              rw [Matrix.ofLp_toEuclideanLin_apply]
        simpa [dotProduct, hHv] using hQuadMul
      simpa [A.matrix_toEuclideanLin k] using hQuadOwner
    -- The Armijo decrease term is nonpositive because all scalar factors are positive.
    have hTermNonneg :
        0 ≤ hA.rho * A.α k *
          dotProduct (A.g k) ((A.matrix k).toEuclideanLin (A.g k)) := by
      positivity
    linarith
  have hObjAntitone : Antitone (fun k : ℕ ↦ f (A k)) :=
    antitone_nat_of_succ_le hObjStep
  have hObjBddBelow : BddBelow (Set.range fun k : ℕ ↦ f (A k)) := by
    refine ⟨f xStar, ?_⟩
    rintro z ⟨k, rfl⟩
    exact (isMinOn_iff.mp hxStar) (A k) (hLevel k)
  have hObjTendsto :
      Tendsto (fun k : ℕ ↦ f (A k)) atTop (nhds (⨅ k, f (A k))) :=
    tendsto_atTop_ciInf hObjAntitone hObjBddBelow
  have hObjSubseqInf :
      Tendsto (fun i ↦ f (A (t i))) atTop (nhds (⨅ k, f (A k))) :=
    hObjTendsto.comp htMono.tendsto_atTop
  have hInfEq : (⨅ k, f (A k)) = f xStar :=
    tendsto_nhds_unique hObjSubseqInf hObjSubseq
  obtain ⟨c, hc, hGap⟩ :=
    suboptimalityControlsDistanceSq f D A h_assumption xStar hxStar
  have hObjectiveGapTendsto :
      Tendsto (fun k : ℕ ↦ f (A k) - f xStar) atTop (nhds 0) := by
    -- Replace the monotone limit `⨅ k, f (A k)` by the minimizer value seen along the
    -- convergent subsequence.
    have hObjToMin :
        Tendsto (fun k : ℕ ↦ f (A k)) atTop (nhds (f xStar)) := by
      simpa [hInfEq] using hObjTendsto
    have hSub :
        Tendsto (fun k : ℕ ↦ f (A k) - (fun _ : ℕ ↦ f xStar) k) atTop
          (nhds (f xStar - f xStar)) :=
      hObjToMin.sub tendsto_const_nhds
    simpa using hSub
  have hDistTendsto :
      Tendsto (fun k : ℕ ↦ ‖A k - xStar‖) atTop (nhds 0) := by
    -- The strong-convexity gap estimate converts objective convergence into distance
    -- convergence.
    refine
      tendsto_zero_of_mul_sq_le_of_tendsto_zero
        (a := c) hc
        (u := fun k ↦ ‖A k - xStar‖)
        (v := fun k ↦ f (A k) - f xStar)
        (fun k ↦ hGap (A k) (hLevel k))
        hObjectiveGapTendsto
  -- Vanishing distances to `xStar` are exactly convergence in the ambient Euclidean space.
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa using hDistTendsto

end Chapter05Theorem536
