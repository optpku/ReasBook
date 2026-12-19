/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter05.Assumption_5_4_1
import SunYuanOptimizationTheoryMethods.Chapter05.Theorem_5_4_10.Update
import SunYuanOptimizationTheoryMethods.Chapter05.Theorem_5_4_10.Iteration
import SunYuanOptimizationTheoryMethods.Chapter05.Theorem_5_4_13.Transport
import SunYuanOptimizationTheoryMethods.Chapter05.Theorem_5_4_13.Iteration
import SunYuanOptimizationTheoryMethods.Chapter05.Theorem_5_4_13
import SunYuanOptimizationTheoryMethods.Chapter05.Theorem_5_4_3
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Topology.Algebra.Module.Equiv

noncomputable section

open Filter
open scoped Matrix.Norms.L2Operator

section Chapter05Theorem5414

variable {n : ℕ}

local notation "Point" => EuclideanSpace ℝ (Fin n)
local notation "Operator" => Point →L[ℝ] Point
local notation "MatrixN" => Matrix (Fin n) (Fin n) ℝ

-- Semantic recall: the canonical `Q`-superlinear convergence owner already lives upstream in
-- Chapter 1, but the inverse-Broyden rank-one update `(5.4.78)` itself is still source-facing
-- local API here. This file therefore reuses `HasQSuperlinearConvergenceTo` and keeps only the
-- theorem-specific inverse-update and recursion surface on matrices.

/-- Applying `operatorToMatrix` and then `Matrix.toEuclideanLin` recovers the original operator.
-/
@[simp] private theorem operatorToMatrix_toEuclideanLin (H : Operator) :
    (operatorToMatrix H).toEuclideanLin = H := by
  rw [← Matrix.coe_toEuclideanCLM_eq_toEuclideanLin]
  exact congrArg (fun T : Operator ↦ (T : Point →ₗ[ℝ] Point))
    (matrixToOperator_operatorToMatrix H)

/-- The matrix corresponding to the inverse Fréchet derivative of `F` at `x`, transported
through the Euclidean-space/matrix equivalence. -/
abbrev fderivInverseMatrix (F : Point → Point) (x : Point) : MatrixN :=
  (Matrix.toEuclideanCLM : MatrixN ≃⋆ₐ[ℝ] Point →L[ℝ] Point).symm
    (fderiv ℝ F x).inverse

/-- Converting `fderivInverseMatrix F x` back to operators recovers `F'(x)⁻¹`. -/
@[simp] theorem matrixToOperator_fderivInverseMatrix (F : Point → Point) (x : Point) :
    matrixToOperator (fderivInverseMatrix F x) = (fderiv ℝ F x).inverse := by
  simp [matrixToOperator, fderivInverseMatrix]

/-- The denominator `⟪s, H y⟫` in the inverse Broyden rank-one correction. -/
def broydenRankOneInverseDenominator (H : MatrixN) (s y : Point) : ℝ :=
  dotProduct s (H.toEuclideanLin y)

/-- Unfolding formula for `broydenRankOneInverseDenominator`. -/
@[simp] theorem broydenRankOneInverseDenominator_eq (H : MatrixN) (s y : Point) :
    broydenRankOneInverseDenominator H s y = dotProduct s (H.toEuclideanLin y) :=
  rfl

/-- The inverse-Broyden rank-one update written directly in matrix form. This is the source
formula `(5.4.78)` with total scalar inversion; the accompanying well-definedness predicate
asserts that the denominator is nonzero on each active nonstationary stage. -/
def broydenRankOneInverseUpdate (H : MatrixN) (s y : Point) : MatrixN :=
  H + (broydenRankOneInverseDenominator H s y)⁻¹ •
    Matrix.vecMulVec (s - H.toEuclideanLin y) ((H.transpose).toEuclideanLin s)

/-- Unfolding formula for `broydenRankOneInverseUpdate`. -/
@[simp] theorem broydenRankOneInverseUpdate_eq (H : MatrixN) (s y : Point) :
    broydenRankOneInverseUpdate H s y =
      H + (broydenRankOneInverseDenominator H s y)⁻¹ •
        Matrix.vecMulVec (s - H.toEuclideanLin y) ((H.transpose).toEuclideanLin s) :=
  rfl

/-- Helper for Chapter05 Theorem 5.4.14: pairing a transpose action with a vector is the same as
pairing the original matrix action against the first vector. -/
theorem transposeAction_dotProduct (H : MatrixN) (s z : Point) :
    dotProduct ((H.transpose).toEuclideanLin s) z = dotProduct s (H.toEuclideanLin z) := by
  -- Rewrite the transpose action as a row action, then use the standard dot/matrix identity.
  simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_transpose] using
    (Matrix.dotProduct_mulVec s.ofLp H z.ofLp).symm

/-- Helper for Chapter05 Theorem 5.4.14: the standard Broyden rank-one update acts on an
arbitrary vector by a single scalar rank-one correction. -/
theorem broydenRankOneUpdate_apply
    (B : MatrixN) (s y z : Point) :
    Matrix.toEuclideanLin (broydenRankOneUpdate B s y) z =
      Matrix.toEuclideanLin B z +
        (((dotProduct s s)⁻¹ * dotProduct s z) • (y - Matrix.toEuclideanLin B s)) := by
  -- Expand the rank-one correction and collapse the outer product on the test vector `z`.
  ext i
  simp [broydenRankOneUpdate_eq, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
    Matrix.vecMulVec_mulVec, sub_eq_add_neg, mul_comm, mul_left_comm, mul_assoc]

/-- Helper for Chapter05 Theorem 5.4.14: the inverse-Broyden rank-one update acts on an
arbitrary vector by the source denominator correction. -/
theorem broydenRankOneInverseUpdate_apply
    (H : MatrixN) (s y z : Point) :
    Matrix.toEuclideanLin (broydenRankOneInverseUpdate H s y) z =
      H.toEuclideanLin z +
        (((broydenRankOneInverseDenominator H s y)⁻¹ *
            dotProduct s (H.toEuclideanLin z)) •
          (s - H.toEuclideanLin y)) := by
  -- Collapse the rank-one term with `vecMulVec_mulVec` and rewrite the scalar by transpose pairing.
  simp [broydenRankOneInverseUpdate, broydenRankOneInverseDenominator,
    Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.dotProduct_mulVec,
    Matrix.mulVec_transpose, Matrix.vecMulVec_mulVec, smul_smul, mul_comm]

/-- A sequence pair `x`, `H` is generated by the inverse-Broyden rank-one recursion from the
initial data `x0`, `H0` when it starts from `x0`, `H0` and satisfies `(5.4.77)`-`(5.4.78)`. -/
structure IsGeneratedBroydenRankOneInverseIteration
    (F : Point → Point) (x0 : Point) (H0 : MatrixN)
    (x : ℕ → Point) (H : ℕ → MatrixN) : Prop where
  x_zero : x 0 = x0
  H_zero : H 0 = H0
  step_eq : ∀ k : ℕ, x (k + 1) = x k - (H k).toEuclideanLin (F (x k))
  update_eq :
    ∀ k : ℕ,
      H (k + 1) =
        broydenRankOneInverseUpdate (H k) (x (k + 1) - x k) (F (x (k + 1)) - F (x k))

/-- An inverse-Broyden rank-one sequence pair is well-defined on `D` when it is generated by
`(5.4.77)`-`(5.4.78)`, every iterate stays in `D`, and every active stage before the iteration
has already reached an exact root has nonzero denominator in `(5.4.78)`. Exact-root stages are
allowed to continue stationarily. -/
structure IsWellDefinedBroydenRankOneInverseIteration
    (D : Set Point) (F : Point → Point) (x0 : Point) (H0 : MatrixN)
    (x : ℕ → Point) (H : ℕ → MatrixN) : Prop where
  generated : IsGeneratedBroydenRankOneInverseIteration F x0 H0 x H
  iterates_mem : ∀ k : ℕ, x k ∈ D
  denominator_ne :
    ∀ k : ℕ,
      F (x k) ≠ 0 →
        broydenRankOneInverseDenominator
          (H k) (x (k + 1) - x k) (F (x (k + 1)) - F (x k)) ≠ 0

/-- The admissibility domain for the inverse-Broyden bridge only records the iterate-domain
constraint; the denominator side condition is stored in update membership. -/
def broydenRankOneInverseDom (D : Set Point) : Set (Point × Operator) :=
  {p | p.1 ∈ D}

@[simp] theorem mem_broydenRankOneInverseDom (D : Set Point) (x : Point) (H : Operator) :
    (x, H) ∈ broydenRankOneInverseDom D ↔ x ∈ D :=
  Iff.rfl

/-- The inverse-Broyden update as a singleton-valued inverse quasi-Newton rule on Euclidean
operators. Membership records both the explicit rank-one update and the denominator
nonvanishing side condition from `(5.4.78)`. -/
def broydenRankOneInverseUpdateFunction (F : Point → Point) : JacobianUpdateFunction Point :=
  fun x H ↦
    {HNext |
      broydenRankOneInverseDenominator
          (operatorToMatrix H)
          (inverseQuasiNewtonNextIterate F x H - x)
          (F (inverseQuasiNewtonNextIterate F x H) - F x) ≠ 0 ∧
        HNext =
          matrixToOperator
            (broydenRankOneInverseUpdate
              (operatorToMatrix H)
              (inverseQuasiNewtonNextIterate F x H - x)
              (F (inverseQuasiNewtonNextIterate F x H) - F x))}

/-- Helper for Chapter05 Theorem 5.4.14: membership in the theorem-local singleton inverse
Broyden update rule is exactly the denominator nonvanishing condition together with the explicit
rank-one update formula. -/
@[simp] theorem mem_broydenRankOneInverseUpdateFunction_iff
    (F : Point → Point) (x : Point) (H HNext : Operator) :
    HNext ∈ broydenRankOneInverseUpdateFunction F x H ↔
      broydenRankOneInverseDenominator
          (operatorToMatrix H)
          (inverseQuasiNewtonNextIterate F x H - x)
          (F (inverseQuasiNewtonNextIterate F x H) - F x) ≠ 0 ∧
        HNext =
          matrixToOperator
            (broydenRankOneInverseUpdate
              (operatorToMatrix H)
              (inverseQuasiNewtonNextIterate F x H - x)
              (F (inverseQuasiNewtonNextIterate F x H) - F x)) :=
  Iff.rfl

/-- Helper for Chapter05 Theorem 5.4.14: transporting the initial inverse-matrix error through
`Matrix.toEuclideanCLM` gives the operator-norm error used by the inverse-side Chapter 5 API. -/
theorem matrixToOperator_initialError_norm_eq
    (F : Point → Point)
    (hF : HasQuasiNewtonLocalConvergenceAssumptions D F)
    (H0 : MatrixN) :
    ‖matrixToOperator H0 - hF.referenceInverse‖ =
      ‖H0 - fderivInverseMatrix F hF.xStar‖ := by
  -- First rewrite the reference inverse through the matrix/operator equivalence.
  have href :
      hF.referenceInverse = matrixToOperator (fderivInverseMatrix F hF.xStar) := by
    simp [HasQuasiNewtonLocalConvergenceAssumptions.referenceInverse]
  rw [href, ← map_sub]
  -- Then use the Euclidean matrix/operator norm compatibility.
  simpa [matrixToOperator] using
    (Matrix.l2_opNorm_toEuclideanCLM (H0 - fderivInverseMatrix F hF.xStar))

/-- Helper for Chapter05 Theorem 5.4.14: transporting a Jacobian-side operator error through
`operatorToMatrix` gives the matrix norm used by Theorem 5.4.13. -/
theorem operatorToMatrix_jacobianError_norm_eq
    (F : Point → Point)
    (hF : HasQuasiNewtonLocalConvergenceAssumptions D F)
    (B : Operator) :
    ‖operatorToMatrix B - broydenJacobian F hF.xStar‖ =
      ‖B - fderiv ℝ F hF.xStar‖ := by
  -- Rewrite the reference derivative through the matrix/operator equivalence.
  have href : fderiv ℝ F hF.xStar = matrixToOperator (broydenJacobian F hF.xStar) := by
    simp [broydenJacobian]
  rw [href, ← map_sub]
  -- Then use the Euclidean matrix/operator norm compatibility once.
  simpa [matrixToOperator] using
    (Matrix.l2_opNorm_toEuclideanCLM (operatorToMatrix B - broydenJacobian F hF.xStar)).symm

/-- Helper for Chapter05 Theorem 5.4.14: sufficiently small inverse-side matrix error forces the
initial matrix to be invertible and its Jacobian-side inverse approximation to satisfy the
small-start bound from Theorem 5.4.13. -/
lemma inverseInitialError_transfer
    (D : Set Point) (F : Point → Point)
    (hF : HasQuasiNewtonLocalConvergenceAssumptions D F)
    {δB : ℝ} (hδB : 0 < δB) :
    ∃ δH > 0, ∀ ⦃H0 : MatrixN⦄,
      ‖H0 - fderivInverseMatrix F hF.xStar‖ < δH →
        (matrixToOperator H0).IsInvertible ∧
          ‖operatorToMatrix (matrixToOperator H0).inverse - broydenJacobian F hF.xStar‖ < δB := by
  let Href : Operator := hF.referenceInverse
  let eRef : Point ≃L[ℝ] Point :=
    Classical.choose (ContinuousLinearMap.IsInvertible.inverse hF.fderiv_isInvertible)
  have heRef : (eRef : Operator) = Href :=
    Classical.choose_spec (ContinuousLinearMap.IsInvertible.inverse hF.fderiv_isInvertible)
  have hInvertibleNear :
      Set.range (ContinuousLinearEquiv.toContinuousLinearMap : (Point ≃L[ℝ] Point) → Operator) ∈
        nhds Href := by
    simpa [Href, heRef] using ContinuousLinearEquiv.nhds eRef
  have hInverseContinuous :
      ContinuousAt (fun A : Operator ↦ A.inverse) Href := by
    have hInverseContDiff : ContDiffAt ℝ 1 (fun A : Operator ↦ A.inverse) Href :=
      (ContinuousLinearMap.IsInvertible.inverse hF.fderiv_isInvertible
        |>.contDiffAt_map_inverse)
    exact hInverseContDiff.continuousAt
  have hInverseClose :
      {A : Operator | ‖A.inverse - fderiv ℝ F hF.xStar‖ < δB} ∈ nhds Href := by
    have hRefInv : Href.inverse = fderiv ℝ F hF.xStar := by
      simp [Href, HasQuasiNewtonLocalConvergenceAssumptions.referenceInverse,
        ContinuousLinearMap.IsInvertible.inverse_inverse hF.fderiv_isInvertible]
    have hBall : Metric.ball Href.inverse δB ∈ nhds Href.inverse :=
      Metric.ball_mem_nhds _ hδB
    have hPre := hInverseContinuous hBall
    simpa [Set.preimage, hRefInv, Metric.mem_ball, dist_eq_norm, Href,
      HasQuasiNewtonLocalConvergenceAssumptions.referenceInverse,
      ContinuousLinearMap.IsInvertible.inverse_inverse hF.fderiv_isInvertible] using hPre
  rcases Metric.mem_nhds_iff.mp hInvertibleNear with ⟨ρInv, hρInv, hρInv_mem⟩
  rcases Metric.mem_nhds_iff.mp hInverseClose with ⟨ρClose, hρClose, hρClose_mem⟩
  refine ⟨min ρInv ρClose, lt_min hρInv hρClose, ?_⟩
  intro H0 hH0
  have hH0op :
      ‖matrixToOperator H0 - Href‖ < min ρInv ρClose := by
    simpa [Href, matrixToOperator_initialError_norm_eq F hF H0] using hH0
  have hMemInv :
      matrixToOperator H0 ∈
        Set.range (ContinuousLinearEquiv.toContinuousLinearMap : (Point ≃L[ℝ] Point) → Operator) :=
    hρInv_mem <| by
      simpa [Metric.mem_ball, dist_eq_norm] using lt_of_lt_of_le hH0op (min_le_left _ _)
  have hH0invertible : (matrixToOperator H0).IsInvertible := by
    rcases hMemInv with ⟨e, he⟩
    have heInv : (e : Operator).IsInvertible := ContinuousLinearMap.isInvertible_equiv
    simpa [he] using heInv
  have hInverseOpClose :
      ‖(matrixToOperator H0).inverse - fderiv ℝ F hF.xStar‖ < δB :=
    hρClose_mem <| by
      simpa [Metric.mem_ball, dist_eq_norm] using lt_of_lt_of_le hH0op (min_le_right _ _)
  refine ⟨hH0invertible, ?_⟩
  simpa [operatorToMatrix_jacobianError_norm_eq F hF ((matrixToOperator H0).inverse)]
    using hInverseOpClose

namespace InverseJacobianQuasiNewtonIteration

/-- Helper for Chapter05 Theorem 5.4.14: any inverse-side iteration over the theorem-local
singleton update rule transports to a source-facing generated inverse-Broyden matrix recursion.
-/
theorem toGeneratedBroydenRankOneInverseIteration
    {D : Set Point} {F : Point → Point} {x0 : Point} {H0 : MatrixN}
    (A :
      InverseJacobianQuasiNewtonIteration D F (broydenRankOneInverseDom D)
        (broydenRankOneInverseUpdateFunction F) x0 (matrixToOperator H0)) :
    IsGeneratedBroydenRankOneInverseIteration F x0 H0 A.x (fun k ↦ operatorToMatrix (A.H k)) := by
  refine
    { x_zero := A.x_zero
      H_zero := ?_
      step_eq := ?_
      update_eq := ?_ }
  · -- The transported operator run starts from the prescribed inverse matrix.
    simpa using congrArg operatorToMatrix A.H_zero
  · intro k
    -- The inverse-side step is exactly the source matrix action after transport.
    simpa [inverseQuasiNewtonNextIterate] using A.step_eq k
  · intro k
    -- Read singleton update membership as the explicit inverse-Broyden update formula.
    rcases (mem_broydenRankOneInverseUpdateFunction_iff F (A.x k) (A.H k) (A.H (k + 1))).mp
        (A.update_mem k) with ⟨_, h_update⟩
    rw [← A.step_eq k] at h_update
    simpa using congrArg operatorToMatrix h_update

/-- Helper for Chapter05 Theorem 5.4.14: any inverse-side iteration over the theorem-local
singleton update rule already yields a well-defined source-facing inverse-Broyden matrix run. -/
theorem toWellDefinedBroydenRankOneInverseIteration
    {D : Set Point} {F : Point → Point} {x0 : Point} {H0 : MatrixN}
    (A :
      InverseJacobianQuasiNewtonIteration D F (broydenRankOneInverseDom D)
        (broydenRankOneInverseUpdateFunction F) x0 (matrixToOperator H0)) :
    IsWellDefinedBroydenRankOneInverseIteration D F x0 H0 A.x
      (fun k ↦ operatorToMatrix (A.H k)) := by
  refine
    { generated := A.toGeneratedBroydenRankOneInverseIteration
      iterates_mem := ?_
      denominator_ne := ?_ }
  · -- Domain membership is carried unchanged by the abstract inverse iteration owner.
    intro k
    simpa [broydenRankOneInverseDom] using A.iterates_mem k
  · intro k _
    -- The update rule stores the source denominator condition explicitly in membership.
    have h_mem :
        broydenRankOneInverseDenominator
            (operatorToMatrix (A.H k))
            (inverseQuasiNewtonNextIterate F (A.x k) (A.H k) - A.x k)
            (F (inverseQuasiNewtonNextIterate F (A.x k) (A.H k)) - F (A.x k)) ≠ 0 :=
      (mem_broydenRankOneInverseUpdateFunction_iff F (A.x k) (A.H k) (A.H (k + 1))).mp
        (A.update_mem k) |>.1
    rw [← A.step_eq k] at h_mem
    exact h_mem

end InverseJacobianQuasiNewtonIteration

/-- Helper for Chapter05 Theorem 5.4.14: a source-generated inverse-Broyden matrix recursion
matches any inverse-side iteration on the theorem-local singleton update rule with the same
initial data, stage by stage. -/
theorem generated_eq_inverseJacobianIteration
    {D : Set Point} {F : Point → Point} {x0 : Point} {H0 : MatrixN}
    {x : ℕ → Point} {H : ℕ → MatrixN}
    (A :
      InverseJacobianQuasiNewtonIteration D F (broydenRankOneInverseDom D)
        (broydenRankOneInverseUpdateFunction F) x0 (matrixToOperator H0))
    (hgen : IsGeneratedBroydenRankOneInverseIteration F x0 H0 x H) :
    ∀ k : ℕ, x k = A.x k ∧ matrixToOperator (H k) = A.H k := by
  intro k
  induction k with
  | zero =>
      -- The two recursions start from the same initial point and inverse approximation.
      exact ⟨by simpa [hgen.x_zero] using A.x_zero.symm, by simpa [hgen.H_zero] using A.H_zero.symm⟩
  | succ k ih =>
      rcases ih with ⟨hxk, hHk⟩
      have hHlin : (H k).toEuclideanLin = A.H k := by
        rw [← Matrix.coe_toEuclideanCLM_eq_toEuclideanLin]
        exact congrArg (fun T : Operator ↦ (T : Point →ₗ[ℝ] Point)) hHk
      have h_step_apply :
          (H k).toEuclideanLin (F (A.x k)) = A.H k (F (A.x k)) := by
        exact congrArg (fun T : Point →ₗ[ℝ] Point ↦ T (F (A.x k))) hHlin
      have hxsucc : x (k + 1) = A.x (k + 1) := by
        -- The step equation is deterministic once the current point and inverse matrix agree.
        calc
          x (k + 1) = x k - (H k).toEuclideanLin (F (x k)) := hgen.step_eq k
          _ = A.x k - (H k).toEuclideanLin (F (A.x k)) := by rw [hxk]
          _ = A.x k - A.H k (F (A.x k)) := by
            rw [h_step_apply]
          _ = A.x (k + 1) := by rw [A.step_eq k, inverseQuasiNewtonNextIterate]
      rcases (mem_broydenRankOneInverseUpdateFunction_iff F (A.x k) (A.H k) (A.H (k + 1))).mp
          (A.update_mem k) with ⟨_, h_updateA⟩
      rw [← A.step_eq k, ← hxk, ← hxsucc, ← hHk] at h_updateA
      have hHsucc : matrixToOperator (H (k + 1)) = A.H (k + 1) := by
        -- The singleton update rule forces the next inverse approximation to be the same.
        calc
          matrixToOperator (H (k + 1))
              = matrixToOperator
                  (broydenRankOneInverseUpdate
                    (H k)
                    (x (k + 1) - x k)
                    (F (x (k + 1)) - F (x k))) := by rw [hgen.update_eq k]
          _ = A.H (k + 1) := by simpa using h_updateA.symm
      exact ⟨hxsucc, hHsucc⟩

/-- Helper for Chapter05 Theorem 5.4.14: if the inverse-Broyden denominator vanishes, then the
standard companion rank-one update has a nontrivial kernel and cannot be invertible. -/
lemma broydenRankOneUpdate_not_invertible_of_zeroInverseDenominator
    {H : MatrixN} {s y : Point}
    (hInv : (matrixToOperator H).IsInvertible)
    (hs : s ≠ 0)
    (hρ : broydenRankOneInverseDenominator H s y = 0) :
    ¬ (matrixToOperator
          (broydenRankOneUpdate
            (operatorToMatrix (matrixToOperator H).inverse) s y)).IsInvertible := by
  -- Route correction: use the explicit kernel vector `s - H y` rather than the false
  -- inverse-owner update-condition scaffolding from the previous route.
  intro hUpdateInv
  let B : MatrixN := operatorToMatrix (matrixToOperator H).inverse
  let z : Point := s - H.toEuclideanLin y
  have hHlin : H.toEuclideanLin = matrixToOperator H := by
    simpa [matrixToOperator] using (Matrix.coe_toEuclideanCLM_eq_toEuclideanLin H).symm
  have hBlin : B.toEuclideanLin = (matrixToOperator H).inverse := by
    change (operatorToMatrix ((matrixToOperator H).inverse)).toEuclideanLin =
        (matrixToOperator H).inverse
    simp
  have hss : dotProduct s s ≠ 0 := by
    intro hzero
    exact hs <| by
      simpa using dotProduct_self_eq_zero.mp hzero
  have hz_ne : z ≠ 0 := by
    intro hz
    have hHy : H.toEuclideanLin y = s := by
      have hz' : s - H.toEuclideanLin y = 0 := by
        simpa [z] using hz
      exact (sub_eq_zero.mp hz').symm
    have hss_zero : dotProduct s s = 0 := by
      simpa [broydenRankOneInverseDenominator_eq, hHy] using hρ
    exact hss hss_zero
  have hBHy : B.toEuclideanLin (H.toEuclideanLin y) = y := by
    rw [hBlin, hHlin]
    simpa using hInv.inverse_apply_self y
  have hBz :
      B.toEuclideanLin z = B.toEuclideanLin s - y := by
    -- Apply the transported inverse to the kernel candidate and cancel `H`.
    calc
      B.toEuclideanLin z = B.toEuclideanLin (s - H.toEuclideanLin y) := by rfl
      _ = B.toEuclideanLin s - B.toEuclideanLin (H.toEuclideanLin y) := by
            rw [map_sub]
      _ = B.toEuclideanLin s - y := by rw [hBHy]
  have hsz : dotProduct s z = dotProduct s s := by
    -- The vanishing denominator removes the mixed term from the Gram pairing.
    calc
      dotProduct s z = dotProduct s (s - H.toEuclideanLin y) := by rfl
      _ = dotProduct s s - dotProduct s (H.toEuclideanLin y) := by rw [dotProduct_sub]
      _ = dotProduct s s := by simpa [broydenRankOneInverseDenominator_eq] using hρ
  have hscalar : (dotProduct s s)⁻¹ * dotProduct s z = 1 := by
    rw [hsz]
    field_simp [hss]
  have hz_kernel :
      Matrix.toEuclideanLin (broydenRankOneUpdate B s y) z = 0 := by
    -- The standard companion update kills the explicit witness `z`.
    calc
      Matrix.toEuclideanLin (broydenRankOneUpdate B s y) z
          = B.toEuclideanLin z +
              (((dotProduct s s)⁻¹ * dotProduct s z) • (y - B.toEuclideanLin s)) := by
                rw [broydenRankOneUpdate_apply]
      _ = (B.toEuclideanLin s - y) + (1 : ℝ) • (y - B.toEuclideanLin s) := by
            rw [hBz, hscalar]
      _ = 0 := by simp
  have hz_zero : z = 0 := by
    -- Invertibility would force the kernel witness to vanish.
    have hz_image_zero : (matrixToOperator (broydenRankOneUpdate B s y)) z = 0 := by
      simpa using hz_kernel
    calc
      z = (matrixToOperator (broydenRankOneUpdate B s y)).inverse
            ((matrixToOperator (broydenRankOneUpdate B s y)) z) := by
              symm
              exact hUpdateInv.inverse_apply_self z
      _ = (matrixToOperator (broydenRankOneUpdate B s y)).inverse 0 := by rw [hz_image_zero]
      _ = 0 := by simp
  exact hz_ne hz_zero

/-- Helper for Chapter05 Theorem 5.4.14: under a nonzero secant norm `σ` and nonzero inverse
denominator `ρ`, the scalar appearing in the inverse-after-standard composition collapses to the
original coefficient. -/
lemma inverseAfterStandardScalar_eq {σ ρ dz : ℝ}
    (hσ : σ ≠ 0) (hρ : ρ ≠ 0) :
    ρ⁻¹ * (dz - ((σ⁻¹ * dz) * (σ - ρ))) = σ⁻¹ * dz := by
  field_simp [hσ, hρ]
  ring

/-- Helper for Chapter05 Theorem 5.4.14: under a nonzero secant norm `σ` and nonzero inverse
denominator `ρ`, the scalar appearing in the standard-after-inverse composition collapses to the
inverse-side coefficient. -/
lemma standardAfterInverseScalar_eq {σ ρ dz : ℝ}
    (hσ : σ ≠ 0) (hρ : ρ ≠ 0) :
    σ⁻¹ * (dz + ((ρ⁻¹ * dz) * (σ - ρ))) = ρ⁻¹ * dz := by
  field_simp [hσ, hρ]
  ring

/-- Helper for Chapter05 Theorem 5.4.14: under the nonzero denominator hypothesis, the
inverse-Broyden update composed after the standard Broyden companion update fixes each vector. -/
lemma broydenInverseAfterStandard_apply_eq_self
    {H : MatrixN} {s y : Point}
    (hInv : (matrixToOperator H).IsInvertible)
    (hρ : broydenRankOneInverseDenominator H s y ≠ 0)
    (z : Point) :
    (matrixToOperator (broydenRankOneInverseUpdate H s y) ∘L
        matrixToOperator
          (broydenRankOneUpdate (operatorToMatrix (matrixToOperator H).inverse) s y)) z =
      z := by
  let B : MatrixN := operatorToMatrix (matrixToOperator H).inverse
  let u : Point := s - H.toEuclideanLin y
  let w : Point := y - B.toEuclideanLin s
  let S : Operator := matrixToOperator (broydenRankOneUpdate B s y)
  let T : Operator := matrixToOperator (broydenRankOneInverseUpdate H s y)
  have hHlin : H.toEuclideanLin = matrixToOperator H := by
    simpa [matrixToOperator] using (Matrix.coe_toEuclideanCLM_eq_toEuclideanLin H).symm
  have hBlin : B.toEuclideanLin = (matrixToOperator H).inverse := by
    change (operatorToMatrix ((matrixToOperator H).inverse)).toEuclideanLin =
        (matrixToOperator H).inverse
    simp
  have hσ_ne : dotProduct s s ≠ 0 := by
    intro hzero
    have hs_zero : s = 0 := by
      simpa using dotProduct_self_eq_zero.mp hzero
    have hρ_zero : broydenRankOneInverseDenominator H s y = 0 := by
      simp [broydenRankOneInverseDenominator_eq, hs_zero]
    exact hρ hρ_zero
  have hHB : ∀ z : Point, H.toEuclideanLin (B.toEuclideanLin z) = z := by
    intro z
    rw [hBlin, hHlin]
    simpa using hInv.self_apply_inverse z
  have hHu : H.toEuclideanLin y - s = -u := by
    simp [u, sub_eq_add_neg, add_comm]
  let α : ℝ := (dotProduct s s)⁻¹ * dotProduct s z
  let β : ℝ :=
    (broydenRankOneInverseDenominator H s y)⁻¹ *
      (dotProduct s z - α *
        (dotProduct s s - broydenRankOneInverseDenominator H s y))
  have hSz :
      S z = B.toEuclideanLin z + α • w := by
    calc
      S z = Matrix.toEuclideanLin (broydenRankOneUpdate B s y) z := by
            unfold S
            rw [matrixToOperator_apply]
      _ = B.toEuclideanLin z + α • w := by
            simpa [α, w] using broydenRankOneUpdate_apply B s y z
  have hHSz :
      H.toEuclideanLin (S z) = z - α • u := by
    -- Applying `H` to the standard step collapses the inverse pair and exposes `u`.
    have hHw : α • H.toEuclideanLin w = α • (H.toEuclideanLin y - s) := by
      congr 1
      calc
        H.toEuclideanLin w = H.toEuclideanLin (y - B.toEuclideanLin s) := by rfl
        _ = H.toEuclideanLin y - H.toEuclideanLin (B.toEuclideanLin s) := by
              rw [map_sub]
        _ = H.toEuclideanLin y - s := by rw [hHB s]
    calc
      H.toEuclideanLin (S z) = H.toEuclideanLin (B.toEuclideanLin z + α • w) := by
        rw [hSz]
      _ = H.toEuclideanLin (B.toEuclideanLin z) + α • H.toEuclideanLin w := by
            rw [map_add, map_smul]
      _ = z + α • (H.toEuclideanLin y - s) := by
            rw [hHB z]
            rw [hHw]
      _ = z + α • (-u) := by rw [hHu]
      _ = z - α • u := by simp [sub_eq_add_neg]
  have hdot :
      dotProduct s (H.toEuclideanLin (S z)) =
        dotProduct s z - α *
          (dotProduct s s - broydenRankOneInverseDenominator H s y) := by
    -- The same witness `u` records the denominator defect in the transported scalar.
    have hdu :
        dotProduct s u = dotProduct s s - broydenRankOneInverseDenominator H s y := by
      simp [u, broydenRankOneInverseDenominator_eq, dotProduct_sub]
    have hHSzDot : dotProduct s (H.toEuclideanLin (S z)) = dotProduct s (z - α • u) := by
      exact congrArg (fun t : Point ↦ dotProduct s t) hHSz
    calc
      dotProduct s (H.toEuclideanLin (S z))
          = dotProduct s (z - α • u) := hHSzDot
      _ = dotProduct s z - α • dotProduct s u := by
            rw [dotProduct_sub, dotProduct_smul]
      _ = dotProduct s z - α * dotProduct s u := by
            rw [smul_eq_mul]
      _ = dotProduct s z - α *
            (dotProduct s s - broydenRankOneInverseDenominator H s y) := by
            rw [hdu]
  have hβ_eq : β = α := by
    dsimp [α, β]
    exact inverseAfterStandardScalar_eq hσ_ne hρ
  have hβ_zero : -α + β = 0 := by
    rw [hβ_eq]
    ring
  calc
    (T ∘L S) z
        = H.toEuclideanLin (S z) +
            (((broydenRankOneInverseDenominator H s y)⁻¹ *
                dotProduct s (H.toEuclideanLin (S z))) • u) := by
                  calc
                    T (S z)
                        = Matrix.toEuclideanLin (broydenRankOneInverseUpdate H s y) (S z) := by
                            unfold T
                            rw [matrixToOperator_apply]
                    _ = H.toEuclideanLin (S z) +
                        (((broydenRankOneInverseDenominator H s y)⁻¹ *
                            dotProduct s (H.toEuclideanLin (S z))) • u) := by
                          rw [broydenRankOneInverseUpdate_apply]
    _ = (z - α • u) +
          (((broydenRankOneInverseDenominator H s y)⁻¹ *
              dotProduct s (H.toEuclideanLin (S z))) • u) := by rw [hHSz]
    _ = (z - α • u) +
          (((broydenRankOneInverseDenominator H s y)⁻¹ *
              (dotProduct s z - α *
                (dotProduct s s - broydenRankOneInverseDenominator H s y))) • u) := by
          rw [hdot]
    _ = (z - α • u) + β • u := by
          rfl
    _ = z + ((-α + β) • u) := by
          ext i
          simp [sub_eq_add_neg, add_smul]
          ring
    _ = z := by rw [hβ_zero, zero_smul, add_zero]

/-- Helper for Chapter05 Theorem 5.4.14: under the nonzero denominator hypothesis, the
inverse-Broyden update composed after the standard Broyden companion update is the identity. -/
lemma broydenInverseAfterStandard_eq_id
    {H : MatrixN} {s y : Point}
    (hInv : (matrixToOperator H).IsInvertible)
    (hρ : broydenRankOneInverseDenominator H s y ≠ 0) :
    matrixToOperator (broydenRankOneInverseUpdate H s y) ∘L
      matrixToOperator
        (broydenRankOneUpdate (operatorToMatrix (matrixToOperator H).inverse) s y) =
      ContinuousLinearMap.id ℝ Point := by
  ext z i
  exact congrArg (fun v : Point ↦ v i) (broydenInverseAfterStandard_apply_eq_self hInv hρ z)

/-- Helper for Chapter05 Theorem 5.4.14: under the nonzero denominator hypothesis, the
standard Broyden companion update composed after the inverse-Broyden update fixes each vector. -/
lemma standardAfterBroydenInverse_apply_eq_self
    {H : MatrixN} {s y : Point}
    (hInv : (matrixToOperator H).IsInvertible)
    (hρ : broydenRankOneInverseDenominator H s y ≠ 0)
    (z : Point) :
    (matrixToOperator
        (broydenRankOneUpdate (operatorToMatrix (matrixToOperator H).inverse) s y) ∘L
      matrixToOperator (broydenRankOneInverseUpdate H s y)) z =
      z := by
  let B : MatrixN := operatorToMatrix (matrixToOperator H).inverse
  let u : Point := s - H.toEuclideanLin y
  let w : Point := y - B.toEuclideanLin s
  let S : Operator := matrixToOperator (broydenRankOneUpdate B s y)
  let T : Operator := matrixToOperator (broydenRankOneInverseUpdate H s y)
  have hHlin : H.toEuclideanLin = matrixToOperator H := by
    simpa [matrixToOperator] using (Matrix.coe_toEuclideanCLM_eq_toEuclideanLin H).symm
  have hBlin : B.toEuclideanLin = (matrixToOperator H).inverse := by
    change (operatorToMatrix ((matrixToOperator H).inverse)).toEuclideanLin =
        (matrixToOperator H).inverse
    simp
  have hσ_ne : dotProduct s s ≠ 0 := by
    intro hzero
    have hs_zero : s = 0 := by
      simpa using dotProduct_self_eq_zero.mp hzero
    have hρ_zero : broydenRankOneInverseDenominator H s y = 0 := by
      simp [broydenRankOneInverseDenominator_eq, hs_zero]
    exact hρ hρ_zero
  have hBH : ∀ z : Point, B.toEuclideanLin (H.toEuclideanLin z) = z := by
    intro z
    rw [hBlin, hHlin]
    simpa using hInv.inverse_apply_self z
  have hBw : B.toEuclideanLin s - y = -w := by
    simp [w, sub_eq_add_neg, add_comm]
  let α : ℝ := (broydenRankOneInverseDenominator H s y)⁻¹ *
    dotProduct s (H.toEuclideanLin z)
  let β : ℝ :=
    (dotProduct s s)⁻¹ *
      (dotProduct s (H.toEuclideanLin z) + α *
        (dotProduct s s - broydenRankOneInverseDenominator H s y))
  have hTz :
      T z = H.toEuclideanLin z + α • u := by
    calc
      T z = Matrix.toEuclideanLin (broydenRankOneInverseUpdate H s y) z := by
            unfold T
            rw [matrixToOperator_apply]
      _ = H.toEuclideanLin z + α • u := by
            rw [broydenRankOneInverseUpdate_apply]
  have hBTz :
      B.toEuclideanLin (T z) = z - α • w := by
    -- Applying the transported inverse to the inverse-side step exposes `w`.
    have hBu : α • B.toEuclideanLin u = α • (B.toEuclideanLin s - y) := by
      congr 1
      calc
        B.toEuclideanLin u = B.toEuclideanLin (s - H.toEuclideanLin y) := by rfl
        _ = B.toEuclideanLin s - B.toEuclideanLin (H.toEuclideanLin y) := by
              rw [map_sub]
        _ = B.toEuclideanLin s - y := by rw [hBH y]
    calc
      B.toEuclideanLin (T z) = B.toEuclideanLin (H.toEuclideanLin z + α • u) := by
        rw [hTz]
      _ = B.toEuclideanLin (H.toEuclideanLin z) + α • B.toEuclideanLin u := by
            rw [map_add, map_smul]
      _ = z + α • (B.toEuclideanLin s - y) := by
            rw [hBH z]
            rw [hBu]
      _ = z + α • (-w) := by rw [hBw]
      _ = z - α • w := by simp [sub_eq_add_neg]
  have hdot :
      dotProduct s (T z) =
        dotProduct s (H.toEuclideanLin z) + α *
          (dotProduct s s - broydenRankOneInverseDenominator H s y) := by
    -- The same rank-one witness controls the standard secant scalar after transport back.
    have hdu :
        dotProduct s u = dotProduct s s - broydenRankOneInverseDenominator H s y := by
      simp [u, broydenRankOneInverseDenominator_eq, dotProduct_sub]
    have hTzDot : dotProduct s (T z) = dotProduct s (H.toEuclideanLin z + α • u) := by
      exact congrArg (fun t : Point ↦ dotProduct s t) hTz
    calc
      dotProduct s (T z) = dotProduct s (H.toEuclideanLin z + α • u) := hTzDot
      _ = dotProduct s (H.toEuclideanLin z) + dotProduct s (α • u) := by
            rw [dotProduct_add]
      _ = dotProduct s (H.toEuclideanLin z) + α • dotProduct s u := by
            rw [dotProduct_smul]
      _ = dotProduct s (H.toEuclideanLin z) + α * dotProduct s u := by
            rw [smul_eq_mul]
      _ = dotProduct s (H.toEuclideanLin z) + α *
            (dotProduct s s - broydenRankOneInverseDenominator H s y) := by
            rw [hdu]
  have hβ_eq : β = α := by
    dsimp [α, β]
    exact standardAfterInverseScalar_eq hσ_ne hρ
  have hβ_zero : -α + β = 0 := by
    rw [hβ_eq]
    ring
  calc
    (S ∘L T) z
        = B.toEuclideanLin (T z) +
            (((dotProduct s s)⁻¹ * dotProduct s (T z)) • w) := by
                  calc
                    S (T z) = Matrix.toEuclideanLin (broydenRankOneUpdate B s y) (T z) :=
                        by
                          unfold S
                          rw [matrixToOperator_apply]
                    _ = B.toEuclideanLin (T z) +
                        (((dotProduct s s)⁻¹ * dotProduct s (T z)) • w) := by
                          rw [broydenRankOneUpdate_apply]
    _ = (z - α • w) + β • w := by rw [hBTz, hdot]
    _ = z + ((-α + β) • w) := by
          ext i
          simp [sub_eq_add_neg, add_smul]
          ring
    _ = z := by rw [hβ_zero, zero_smul, add_zero]

/-- Helper for Chapter05 Theorem 5.4.14: under the nonzero denominator hypothesis, the
standard Broyden companion update composed after the inverse-Broyden update is the identity. -/
lemma standardAfterBroydenInverse_eq_id
    {H : MatrixN} {s y : Point}
    (hInv : (matrixToOperator H).IsInvertible)
    (hρ : broydenRankOneInverseDenominator H s y ≠ 0) :
    matrixToOperator
        (broydenRankOneUpdate (operatorToMatrix (matrixToOperator H).inverse) s y) ∘L
      matrixToOperator (broydenRankOneInverseUpdate H s y) =
      ContinuousLinearMap.id ℝ Point := by
  ext z i
  exact congrArg (fun v : Point ↦ v i) (standardAfterBroydenInverse_apply_eq_self hInv hρ z)

/-- Helper for Chapter05 Theorem 5.4.14: once the inverse-side denominator is nonzero, the
inverse-Broyden rank-one update and the standard Broyden rank-one update are stagewise inverses
of one another under the Euclidean matrix/operator equivalence. -/
lemma broydenRankOneInverseUpdate_inverse_eq_broydenRankOneUpdate
    {H : MatrixN} {s y : Point}
    (hInv : (matrixToOperator H).IsInvertible)
    (hρ : broydenRankOneInverseDenominator H s y ≠ 0) :
    operatorToMatrix (matrixToOperator (broydenRankOneInverseUpdate H s y)).inverse =
      broydenRankOneUpdate (operatorToMatrix (matrixToOperator H).inverse) s y := by
  let B : MatrixN := operatorToMatrix (matrixToOperator H).inverse
  let S : Operator := matrixToOperator (broydenRankOneUpdate B s y)
  let T : Operator := matrixToOperator (broydenRankOneInverseUpdate H s y)
  have hTS : T ∘L S = ContinuousLinearMap.id ℝ Point :=
    broydenInverseAfterStandard_eq_id hInv hρ
  have hST : S ∘L T = ContinuousLinearMap.id ℝ Point :=
    standardAfterBroydenInverse_eq_id hInv hρ
  exact
    by
      simpa [B, S, T] using
        congrArg operatorToMatrix (ContinuousLinearMap.inverse_eq hTS hST)

/-- Helper for Chapter05 Theorem 5.4.14: on an active inverse-Broyden stage, invertibility of
the current inverse approximation forces the realized step to be nonzero. -/
lemma inverseBroyden_activeStep_ne_zero_of_invertible
    {F : Point → Point} {x0 : Point} {H0 : MatrixN}
    {x : ℕ → Point} {H : ℕ → MatrixN}
    (hgen : IsGeneratedBroydenRankOneInverseIteration F x0 H0 x H)
    (k : ℕ)
    (hInv : (matrixToOperator (H k)).IsInvertible)
    (hFx : F (x k) ≠ 0) :
    x (k + 1) - x k ≠ 0 := by
  intro hstepZero
  -- Rewrite the stationary-step hypothesis into a vanishing image under the current inverse map.
  have hImageZero : matrixToOperator (H k) (F (x k)) = 0 := by
    have hstep :
        x (k + 1) - x k = -matrixToOperator (H k) (F (x k)) := by
      rw [hgen.step_eq k]
      simp [matrixToOperator_apply]
    rw [hstepZero] at hstep
    simpa using hstep
  -- Apply the inverse operator to move the contradiction back to `F (x k) = 0`.
  have hFxZero : F (x k) = 0 := by
    calc
      F (x k) =
          (matrixToOperator (H k)).inverse (matrixToOperator (H k) (F (x k))) := by
            symm
            exact hInv.inverse_apply_self (F (x k))
      _ = (matrixToOperator (H k)).inverse 0 := by rw [hImageZero]
      _ = 0 := by simp
  exact hFx hFxZero

/-- Helper for Chapter05 Theorem 5.4.14: if the explicit standard Broyden companion update is
invertible, then the matching inverse-Broyden denominator cannot vanish. -/
lemma inverseDenominator_ne_of_companionUpdateInvertible
    {H : MatrixN} {s y : Point}
    (hInv : (matrixToOperator H).IsInvertible)
    (hs : s ≠ 0)
    (hUpdateInv :
      (matrixToOperator
        (broydenRankOneUpdate
          (operatorToMatrix (matrixToOperator H).inverse) s y)).IsInvertible) :
    broydenRankOneInverseDenominator H s y ≠ 0 := by
  -- Contraposition reduces the denominator claim to the previously isolated noninvertibility
  -- witness for the companion rank-one update.
  intro hρ
  exact
    broydenRankOneUpdate_not_invertible_of_zeroInverseDenominator hInv hs hρ hUpdateInv

/-- Helper for Chapter05 Theorem 5.4.14: the standard Broyden companion run built from the same
small start matches the source inverse-Broyden run stage by stage. -/
lemma generatedBroydenCompanion_inverseRelation
    {D : Set Point} {F : Point → Point} {x0 : Point} {H0 : MatrixN}
    {x : ℕ → Point} {H : ℕ → MatrixN} {xB : ℕ → Point} {B : ℕ → MatrixN}
    (hgen : IsGeneratedBroydenRankOneInverseIteration F x0 H0 x H)
    (hWellB :
      IsWellDefinedBroydenRankOneIteration D F x0
        (operatorToMatrix (matrixToOperator H0).inverse) xB B) :
    ∀ k : ℕ,
      xB k = x k ∧
        B k = operatorToMatrix (matrixToOperator (H k)).inverse := by
  intro k
  induction k with
  | zero =>
      -- Both runs start from the same point and from stagewise inverse initial matrices.
      exact
        ⟨by simpa [hgen.x_zero] using hWellB.generated.x_zero,
          by simpa [hgen.H_zero] using hWellB.generated.B_zero⟩
  | succ k ih =>
      rcases ih with ⟨hxk, hBk⟩
      have hBkOp : matrixToOperator (B k) = (matrixToOperator (H k)).inverse := by
        simpa using congrArg matrixToOperator hBk
      have hHkInv : (matrixToOperator (H k)).IsInvertible := by
        have hBkInv : (matrixToOperator (B k)).IsInvertible := hWellB.matrices_invertible k
        rw [hBkOp] at hBkInv
        exact ContinuousLinearMap.IsInvertible.of_isInvertible_inverse hBkInv
      -- The two step equations agree once the current Jacobian-side matrix is recognized as the
      -- inverse of the source inverse approximation.
      have hxsucc : xB (k + 1) = x (k + 1) := by
        calc
          xB (k + 1) = broydenNextIterate F (xB k) (B k) := hWellB.generated.step_eq k
          _ = broydenNextIterate F (x k) (B k) := by rw [hxk]
          _ = quasiNewtonNextIterate F (x k) (matrixToOperator (B k)) := by
                simp [broydenNextIterate]
          _ = quasiNewtonNextIterate F (x k) ((matrixToOperator (H k)).inverse) := by
                rw [hBkOp]
          _ = inverseQuasiNewtonNextIterate F (x k) (matrixToOperator (H k)) := by
                symm
                exact
                  inverseQuasiNewtonNextIterate_eq_quasiNewtonNextIterate_inverse
                    F (x k) (matrixToOperator (H k)) hHkInv
          _ = x (k + 1) := by
                simpa [inverseQuasiNewtonNextIterate, matrixToOperator_apply] using
                  (hgen.step_eq k).symm
      by_cases hFx : F (x k) = 0
      · -- On an exact-root stage, both recursions freeze, so the inverse relation propagates
        -- without invoking the active denominator condition.
        have hxFreeze : x (k + 1) = x k := by
          calc
            x (k + 1) = x k - (H k).toEuclideanLin (F (x k)) := hgen.step_eq k
            _ = x k := by simp [hFx]
        have hHFreeze : H (k + 1) = H k := by
          calc
            H (k + 1) =
                broydenRankOneInverseUpdate
                  (H k) (x (k + 1) - x k) (F (x (k + 1)) - F (x k)) := hgen.update_eq k
            _ = H k := by
                  rw [hxFreeze, hFx]
                  simp [broydenRankOneInverseUpdate, broydenRankOneInverseDenominator]
        have hBFreeze : B (k + 1) = B k := by
          calc
            B (k + 1) =
                broydenRankOneUpdate
                  (B k) (xB (k + 1) - xB k) (F (xB (k + 1)) - F (xB k)) :=
                hWellB.generated.update_eq k
            _ = B k := by
                  rw [hxsucc, hxk, hxFreeze, hFx]
                  simp [broydenRankOneUpdate]
        exact
          ⟨hxsucc,
            calc
              B (k + 1) = B k := hBFreeze
              _ = operatorToMatrix (matrixToOperator (H k)).inverse := hBk
              _ = operatorToMatrix (matrixToOperator (H (k + 1))).inverse := by
                    rw [hHFreeze]⟩
      · -- On an active stage, companion invertibility forces the inverse-side denominator to be
        -- nonzero, so the two updates are inverse to one another at the next stage.
        have hs :
            x (k + 1) - x k ≠ 0 :=
          inverseBroyden_activeStep_ne_zero_of_invertible hgen k hHkInv hFx
        have hBsucc :
            B (k + 1) =
              broydenRankOneUpdate
                (operatorToMatrix (matrixToOperator (H k)).inverse)
                (x (k + 1) - x k)
                (F (x (k + 1)) - F (x k)) := by
          rw [hWellB.generated.update_eq k, hBk, hxsucc, hxk]
        have hBsuccInv :
            (matrixToOperator
              (broydenRankOneUpdate
                (operatorToMatrix (matrixToOperator (H k)).inverse)
                (x (k + 1) - x k)
                (F (x (k + 1)) - F (x k)))).IsInvertible := by
          simpa [hBsucc] using hWellB.matrices_invertible (k + 1)
        have hρ :
            broydenRankOneInverseDenominator
              (H k) (x (k + 1) - x k) (F (x (k + 1)) - F (x k)) ≠ 0 :=
          inverseDenominator_ne_of_companionUpdateInvertible hHkInv hs hBsuccInv
        exact
          ⟨hxsucc,
            calc
              B (k + 1)
                  = broydenRankOneUpdate
                      (operatorToMatrix (matrixToOperator (H k)).inverse)
                      (x (k + 1) - x k)
                      (F (x (k + 1)) - F (x k)) := hBsucc
              _ = operatorToMatrix
                    (matrixToOperator
                      (broydenRankOneInverseUpdate
                        (H k) (x (k + 1) - x k)
                          (F (x (k + 1)) - F (x k)))).inverse := by
                    symm
                    exact
                      broydenRankOneInverseUpdate_inverse_eq_broydenRankOneUpdate hHkInv hρ
              _ = operatorToMatrix (matrixToOperator (H (k + 1))).inverse := by
                    rw [hgen.update_eq k]⟩

/-- Helper for Chapter05 Theorem 5.4.14: once the standard Broyden companion run is known to be
well-defined and stagewise inverse to the source matrices, the original inverse run is
well-defined on `D`. -/
lemma wellDefinedInverse_of_companion
    {D : Set Point} {F : Point → Point} {x0 : Point} {H0 : MatrixN}
    {x : ℕ → Point} {H : ℕ → MatrixN} {xB : ℕ → Point} {B : ℕ → MatrixN}
    (hgen : IsGeneratedBroydenRankOneInverseIteration F x0 H0 x H)
    (hWellB :
      IsWellDefinedBroydenRankOneIteration D F x0
        (operatorToMatrix (matrixToOperator H0).inverse) xB B)
    (hMatch :
      ∀ k : ℕ,
        xB k = x k ∧
          B k = operatorToMatrix (matrixToOperator (H k)).inverse) :
    IsWellDefinedBroydenRankOneInverseIteration D F x0 H0 x H := by
  refine
    { generated := hgen
      iterates_mem := ?_
      denominator_ne := ?_ }
  · -- The companion and source runs share the same iterate sequence stage by stage.
    intro k
    simpa [(hMatch k).1] using hWellB.iterates_mem k
  · intro k hFx
    let hBk : B k = operatorToMatrix (matrixToOperator (H k)).inverse := (hMatch k).2
    have hBkOp : matrixToOperator (B k) = (matrixToOperator (H k)).inverse := by
      simpa using congrArg matrixToOperator hBk
    have hHkInv : (matrixToOperator (H k)).IsInvertible := by
      have hBkInv : (matrixToOperator (B k)).IsInvertible := hWellB.matrices_invertible k
      rw [hBkOp] at hBkInv
      exact ContinuousLinearMap.IsInvertible.of_isInvertible_inverse hBkInv
    -- Active stages of the inverse run produce nonzero steps, which is the only extra side
    -- condition needed to transport denominator nonvanishing from the companion update.
    have hs :
        x (k + 1) - x k ≠ 0 :=
      inverseBroyden_activeStep_ne_zero_of_invertible hgen k hHkInv hFx
    have hBsucc :
        B (k + 1) =
          broydenRankOneUpdate
            (operatorToMatrix (matrixToOperator (H k)).inverse)
            (x (k + 1) - x k)
            (F (x (k + 1)) - F (x k)) := by
      rw [hWellB.generated.update_eq k, hBk, (hMatch (k + 1)).1, (hMatch k).1]
    have hBsuccInv :
        (matrixToOperator
          (broydenRankOneUpdate
            (operatorToMatrix (matrixToOperator (H k)).inverse)
            (x (k + 1) - x k)
            (F (x (k + 1)) - F (x k)))).IsInvertible := by
      simpa [hBsucc] using hWellB.matrices_invertible (k + 1)
    exact inverseDenominator_ne_of_companionUpdateInvertible hHkInv hs hBsuccInv

/-- Theorem 5 4 14

Chapter05 Theorem 5.4.14: if `F : ℝ^n → ℝ^n` satisfies
`HasQuasiNewtonLocalConvergenceAssumptions D F`, then there are radii `ε`, `δ > 0` such that
every initial point `x0` and initial inverse-Jacobian approximation `H0` with
`‖x0 - hF.xStar‖ < ε` and `‖H0 - fderivInverseMatrix F hF.xStar‖ < δ` have the property that
every inverse-Broyden rank-one sequence pair `x`, `H` generated by `(5.4.77)`-`(5.4.78)` from
`x0`, `H0` is well-defined and the iterate sequence `x` converges to `hF.xStar`
`Q`-superlinearly. -/
theorem broydenRankOneInverse_qSuperlinearConvergence_of_small_initial_pair
    (D : Set Point) (F : Point → Point)
    (hF : HasQuasiNewtonLocalConvergenceAssumptions D F) :
    ∃ ε > 0, ∃ δ > 0, ∀ x0 H0,
      ‖x0 - hF.xStar‖ < ε →
      ‖H0 - fderivInverseMatrix F hF.xStar‖ < δ →
      ∀ x : ℕ → Point, ∀ H : ℕ → MatrixN,
        IsGeneratedBroydenRankOneInverseIteration F x0 H0 x H →
          IsWellDefinedBroydenRankOneInverseIteration D F x0 H0 x H ∧
            HasQSuperlinearConvergenceTo x hF.xStar := by
  -- Route correction: prove the inverse theorem by a direct reduction to Theorem 5.4.13 on the
  -- standard Broyden companion recursion, not through the false inverse-owner update-condition.
  rcases broydenRankOne_qSuperlinearConvergence_of_small_initial_pair D F hF with
    ⟨ε, hε, δB, hδB, hmainB⟩
  rcases inverseInitialError_transfer D F hF hδB with ⟨δH, hδH, htransfer⟩
  refine ⟨ε, hε, δH, hδH, ?_⟩
  intro x0 H0 hx0 hH0 x H hgen
  obtain ⟨_, hB0close⟩ := htransfer hH0
  let B0 : MatrixN := operatorToMatrix (matrixToOperator H0).inverse
  let companion : ℕ → Point × MatrixN :=
    Nat.rec (x0, B0) fun _ p ↦
      let xk := p.1
      let Bk := p.2
      let xNext := broydenNextIterate F xk Bk
      (xNext, broydenRankOneUpdate Bk (xNext - xk) (F xNext - F xk))
  let xB : ℕ → Point := fun k ↦ (companion k).1
  let B : ℕ → MatrixN := fun k ↦ (companion k).2
  have hcomp_zero : companion 0 = (x0, B0) := by
    simp [companion]
  have hcomp_succ :
      ∀ k : ℕ,
        companion (k + 1) =
          let p := companion k
          let xk := p.1
          let Bk := p.2
          let xNext := broydenNextIterate F xk Bk
          (xNext, broydenRankOneUpdate Bk (xNext - xk) (F xNext - F xk)) := by
    intro k
    simp [companion]
  have hgenB : IsGeneratedBroydenRankOneIteration F x0 B0 xB B := by
    -- Package the recursive companion pair as a source-facing standard Broyden run.
    refine
      { x_zero := by
          simpa [xB] using congrArg Prod.fst hcomp_zero
        B_zero := by
          simpa [B] using congrArg Prod.snd hcomp_zero
        step_eq := ?_
        update_eq := ?_ }
    · intro k
      simpa [xB, B] using congrArg Prod.fst (hcomp_succ k)
    · intro k
      simpa [xB, B] using congrArg Prod.snd (hcomp_succ k)
  have hPairB :=
    hmainB x0 B0 hx0 (by simpa [B0] using hB0close) xB B hgenB
  rcases hPairB with ⟨hWellB, hqB⟩
  have hMatch := generatedBroydenCompanion_inverseRelation hgen hWellB
  refine
    ⟨wellDefinedInverse_of_companion hgen hWellB hMatch, ?_⟩
  -- The `Q`-superlinear convergence statement only depends on the iterate sequence.
  have hxEq : xB = x := funext fun k ↦ (hMatch k).1
  simpa [hxEq] using hqB

end Chapter05Theorem5414
