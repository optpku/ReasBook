/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.RCLike.TangentCone
import SunYuanOptimizationTheoryMethods.Chapter12.Assumption_12_6_1
import SunYuanOptimizationTheoryMethods.Chapter12.ConstraintRegularity
import SunYuanOptimizationTheoryMethods.Chapter12.Definition_12_6_extra_1
import SunYuanOptimizationTheoryMethods.Chapter12.EqualityConstrainedProblem
import SunYuanOptimizationTheoryMethods.Chapter12.Lemma_12_6_2

noncomputable section

open Asymptotics Filter

section Chapter12Lemma1263

variable {Point Multiplier : Type*}
variable [NormedAddCommGroup Point] [InnerProductSpace ℝ Point] [CompleteSpace Point]
variable [NormedAddCommGroup Multiplier] [InnerProductSpace ℝ Multiplier]
  [CompleteSpace Multiplier]

-- Domain sampling:
-- * primary domain: Section 12.6 second-order correction subproblems and the quadratic-size
--   estimate for their chosen least-norm minimizers in real inner-product spaces;
-- * sampled owner declarations:
--   `isSqpSubproblemSolution`,
--   `IsSecondOrderCorrectionSubproblemSolution`,
--   `secondOrderCorrectionUniformModelBounds`,
--   and `Asymptotics.IsBigO`;
-- * best owner abstraction: `IsSecondOrderCorrectionSubproblemSolution` is the primitive
--   correction-subproblem owner, while the quadratic correction-size bound should use the
--   canonical asymptotic owner `Asymptotics.IsBigO`;
-- * source/core/bridge triage:
--   - source-facing item here: Lemma 12.6.3, the quadratic correction estimate;
--   - core/canonical owners: `isSqpSubproblemSolution`,
--     `IsSecondOrderCorrectionSubproblemSolution`, and
--     `secondOrderCorrectionUniformModelBounds`;
--   - bridge/view: the asymptotic companion to the direct correction-size estimate is expressed
--     through `Asymptotics.IsBigO`;
-- * primitive data vs derived API: the primitive correction-step hypothesis is that `dHat k`
--   solves the correction subproblem, while the least-norm selection among all such minimizers is
--   extra source-facing data; the asymptotic bound on `‖dHat k‖` is derived API.

section

variable
    (x : ℕ → Point)
    (xStar : Point)
    (g : ℕ → Point)
    (c : Point → Multiplier)
    (A : Point → Multiplier →L[ℝ] Point)
    (B : ℕ → Point →L[ℝ] Point)
    (d dHat : ℕ → Point)

/-- The step from `(12.6.3)`-`(12.6.5)` is a correction-subproblem solution whose norm is
minimal among all correction-subproblem solutions with the same data. -/
abbrev IsLeastNormSecondOrderCorrectionSubproblemSolution
    (gk dk : Point) (Bk : Point →L[ℝ] Point)
    (Ak : Multiplier →L[ℝ] Point) (cNext : Multiplier) (dHatk : Point) : Prop :=
  IsSecondOrderCorrectionSubproblemSolution gk dk Bk Ak cNext dHatk ∧
    ∀ d' : Point,
      IsSecondOrderCorrectionSubproblemSolution gk dk Bk Ak cNext d' →
        ‖dHatk‖ ≤ ‖d'‖

/-- Unfolding `IsLeastNormSecondOrderCorrectionSubproblemSolution` recovers the correction
subproblem solution condition together with the least-norm selection from `(12.6.5)`. -/
theorem isLeastNormSecondOrderCorrectionSubproblemSolution_iff
    (gk dk : Point) (Bk : Point →L[ℝ] Point)
    (Ak : Multiplier →L[ℝ] Point) (cNext : Multiplier) (dHatk : Point) :
    IsLeastNormSecondOrderCorrectionSubproblemSolution gk dk Bk Ak cNext dHatk ↔
      IsSecondOrderCorrectionSubproblemSolution gk dk Bk Ak cNext dHatk ∧
        ∀ d' : Point,
          IsSecondOrderCorrectionSubproblemSolution gk dk Bk Ak cNext d' →
            ‖dHatk‖ ≤ ‖d'‖ :=
  Iff.rfl

/-- Helper for Chapter12 Lemma 12.6.3: symmetrizing `Bk` preserves the scalar quadratic form
`⟪d, Bk d⟫`. -/
lemma inner_apply_symmetrized_eq
    (Bk : Point →L[ℝ] Point) (d : Point) :
    inner ℝ d ((((1 / 2 : ℝ) • (Bk + Bk.adjoint)) : Point →L[ℝ] Point) d) =
      inner ℝ d (Bk d) := by
  have hAdj :
      inner ℝ d (Bk.adjoint d) = inner ℝ d (Bk d) := by
    calc
      inner ℝ d (Bk.adjoint d) = inner ℝ (Bk d) d := by
        simpa using ContinuousLinearMap.adjoint_inner_right Bk d d
      _ = inner ℝ d (Bk d) := by
        rw [real_inner_comm]
  -- Expand the symmetrized operator and merge the two equal quadratic pieces.
  calc
    inner ℝ d ((((1 / 2 : ℝ) • (Bk + Bk.adjoint)) : Point →L[ℝ] Point) d) =
        (1 / 2 : ℝ) * (inner ℝ d (Bk d) + inner ℝ d (Bk.adjoint d)) := by
          rw [smul_apply, inner_smul_right, add_apply, inner_add_right]
    _ = inner ℝ d (Bk d) := by
      rw [hAdj]
      ring

/-- Helper for Chapter12 Lemma 12.6.3: the SQP quadratic objective only depends on the
symmetrized model operator `((1 / 2) • (Bk + Bk†))`. -/
lemma sqpSubproblemObjective_symm_eq
    (gk : Point) (Bk : Point →L[ℝ] Point) (d : Point) :
    sqpSubproblemObjective gk Bk d =
      sqpSubproblemObjective gk (((1 / 2 : ℝ) • (Bk + Bk.adjoint))) d := by
  -- The linear term is unchanged, and the quadratic term is preserved by symmetrization.
  rw [sqpSubproblemObjective_eq, sqpSubproblemObjective_eq, inner_apply_symmetrized_eq]

/-- Helper for Chapter12 Lemma 12.6.3: the shifted correction objective is unchanged after
symmetrizing `Bk`. -/
lemma secondOrderCorrectionObjective_symm_eq
    (gk dk : Point) (Bk : Point →L[ℝ] Point) (dHatk : Point) :
    secondOrderCorrectionObjective gk dk Bk dHatk =
      secondOrderCorrectionObjective
        gk
        dk
        (((1 / 2 : ℝ) • (Bk + Bk.adjoint)))
        dHatk := by
  -- Rewrite the correction objective to the base SQP quadratic model at `dk + dHatk`.
  simpa [secondOrderCorrectionObjective] using
    sqpSubproblemObjective_symm_eq gk Bk (dk + dHatk)

/-- Helper for Chapter12 Lemma 12.6.3: the uniform model-bound hypothesis transfers to the
symmetrized field `k ↦ ((1 / 2) • (B k + (B k)†))`. -/
lemma symmetrizedSecondOrderCorrectionUniformModelBounds
    (x : ℕ → Point)
    (A : Point → Multiplier →L[ℝ] Point)
    (B : ℕ → Point →L[ℝ] Point)
    (hBounds : secondOrderCorrectionUniformModelBounds x A B) :
    secondOrderCorrectionUniformModelBounds
      x
      A
      (fun k ↦ ((1 / 2 : ℝ) • (B k + (B k).adjoint))) := by
  rcases secondOrderCorrectionUniformModelBounds.exists_spec hBounds with
    ⟨mBar, MBar, hmBar_pos, hMBar_pos, hNorm, hCurvature⟩
  refine ⟨mBar, MBar, ?_⟩
  rw [isSecondOrderCorrectionUniformModelBounds_iff]
  refine ⟨hmBar_pos, hMBar_pos, ?_, ?_⟩
  · intro k
    -- The symmetrized operator has no larger norm than the original one.
    calc
      ‖((1 / 2 : ℝ) • (B k + (B k).adjoint) : Point →L[ℝ] Point)‖ =
          |(1 / 2 : ℝ)| * ‖B k + (B k).adjoint‖ := norm_smul _ _
      _ ≤ (1 / 2 : ℝ) * (‖B k‖ + ‖(B k).adjoint‖) := by
        have hAdd : ‖B k + (B k).adjoint‖ ≤ ‖B k‖ + ‖(B k).adjoint‖ := norm_add_le _ _
        nlinarith
      _ = (1 / 2 : ℝ) * (‖B k‖ + ‖B k‖) := by
        simp
      _ = ‖B k‖ := by
        ring
      _ ≤ MBar := hNorm k
  · intro k d hd
    -- The nullspace curvature inequality sees only the symmetric quadratic part.
    simpa using (hCurvature k d hd).trans_eq (inner_apply_symmetrized_eq (B k) d).symm

/-- Helper for Chapter12 Lemma 12.6.3: adding a nullspace direction to an SQP minimizer keeps
the linearized constraints feasible. -/
lemma sqpSolution_feasible_add_nullspace
    {gk : Point} {Bk : Point →L[ℝ] Point}
    {Ak : Multiplier →L[ℝ] Point} {ck : Multiplier} {dk z : Point}
    (hSol : isSqpSubproblemSolution gk Bk Ak ck dk)
    (hz : Ak.adjoint z = 0)
    (t : ℝ) :
    satisfiesSqpLinearizedConstraints Ak ck (dk + t • z) := by
  -- The affine feasible set is stable under nullspace perturbations.
  rw [satisfiesSqpLinearizedConstraints_iff]
  calc
    Ak.adjoint (dk + t • z) = Ak.adjoint dk + t • Ak.adjoint z := by
      simp
    _ = -ck + t • 0 := by
      rw [hSol.feasible, hz]
    _ = -ck := by
      simp

/-- Helper for Chapter12 Lemma 12.6.3: along a feasible nullspace line, the SQP quadratic model
increment splits into a linear residual term and a quadratic curvature term. -/
lemma sqpSubproblemObjective_increment_eq
    (gk : Point) (Bk : Point →L[ℝ] Point) (dk z : Point) (t : ℝ)
    (hB : IsSelfAdjoint Bk) :
    sqpSubproblemObjective gk Bk (dk + t • z) - sqpSubproblemObjective gk Bk dk =
      t * inner ℝ (gk + Bk dk) z +
        (1 / 2 : ℝ) * t ^ (2 : ℕ) * inner ℝ z (Bk z) := by
  have hsymm : inner ℝ (Bk dk) z = inner ℝ dk (Bk z) :=
    hB.isSymmetric dk z
  have hsymm' : inner ℝ z (Bk dk) = inner ℝ dk (Bk z) := by
    rw [real_inner_comm]
    exact hsymm
  -- Expand the quadratic model and merge the two mixed terms using self-adjointness.
  simp [sqpSubproblemObjective_eq, inner_add_left, inner_add_right, real_inner_smul_left,
    inner_smul_right, ContinuousLinearMap.map_add, hsymm, hsymm']
  ring

/-- Helper for Chapter12 Lemma 12.6.3: an SQP minimizer is stationary along every feasible
nullspace line. -/
lemma nullspaceResidual_inner_eq_zero_of_sqpSolution
    {gk : Point} {Bk : Point →L[ℝ] Point}
    {Ak : Multiplier →L[ℝ] Point} {ck : Multiplier} {dk z : Point}
    (hB : IsSelfAdjoint Bk)
    (hSol : isSqpSubproblemSolution gk Bk Ak ck dk)
    (hz : Ak.adjoint z = 0) :
    inner ℝ (gk + Bk dk) z = 0 := by
  set a : ℝ := inner ℝ (gk + Bk dk) z
  set q : ℝ := inner ℝ z (Bk z)
  have hPoly :
      ∀ t : ℝ, 0 ≤ t * a + (1 / 2 : ℝ) * t ^ (2 : ℕ) * q := by
    intro t
    have hFeasible : satisfiesSqpLinearizedConstraints Ak ck (dk + t • z) :=
      sqpSolution_feasible_add_nullspace hSol hz t
    have hMinimal :
        sqpSubproblemObjective gk Bk dk ≤
          sqpSubproblemObjective gk Bk (dk + t • z) :=
      hSol.objective_le (dk + t • z) hFeasible
    have hIncrement :
        sqpSubproblemObjective gk Bk (dk + t • z) - sqpSubproblemObjective gk Bk dk =
          t * a + (1 / 2 : ℝ) * t ^ (2 : ℕ) * q := by
      simpa [a, q] using sqpSubproblemObjective_increment_eq gk Bk dk z t hB
    have hNonneg :
        0 ≤ sqpSubproblemObjective gk Bk (dk + t • z) -
          sqpSubproblemObjective gk Bk dk := by
      linarith
    simpa [hIncrement] using hNonneg
  by_contra ha
  let t : ℝ := -a / (|q| + 1)
  have htSqNonneg : 0 ≤ t ^ (2 : ℕ) := sq_nonneg t
  have hQuadLeAbs :
      t * a + (1 / 2 : ℝ) * t ^ (2 : ℕ) * q ≤
        t * a + (1 / 2 : ℝ) * t ^ (2 : ℕ) * |q| := by
    nlinarith [le_abs_self q, htSqNonneg]
  have hDenPos : 0 < |q| + 1 := by
    positivity
  have hAbsExpr :
      t * a + (1 / 2 : ℝ) * t ^ (2 : ℕ) * |q| =
        -(a ^ (2 : ℕ) * (|q| + 2)) / (2 * (|q| + 1) ^ (2 : ℕ)) := by
    dsimp [t]
    field_simp [hDenPos.ne']
    ring
  have hStrict :
      t * a + (1 / 2 : ℝ) * t ^ (2 : ℕ) * |q| < 0 := by
    rw [hAbsExpr]
    have haSqPos : 0 < a ^ (2 : ℕ) := by
      nlinarith [sq_pos_of_ne_zero ha]
    have hNumPos : 0 < a ^ (2 : ℕ) * (|q| + 2) := by
      positivity
    have hDivPos : 0 <
        (a ^ (2 : ℕ) * (|q| + 2)) / (2 * (|q| + 1) ^ (2 : ℕ)) := by
      positivity
    have hRewrite :
        -(a ^ (2 : ℕ) * (|q| + 2)) / (2 * (|q| + 1) ^ (2 : ℕ)) =
            -((a ^ (2 : ℕ) * (|q| + 2)) / (2 * (|q| + 1) ^ (2 : ℕ))) := by
      ring
    rw [hRewrite]
    nlinarith
  exact (not_lt_of_ge (hPoly t)) (lt_of_le_of_lt hQuadLeAbs hStrict)

/-- Helper for Chapter12 Lemma 12.6.3: adding a nullspace direction to a correction-subproblem
solution keeps the correction feasibility equation valid. -/
lemma secondOrderCorrectionSolution_feasible_add_nullspace
    {gk dk : Point} {Bk : Point →L[ℝ] Point}
    {Ak : Multiplier →L[ℝ] Point} {cNext : Multiplier} {dHatk z : Point}
    (hSol : IsSecondOrderCorrectionSubproblemSolution gk dk Bk Ak cNext dHatk)
    (hz : Ak.adjoint z = 0)
    (t : ℝ) :
    satisfiesSqpLinearizedConstraints Ak cNext (dHatk + t • z) := by
  -- The correction feasibility equation is affine in the correction variable.
  rw [satisfiesSqpLinearizedConstraints_iff]
  calc
    Ak.adjoint (dHatk + t • z) = Ak.adjoint dHatk + t • Ak.adjoint z := by
      simp
    _ = -cNext + t • 0 := by
      rw [hSol.feasible, hz]
    _ = -cNext := by
      simp

/-- Helper for Chapter12 Lemma 12.6.3: along a feasible nullspace line, the correction objective
has the same linear-plus-quadratic increment formula as the base SQP model at `dk + dHatk`. -/
lemma secondOrderCorrectionObjective_increment_eq
    (gk dk : Point) (Bk : Point →L[ℝ] Point) (dHatk z : Point) (t : ℝ)
    (hB : IsSelfAdjoint Bk) :
    secondOrderCorrectionObjective gk dk Bk (dHatk + t • z) -
        secondOrderCorrectionObjective gk dk Bk dHatk =
      t * inner ℝ (gk + Bk (dk + dHatk)) z +
        (1 / 2 : ℝ) * t ^ (2 : ℕ) * inner ℝ z (Bk z) := by
  -- Normalize the correction objective to the SQP objective at `dk + dHatk`.
  simpa [secondOrderCorrectionObjective, add_assoc, add_left_comm, add_comm] using
    sqpSubproblemObjective_increment_eq gk Bk (dk + dHatk) z t hB

/-- Helper for Chapter12 Lemma 12.6.3: a correction-step minimizer is stationary along every
feasible nullspace line of the correction constraints. -/
lemma nullspaceCorrectionResidual_inner_eq_zero_of_solution
    {gk dk : Point} {Bk : Point →L[ℝ] Point}
    {Ak : Multiplier →L[ℝ] Point} {cNext : Multiplier} {dHatk z : Point}
    (hB : IsSelfAdjoint Bk)
    (hSol : IsSecondOrderCorrectionSubproblemSolution gk dk Bk Ak cNext dHatk)
    (hz : Ak.adjoint z = 0) :
    inner ℝ (gk + Bk (dk + dHatk)) z = 0 := by
  set a : ℝ := inner ℝ (gk + Bk (dk + dHatk)) z
  set q : ℝ := inner ℝ z (Bk z)
  have hPoly :
      ∀ t : ℝ, 0 ≤ t * a + (1 / 2 : ℝ) * t ^ (2 : ℕ) * q := by
    intro t
    have hFeasible :
        satisfiesSqpLinearizedConstraints Ak cNext (dHatk + t • z) :=
      secondOrderCorrectionSolution_feasible_add_nullspace hSol hz t
    have hMinimal :
        secondOrderCorrectionObjective gk dk Bk dHatk ≤
          secondOrderCorrectionObjective gk dk Bk (dHatk + t • z) :=
      hSol.objective_le (dHatk + t • z) hFeasible
    have hIncrement :
        secondOrderCorrectionObjective gk dk Bk (dHatk + t • z) -
            secondOrderCorrectionObjective gk dk Bk dHatk =
          t * a + (1 / 2 : ℝ) * t ^ (2 : ℕ) * q := by
      simpa [a, q] using
        secondOrderCorrectionObjective_increment_eq gk dk Bk dHatk z t hB
    have hNonneg :
        0 ≤ secondOrderCorrectionObjective gk dk Bk (dHatk + t • z) -
          secondOrderCorrectionObjective gk dk Bk dHatk := by
      linarith
    simpa [hIncrement] using hNonneg
  by_contra ha
  let t : ℝ := -a / (|q| + 1)
  have htSqNonneg : 0 ≤ t ^ (2 : ℕ) := sq_nonneg t
  have hQuadLeAbs :
      t * a + (1 / 2 : ℝ) * t ^ (2 : ℕ) * q ≤
        t * a + (1 / 2 : ℝ) * t ^ (2 : ℕ) * |q| := by
    nlinarith [le_abs_self q, htSqNonneg]
  have hDenPos : 0 < |q| + 1 := by
    positivity
  have hAbsExpr :
      t * a + (1 / 2 : ℝ) * t ^ (2 : ℕ) * |q| =
        -(a ^ (2 : ℕ) * (|q| + 2)) / (2 * (|q| + 1) ^ (2 : ℕ)) := by
    dsimp [t]
    field_simp [hDenPos.ne']
    ring
  have hStrict :
      t * a + (1 / 2 : ℝ) * t ^ (2 : ℕ) * |q| < 0 := by
    rw [hAbsExpr]
    have haSqPos : 0 < a ^ (2 : ℕ) := by
      nlinarith [sq_pos_of_ne_zero ha]
    have hNumPos : 0 < a ^ (2 : ℕ) * (|q| + 2) := by
      positivity
    have hDivPos : 0 <
        (a ^ (2 : ℕ) * (|q| + 2)) / (2 * (|q| + 1) ^ (2 : ℕ)) := by
      positivity
    have hRewrite :
        -(a ^ (2 : ℕ) * (|q| + 2)) / (2 * (|q| + 1) ^ (2 : ℕ)) =
            -((a ^ (2 : ℕ) * (|q| + 2)) / (2 * (|q| + 1) ^ (2 : ℕ))) := by
      ring
    rw [hRewrite]
    nlinarith
  exact (not_lt_of_ge (hPoly t)) (lt_of_le_of_lt hQuadLeAbs hStrict)

/-- Helper for Chapter12 Lemma 12.6.3: for the self-adjoint symmetrized model, the projected
correction term `P_k (Bk dHatk)` vanishes once the base and correction steps solve their
respective subproblems. -/
lemma projectedSymmetrizedCorrection_eq_zero_of_solution_pair
    {gk dk dHatk : Point}
    {Bk : Point →L[ℝ] Point}
    {Ak : Multiplier →L[ℝ] Point}
    {ck cNext : Multiplier}
    (hB : IsSelfAdjoint Bk)
    (hBase : isSqpSubproblemSolution gk Bk Ak ck dk)
    (hCorrection : IsSecondOrderCorrectionSubproblemSolution gk dk Bk Ak cNext dHatk) :
    ((Ak.adjoint.ker).starProjection (Bk dHatk)) = 0 := by
  let K : Submodule ℝ Point := Ak.adjoint.ker
  let z : Point := K.starProjection (Bk dHatk)
  have hz : Ak.adjoint z = 0 := by
    change Ak.adjoint (K.starProjection (Bk dHatk)) = 0
    exact LinearMap.mem_ker.mp (K.starProjection_apply_mem (Bk dHatk))
  have hBaseZero :
      inner ℝ (gk + Bk dk) z = 0 :=
    nullspaceResidual_inner_eq_zero_of_sqpSolution hB hBase hz
  have hCorrectionZero :
      inner ℝ (gk + Bk (dk + dHatk)) z = 0 :=
    nullspaceCorrectionResidual_inner_eq_zero_of_solution hB hCorrection hz
  have hExpand :
      inner ℝ (gk + Bk (dk + dHatk)) z =
        inner ℝ (gk + Bk dk) z + inner ℝ (Bk dHatk) z := by
    simp [ContinuousLinearMap.map_add, inner_add_left, add_assoc]
  have hInnerZero : inner ℝ (Bk dHatk) z = 0 := by
    linarith [hBaseZero, hCorrectionZero]
  have hzMem : z ∈ K := by
    change K.starProjection (Bk dHatk) ∈ K
    exact K.starProjection_apply_mem (Bk dHatk)
  have hzProj : K.starProjection z = z :=
    K.starProjection_eq_self_iff.mpr hzMem
  have hProjInner :
      inner ℝ z z = inner ℝ (Bk dHatk) z := by
    calc
      inner ℝ z z = inner ℝ (K.starProjection (Bk dHatk)) z := by
        simp [z]
      _ = inner ℝ (Bk dHatk) (K.starProjection z) := by
        simpa using K.inner_starProjection_left_eq_right (Bk dHatk) z
      _ = inner ℝ (Bk dHatk) z := by
        simp [hzProj]
  have hzNormSq : ‖z‖ ^ (2 : ℕ) = 0 := by
    calc
      ‖z‖ ^ (2 : ℕ) = inner ℝ z z := by
        rw [real_inner_self_eq_norm_sq]
      _ = inner ℝ (Bk dHatk) z := hProjInner
      _ = 0 := hInnerZero
  have hzNorm : ‖z‖ = 0 := by
    nlinarith
  change z = 0
  exact norm_eq_zero.mp hzNorm

/-- Helper for Chapter12 Lemma 12.6.3: an SQP solution remains a solution after replacing the
model operator by its symmetrization, because the feasible set is unchanged and the quadratic
objective has the same value on every direction. -/
lemma sqpSubproblemSolution_symmetrized
    {gk dk : Point} {Bk : Point →L[ℝ] Point}
    {Ak : Multiplier →L[ℝ] Point} {ck : Multiplier}
    (hSol : isSqpSubproblemSolution gk Bk Ak ck dk) :
    isSqpSubproblemSolution
      gk
      (((1 / 2 : ℝ) • (Bk + Bk.adjoint)))
      Ak
      ck
      dk := by
  rw [isSqpSubproblemSolution_iff] at hSol ⊢
  constructor
  · -- Symmetrization does not change the linearized feasibility equation.
    exact hSol.1
  · intro d' hd'
    -- Transport the minimizing inequality through the pointwise objective identity.
    calc
      sqpSubproblemObjective gk (((1 / 2 : ℝ) • (Bk + Bk.adjoint))) dk
          = sqpSubproblemObjective gk Bk dk := by
            symm
            exact sqpSubproblemObjective_symm_eq gk Bk dk
      _ ≤ sqpSubproblemObjective gk Bk d' := hSol.2 d' hd'
      _ = sqpSubproblemObjective gk (((1 / 2 : ℝ) • (Bk + Bk.adjoint))) d' := by
            exact sqpSubproblemObjective_symm_eq gk Bk d'

/-- Helper for Chapter12 Lemma 12.6.3: a correction-subproblem solution also solves the
symmetrized correction problem, because the correction feasibility equation is unchanged and the
shifted quadratic objective is invariant under symmetrization. -/
lemma secondOrderCorrectionSolution_symmetrized
    {gk dk dHatk : Point} {Bk : Point →L[ℝ] Point}
    {Ak : Multiplier →L[ℝ] Point} {cNext : Multiplier}
    (hSol : IsSecondOrderCorrectionSubproblemSolution gk dk Bk Ak cNext dHatk) :
    IsSecondOrderCorrectionSubproblemSolution
      gk
      dk
      (((1 / 2 : ℝ) • (Bk + Bk.adjoint)))
      Ak
      cNext
      dHatk := by
  rw [isSecondOrderCorrectionSubproblemSolution_iff] at hSol ⊢
  constructor
  · -- Symmetrization leaves the correction feasibility equation unchanged.
    exact hSol.1
  · intro d' hd'
    -- Transport the minimizing inequality through the shifted objective identity.
    calc
      secondOrderCorrectionObjective gk dk (((1 / 2 : ℝ) • (Bk + Bk.adjoint))) dHatk
          = secondOrderCorrectionObjective gk dk Bk dHatk := by
            symm
            exact secondOrderCorrectionObjective_symm_eq gk dk Bk dHatk
      _ ≤ secondOrderCorrectionObjective gk dk Bk d' := hSol.2 d' hd'
      _ = secondOrderCorrectionObjective gk dk (((1 / 2 : ℝ) • (Bk + Bk.adjoint))) d' := by
            exact secondOrderCorrectionObjective_symm_eq gk dk Bk d'

/-- Helper for Chapter12 Lemma 12.6.3: if the base SQP step is zero, then the zero vector is a
correction-subproblem minimizer as well, so the least-norm correction step must vanish. -/
lemma correction_eq_zero_of_baseStepNorm_eq_zero
    (k : ℕ)
    (hBase :
      isSqpSubproblemSolution (g k) (B k) (A (x k)) (c (x k)) (d k))
    (hCorrection :
      IsLeastNormSecondOrderCorrectionSubproblemSolution
        (g k) (d k) (B k) (A (x k)) (c (x k + d k)) (dHat k))
    (hdk0 : ‖d k‖ = 0) :
    dHat k = 0 := by
  have hdk : d k = 0 := norm_eq_zero.mp hdk0
  have hBaseZero :
      isSqpSubproblemSolution (g k) (B k) (A (x k)) (c (x k)) 0 := by
    -- Replace the base step by `0` once its norm vanishes.
    simpa [hdk] using hBase
  have hBaseFeasibleZero :
      satisfiesSqpLinearizedConstraints (A (x k)) (c (x k)) 0 :=
    hBaseZero.feasible
  rw [satisfiesSqpLinearizedConstraints_iff] at hBaseFeasibleZero
  have hcZero : c (x k) = 0 := by
    -- The zero base step forces the current constraint residual itself to vanish.
    have hNeg : -c (x k) = 0 := by
      simpa using hBaseFeasibleZero.symm
    exact neg_eq_zero.mp hNeg
  have hZeroCorrection :
      IsSecondOrderCorrectionSubproblemSolution
        (g k) (d k) (B k) (A (x k)) (c (x k + d k)) 0 := by
    rw [isSecondOrderCorrectionSubproblemSolution_iff]
    constructor
    · -- When `d k = 0`, the zero vector satisfies the correction feasibility equation too.
      rw [satisfiesSqpLinearizedConstraints_iff]
      simp [hdk, hcZero]
    · intro d' hd'
      have hd'Base :
          satisfiesSqpLinearizedConstraints (A (x k)) (c (x k)) d' := by
        -- The correction-feasible set collapses to the same affine space as the base one.
        rw [satisfiesSqpLinearizedConstraints_iff] at hd' ⊢
        simpa [hdk, hcZero] using hd'
      -- The base SQP minimizer at `d k = 0` is therefore also a correction minimizer.
      simpa [secondOrderCorrectionObjective, hdk] using hBaseZero.objective_le d' hd'Base
  have hdHatNormLe : ‖dHat k‖ ≤ 0 := by
    -- Least-norm selection against the zero correction minimizer forces `‖dHat k‖ = 0`.
    simpa using hCorrection.2 0 hZeroCorrection
  have hdHatNormEq : ‖dHat k‖ = 0 := le_antisymm hdHatNormLe (norm_nonneg _)
  exact norm_eq_zero.mp hdHatNormEq

/-- Under the explicit quadratic next-constraint residual hypothesis used by the current
Chapter 12 bridge development, the least-norm second-order correction step satisfies the
quadratic estimate `‖dHat k‖ ≤ etaBar * ‖d k‖^2`. This is a stronger bridge theorem than the
source-facing Lemma `12.6.3`. -/
theorem exists_norm_secondOrderCorrection_le_mul_sq_norm_of_residualQuadratic
    [FiniteDimensional ℝ Point]
    [FiniteDimensional ℝ Multiplier]
    (hConverge : secondOrderCorrectionIteratesConverge x xStar)
    (hAcont : ContinuousAt A xStar)
    (hFullColumnRank : secondOrderCorrectionJacobianHasFullColumnRankAt A xStar)
    (hUniformBounds : secondOrderCorrectionUniformModelBounds x A B)
    (hResidualQuadratic :
      IsBigO atTop (fun k ↦ ‖c (x k + d k)‖) (fun k ↦ ‖d k‖ ^ (2 : ℕ)))
    (hBaseStep :
      ∀ k : ℕ,
        isSqpSubproblemSolution (g k) (B k) (A (x k)) (c (x k)) (d k))
    (hCorrectionStep :
      ∀ k : ℕ,
        IsLeastNormSecondOrderCorrectionSubproblemSolution
          (g k) (d k) (B k) (A (x k)) (c (x k + d k)) (dHat k)) :
    ∃ etaBar : ℝ,
      0 < etaBar ∧
        ∀ k : ℕ, ‖dHat k‖ ≤ etaBar * ‖d k‖ ^ (2 : ℕ) := by
  -- Route correction: transport the base and correction solutions explicitly to the symmetrized
  -- model, extract the tail bound there, and globalize it with a finite-prefix ratio sum.
  let Bs : ℕ → Point →L[ℝ] Point := fun k ↦ ((1 / 2 : ℝ) • (B k + (B k).adjoint))
  have hBsBounds :
      secondOrderCorrectionUniformModelBounds x A Bs :=
    symmetrizedSecondOrderCorrectionUniformModelBounds x A B hUniformBounds
  rcases exists_eventually_uniform_lowerBound_stackedSecondOrderCorrectionResidual
      x xStar A Bs hConverge hAcont hFullColumnRank hBsBounds with
    ⟨η, hη_pos, Kη, hLowerBound⟩
  let ⟨cResidual, hcResidual⟩ := hResidualQuadratic.bound
  let CResidual : ℝ := max cResidual 0
  have hCResidual_nonneg : 0 ≤ CResidual := by
    dsimp [CResidual]
    exact le_max_right cResidual 0
  have hResidualBound :
      ∀ᶠ k in atTop, ‖c (x k + d k)‖ ≤ CResidual * ‖d k‖ ^ (2 : ℕ) := by
    -- Normalize the Big-O witness to a nonnegative scalar before combining it with the lower
    -- bound from Lemma 12.6.2.
    filter_upwards [hcResidual] with k hk
    have hk' :
        ‖c (x k + d k)‖ ≤ cResidual * ‖d k‖ ^ (2 : ℕ) := by
      have hPowNonneg : 0 ≤ ‖d k‖ ^ (2 : ℕ) := by positivity
      simpa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), abs_of_nonneg hPowNonneg] using hk
    exact hk'.trans <| by
      gcongr
      exact le_max_left cResidual 0
  obtain ⟨Kc, hKc⟩ := Filter.eventually_atTop.mp hResidualBound
  let KTail : ℕ := max Kη Kc
  let ηTail : ℝ := CResidual / η
  have hηTail_nonneg : 0 ≤ ηTail := by
    dsimp [ηTail]
    positivity
  have hTailBound :
      ∀ ⦃k : ℕ⦄, KTail ≤ k → ‖dHat k‖ ≤ ηTail * ‖d k‖ ^ (2 : ℕ) := by
    intro k hk
    have hkη : Kη ≤ k := le_trans (le_max_left _ _) hk
    have hkC : Kc ≤ k := le_trans (le_max_right _ _) hk
    have hBaseSymm :
        isSqpSubproblemSolution
          (g k)
          (Bs k)
          (A (x k))
          (c (x k))
          (d k) :=
      sqpSubproblemSolution_symmetrized (hBaseStep k)
    have hCorrectionSymm :
        IsSecondOrderCorrectionSubproblemSolution
          (g k)
          (d k)
          (Bs k)
          (A (x k))
          (c (x k + d k))
          (dHat k) :=
      secondOrderCorrectionSolution_symmetrized (hCorrectionStep k).1
    have hBsSelfAdjoint : IsSelfAdjoint (Bs k) := by
      -- The averaged operator `((1/2) • (B + B†))` is self-adjoint by construction.
      change (Bs k).adjoint = Bs k
      ext z
      simp [Bs, add_comm]
    have hProjectedZero :
        (((A (x k)).adjoint.ker).starProjection (Bs k (dHat k))) = 0 :=
      projectedSymmetrizedCorrection_eq_zero_of_solution_pair
        hBsSelfAdjoint hBaseSymm hCorrectionSymm
    have hCorrectionFeasible :
        satisfiesSqpLinearizedConstraints
          (A (x k))
          (c (x k + d k))
          (dHat k) :=
      (hCorrectionStep k).1.feasible
    rw [satisfiesSqpLinearizedConstraints_iff] at hCorrectionFeasible
    have hStackEq :
        WithLp.toLp 2
            ((((A (x k)).adjoint.ker).starProjection (Bs k (dHat k)),
              (A (x k)).adjoint (dHat k))) =
          WithLp.toLp 2 ((0 : Point), -c (x k + d k)) := by
      -- The first coordinate vanishes by the projected-zero lemma, and the second coordinate is
      -- exactly the correction feasibility equation.
      simp [hProjectedZero, hCorrectionFeasible]
    have hStackNorm :
        ‖WithLp.toLp 2
            ((((A (x k)).adjoint.ker).starProjection (Bs k (dHat k)),
              (A (x k)).adjoint (dHat k)))‖ =
          ‖c (x k + d k)‖ := by
      rw [hStackEq, WithLp.norm_toLp_snd 2 Point Multiplier, norm_neg]
    have hScaled :
        η * ‖dHat k‖ ≤ CResidual * ‖d k‖ ^ (2 : ℕ) := by
      -- Lemma 12.6.2 controls the symmetrized stacked residual from below, and the quadratic
      -- next-constraint hypothesis controls its surviving second coordinate from above.
      calc
        η * ‖dHat k‖ ≤
            ‖WithLp.toLp 2
                ((((A (x k)).adjoint.ker).starProjection (Bs k (dHat k)),
                  (A (x k)).adjoint (dHat k)))‖ := hLowerBound hkη (dHat k)
        _ = ‖c (x k + d k)‖ := hStackNorm
        _ ≤ CResidual * ‖d k‖ ^ (2 : ℕ) := hKc k hkC
    have hScaledTail :
        η * ‖dHat k‖ ≤ η * (ηTail * ‖d k‖ ^ (2 : ℕ)) := by
      -- Rewrite the right-hand side through `ηTail = CResidual / η` once, then compare.
      calc
        η * ‖dHat k‖ ≤ CResidual * ‖d k‖ ^ (2 : ℕ) := hScaled
        _ = η * (ηTail * ‖d k‖ ^ (2 : ℕ)) := by
          dsimp [ηTail]
          field_simp [hη_pos.ne']
    exact le_of_mul_le_mul_left (by simpa [mul_assoc] using hScaledTail) hη_pos
  let prefixRatio : ℕ → ℝ := fun k ↦
    if h : ‖d k‖ = 0 then 0 else ‖dHat k‖ / ‖d k‖ ^ (2 : ℕ)
  let prefixSum : ℝ := Finset.sum (Finset.range KTail) fun i ↦ prefixRatio i
  have hPrefixRatio_nonneg : ∀ k : ℕ, 0 ≤ prefixRatio k := by
    intro k
    by_cases hk0 : ‖d k‖ = 0
    · simp [prefixRatio, hk0]
    · simp only [prefixRatio, hk0, ↓reduceDIte]
      exact div_nonneg (norm_nonneg _) (pow_nonneg (norm_nonneg _) _)
  have hPrefixSum_nonneg : 0 ≤ prefixSum := by
    dsimp [prefixSum]
    exact Finset.sum_nonneg fun i _ ↦ hPrefixRatio_nonneg i
  let etaBar : ℝ := ηTail + prefixSum + 1
  have hEtaBar_pos : 0 < etaBar := by
    dsimp [etaBar]
    positivity
  have hEtaTail_le_etaBar : ηTail ≤ etaBar := by
    dsimp [etaBar]
    linarith
  have hPrefixSum_le_etaBar : prefixSum ≤ etaBar := by
    dsimp [etaBar]
    linarith
  refine ⟨etaBar, hEtaBar_pos, ?_⟩
  intro k
  by_cases hkTail : KTail ≤ k
  · -- On the tail, the symmetrized residual estimate already gives the desired quadratic bound.
    calc
      ‖dHat k‖ ≤ ηTail * ‖d k‖ ^ (2 : ℕ) := hTailBound hkTail
      _ ≤ etaBar * ‖d k‖ ^ (2 : ℕ) := by
            gcongr
  · have hkPrefix : k < KTail := Nat.lt_of_not_ge hkTail
    by_cases hdk0 : ‖d k‖ = 0
    · -- If the denominator vanishes on the finite prefix, the correction itself vanishes.
      have hdHatZero : dHat k = 0 :=
        correction_eq_zero_of_baseStepNorm_eq_zero
          x g c A B d dHat k (hBaseStep k) (hCorrectionStep k) hdk0
      simp [etaBar, hdHatZero, hdk0]
    · have hkMem : k ∈ Finset.range KTail := Finset.mem_range.mpr hkPrefix
      have hRatioLe :
          prefixRatio k ≤ prefixSum := by
        -- Each nonnegative prefix ratio is bounded by the finite sum of all prefix ratios.
        dsimp [prefixSum]
        exact Finset.single_le_sum (fun i _ ↦ hPrefixRatio_nonneg i) hkMem
      have hDenPos : 0 < ‖d k‖ ^ (2 : ℕ) := by
        have hNormPos : 0 < ‖d k‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hdk0)
        positivity
      have hPrefixBound :
          ‖dHat k‖ ≤ prefixSum * ‖d k‖ ^ (2 : ℕ) := by
        -- Clear the positive denominator in the stored prefix ratio.
        have hDiv :
            ‖dHat k‖ / ‖d k‖ ^ (2 : ℕ) ≤ prefixSum := by
          simpa [prefixRatio, hdk0] using hRatioLe
        exact (div_le_iff₀ hDenPos).mp hDiv
      calc
        ‖dHat k‖ ≤ prefixSum * ‖d k‖ ^ (2 : ℕ) := hPrefixBound
        _ ≤ etaBar * ‖d k‖ ^ (2 : ℕ) := by
              gcongr

section CanonicalProblem

variable {n m : ℕ}

/-- Helper for Chapter12 Lemma 12.6.3: each scalar constraint coordinate is `C³` at `xStar`
once the bundled constraint vector is `C³` on a neighborhood of `xStar`. -/
private lemma constraintContDiffAt_of_constraintVectorContDiffOnNhds
    (problem : EqualityConstrainedProblem n m)
    (xStar : LagrangeNewtonPoint n)
    (hConstraintContDiffOn : constraintVectorContDiffOnNhds problem xStar)
    (i : Fin m) :
    ContDiffAt ℝ 3 (problem.constraint i) xStar := by
  -- Shrink the neighborhood `C³` witness to a metric ball centered at `xStar`.
  rcases hConstraintContDiffOn with ⟨s, hsNhd, hsC3⟩
  rcases Metric.mem_nhds_iff.mp hsNhd with ⟨r, hr, hball⟩
  have hBallC3 :
      ContDiffOn ℝ 3 problem.constraintVector (Metric.ball xStar r) := hsC3.mono hball
  have hVectorContDiffAt :
      ContDiffAt ℝ 3 problem.constraintVector xStar :=
    hBallC3.contDiffAt (Metric.ball_mem_nhds xStar hr)
  -- Project the bundled vector-valued regularity to the `i`-th scalar coordinate.
  change
    ContDiffAt ℝ 3 ((fun v : LagrangeNewtonMultiplier m ↦ v.ofLp i) ∘ problem.constraintVector)
      xStar
  have hApply :
      ContDiffAt ℝ 3 (fun v : LagrangeNewtonMultiplier m ↦ v i) (problem.constraintVector xStar) :=
    by
      simpa using
        (contDiffAt_piLp_apply (2 : ENNReal) :
          ContDiffAt ℝ 3
            (fun v : LagrangeNewtonMultiplier m ↦ v i)
            (problem.constraintVector xStar))
  simpa [Function.comp, EqualityConstrainedProblem.constraintVector] using
    (hApply.comp xStar hVectorContDiffAt)

/-- Helper for Chapter12 Lemma 12.6.3: a neighborhood-`C³` witness for `problem.constraintVector`
shrinks to a positive closed ball around `xStar`. -/
private lemma constraintVectorContDiffOn_closedBall_near_xStar
    (problem : EqualityConstrainedProblem n m)
    (xStar : LagrangeNewtonPoint n)
    (hConstraintContDiffOn : constraintVectorContDiffOnNhds problem xStar) :
    ∃ ρ > 0, ContDiffOn ℝ 3 problem.constraintVector (Metric.closedBall xStar ρ) := by
  rcases hConstraintContDiffOn with ⟨s, hsNhd, hsC3⟩
  rcases Metric.mem_nhds_iff.mp hsNhd with ⟨r, hr, hball⟩
  refine ⟨r / 2, by positivity, ?_⟩
  -- Shrink the original neighborhood witness to a closed ball still lying inside the source ball.
  refine hsC3.mono ?_
  intro y hy
  exact hball <| Metric.closedBall_subset_ball (by linarith) hy

/-- The canonical equality-constraint Jacobian field of `problem`, packaged as continuous linear
maps so it can feed the Chapter 12 second-order correction owners. -/
abbrev equalityConstrainedProblemConstraintGradientMap
    (problem : EqualityConstrainedProblem n m) :
    LagrangeNewtonPoint n → LagrangeNewtonMultiplier m →L[ℝ] LagrangeNewtonPoint n :=
  fun x ↦
    let matrixToCLM :
        Matrix (Fin n) (Fin m) ℝ ≃ₗ[ℝ]
          (LagrangeNewtonMultiplier m →L[ℝ] LagrangeNewtonPoint n) :=
      ((Matrix.toEuclideanLin :
          Matrix (Fin n) (Fin m) ℝ ≃ₗ[ℝ]
            (LagrangeNewtonMultiplier m →ₗ[ℝ] LagrangeNewtonPoint n))).trans
        LinearMap.toContinuousLinearMap
    matrixToCLM (problem.constraintGradientMatrix x)

/-- Helper for Chapter12 Lemma 12.6.3: the packaged Jacobian field
`equalityConstrainedProblemConstraintGradientMap problem` is continuous at `xStar` once the
constraint vector is `C³` on a neighborhood of `xStar`. -/
lemma
    EqualityConstrainedProblem.constraintGradientMap_continuousAt_of_constraintVectorContDiffOnNhds
    (problem : EqualityConstrainedProblem n m)
    (xStar : LagrangeNewtonPoint n)
    (hConstraintContDiffOn : constraintVectorContDiffOnNhds problem xStar) :
    ContinuousAt (equalityConstrainedProblemConstraintGradientMap problem) xStar := by
  let matrixToCLM :
      Matrix (Fin n) (Fin m) ℝ →ₗ[ℝ]
        (LagrangeNewtonMultiplier m →L[ℝ] LagrangeNewtonPoint n) :=
    ((Matrix.toEuclideanLin :
        Matrix (Fin n) (Fin m) ℝ ≃ₗ[ℝ]
          (LagrangeNewtonMultiplier m →ₗ[ℝ] LagrangeNewtonPoint n))).trans
      LinearMap.toContinuousLinearMap
  have hMatrixCont :
      ContinuousAt problem.constraintGradientMatrix xStar := by
    -- Prove continuity of the Jacobian matrix field entrywise from the scalar `C³` hypotheses.
    refine continuousAt_pi.2 fun row ↦ ?_
    refine continuousAt_pi.2 fun col ↦ ?_
    have hConstraintContDiffAt :
        ContDiffAt ℝ 3 (problem.constraint col) xStar :=
      constraintContDiffAt_of_constraintVectorContDiffOnNhds
        problem xStar hConstraintContDiffOn col
    have hGradientContinuousAt :
        ContinuousAt (gradient (problem.constraint col)) xStar := by
      have hGradientContDiffAt :
          ContDiffAt ℝ 2 (gradient (problem.constraint col)) xStar := by
        -- Differentiate the scalar constraint once, then transport the derivative through the
        -- Riesz map that defines the Euclidean gradient.
        change
          ContDiffAt ℝ 2
            (((InnerProductSpace.toDual ℝ (LagrangeNewtonPoint n)).symm) ∘
              fderiv ℝ (problem.constraint col))
            xStar
        exact
          (LinearIsometryEquiv.contDiff
            ((InnerProductSpace.toDual ℝ (LagrangeNewtonPoint n)).symm)).contDiffAt.comp xStar
            hConstraintContDiffAt.fderiv_right_succ
      exact hGradientContDiffAt.continuousAt
    have hCoordinateContinuousAt :
        ContinuousAt
          (fun x : LagrangeNewtonPoint n ↦ (gradient (problem.constraint col) x) row) xStar :=
      (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) row).continuousAt.comp hGradientContinuousAt
    simpa [EqualityConstrainedProblem.constraintGradientMatrix_apply] using hCoordinateContinuousAt
  have hMatrixToCLMCont : Continuous matrixToCLM :=
    matrixToCLM.continuous_of_finiteDimensional
  -- Repackage matrix continuity through `Matrix.toEuclideanLin` and `toContinuousLinearMap`.
  change ContinuousAt (matrixToCLM ∘ problem.constraintGradientMatrix) xStar
  simpa [equalityConstrainedProblemConstraintGradientMap, matrixToCLM, Function.comp] using
    hMatrixToCLMCont.continuousAt.comp hMatrixCont

/-- Helper for Chapter12 Lemma 12.6.3: a point in the half-radius closed ball lies in the
interior of the original closed ball, so the latter is a genuine neighborhood of that point. -/
private lemma closedBall_mem_nhds_of_mem_halfClosedBall
    {xStar z : LagrangeNewtonPoint n}
    {ρ : ℝ}
    (hρ_pos : 0 < ρ)
    (hz : z ∈ Metric.closedBall xStar (ρ / 2)) :
    Metric.closedBall xStar ρ ∈ nhds z := by
  rw [Metric.mem_nhds_iff]
  refine ⟨ρ / 2, by positivity, ?_⟩
  intro w hw
  rw [Metric.mem_ball] at hw
  rw [Metric.mem_closedBall] at hz ⊢
  have hlt : dist w xStar < ρ := by
    calc
      dist w xStar ≤ dist w z + dist z xStar := dist_triangle _ _ _
      _ < ρ / 2 + ρ / 2 := by linarith
      _ = ρ := by ring
  exact hlt.le

/-- Helper for Chapter12 Lemma 12.6.3: `C^3` regularity of the bundled constraint vector on a
closed ball gives pointwise `C^3` regularity of each scalar constraint on the half-radius ball. -/
private lemma constraintContDiffAt_of_constraintVectorContDiffOn_halfClosedBall
    (problem : EqualityConstrainedProblem n m)
    {xStar z : LagrangeNewtonPoint n}
    {ρ : ℝ}
    (hρ_pos : 0 < ρ)
    (hConstraintContDiffOn :
      ContDiffOn ℝ 3 problem.constraintVector (Metric.closedBall xStar ρ))
    (hz : z ∈ Metric.closedBall xStar (ρ / 2))
    (i : Fin m) :
    ContDiffAt ℝ 3 (problem.constraint i) z := by
  have hVectorContDiffAt :
      ContDiffAt ℝ 3 problem.constraintVector z :=
    hConstraintContDiffOn.contDiffAt
      (closedBall_mem_nhds_of_mem_halfClosedBall hρ_pos hz)
  -- Project the bundled vector-valued regularity to the `i`-th scalar coordinate at `z`.
  change
    ContDiffAt ℝ 3 ((fun v : LagrangeNewtonMultiplier m ↦ v.ofLp i) ∘ problem.constraintVector) z
  have hApply :
      ContDiffAt ℝ 3 (fun v : LagrangeNewtonMultiplier m ↦ v i) (problem.constraintVector z) := by
    simpa using
      (contDiffAt_piLp_apply (2 : ENNReal) :
        ContDiffAt ℝ 3
          (fun v : LagrangeNewtonMultiplier m ↦ v i)
          (problem.constraintVector z))
  simpa [Function.comp, EqualityConstrainedProblem.constraintVector] using
    (hApply.comp z hVectorContDiffAt)

/-- Helper for Chapter12 Lemma 12.6.3: pointwise `C²` regularity identifies the Fréchet
derivative of the bundled constraint vector with the packaged Jacobian adjoint. -/
private lemma constraintVector_hasFDerivAt_constraintGradientAdjointAt
    (problem : EqualityConstrainedProblem n m)
    (x : LagrangeNewtonPoint n)
    (hConstraintContDiffAt : ∀ i : Fin m, ContDiffAt ℝ 2 (problem.constraint i) x) :
    HasFDerivAt
      problem.constraintVector
      (((equalityConstrainedProblemConstraintGradientMap problem) x).adjoint)
      x := by
  let coordDeriv : LagrangeNewtonPoint n →L[ℝ] (Fin m → ℝ) :=
    ContinuousLinearMap.pi fun i : Fin m ↦ fderiv ℝ (problem.constraint i) x
  have hCoord :
      HasFDerivAt (fun y : LagrangeNewtonPoint n ↦ fun i : Fin m ↦ problem.constraint i y)
        coordDeriv x := by
    -- Differentiate the packaged coordinate family constraint-by-constraint at `x`.
    rw [hasFDerivAt_pi]
    intro i
    have hGrad :
        HasGradientAt (problem.constraint i) (gradient (problem.constraint i) x) x := by
      exact ((hConstraintContDiffAt i).differentiableAt (by norm_num)).hasGradientAt
    have hFDeriv :
        fderiv ℝ (problem.constraint i) x =
          InnerProductSpace.toDual ℝ (LagrangeNewtonPoint n)
            (gradient (problem.constraint i) x) := by
      simpa using hGrad.hasFDerivAt.fderiv
    exact hGrad.hasFDerivAt.congr_fderiv hFDeriv.symm
  have hToLp :
      HasFDerivAt
        (WithLp.toLp 2 : (Fin m → ℝ) → LagrangeNewtonMultiplier m)
        (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m ↦ ℝ)).symm.toContinuousLinearMap
        (fun i : Fin m ↦ problem.constraint i x) :=
    PiLp.hasFDerivAt_toLp 2 (fun i : Fin m ↦ problem.constraint i x)
  have hComp :
      HasFDerivAt
        problem.constraintVector
        ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m ↦ ℝ)).symm.toContinuousLinearMap.comp
          coordDeriv)
        x := by
    -- Compose the coordinate derivative with the canonical `WithLp.toLp` packaging.
    change HasFDerivAt
      (((WithLp.toLp 2 : (Fin m → ℝ) → LagrangeNewtonMultiplier m) ∘
          fun y : LagrangeNewtonPoint n ↦ fun i : Fin m ↦ problem.constraint i y))
      ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m ↦ ℝ)).symm.toContinuousLinearMap.comp
        coordDeriv)
      x
    simpa [Function.comp] using hToLp.comp x hCoord
  have hDerivEq :
      ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m ↦ ℝ)).symm.toContinuousLinearMap.comp
          coordDeriv) =
        (((equalityConstrainedProblemConstraintGradientMap problem) x).adjoint) := by
    let matrixToCLM :
        Matrix (Fin n) (Fin m) ℝ →ₗ[ℝ]
          (LagrangeNewtonMultiplier m →L[ℝ] LagrangeNewtonPoint n) :=
      ((Matrix.toEuclideanLin :
          Matrix (Fin n) (Fin m) ℝ ≃ₗ[ℝ]
            (LagrangeNewtonMultiplier m →ₗ[ℝ] LagrangeNewtonPoint n))).trans
        LinearMap.toContinuousLinearMap
    have hAdjointContinuous :
        ContinuousLinearMap.adjoint
            (matrixToCLM (problem.constraintGradientMatrix x)) =
          LinearMap.toContinuousLinearMap
            ((Matrix.toEuclideanLin (problem.constraintGradientMatrix x)).adjoint) := by
      change
        ContinuousLinearMap.adjoint
            ((Matrix.toEuclideanLin (problem.constraintGradientMatrix x)).toContinuousLinearMap) =
          LinearMap.toContinuousLinearMap
            ((Matrix.toEuclideanLin (problem.constraintGradientMatrix x)).adjoint)
      rw [← LinearMap.adjoint_toContinuousLinearMap
        (Matrix.toEuclideanLin (problem.constraintGradientMatrix x))]
    have hAdj :
        (Matrix.toEuclideanLin (problem.constraintGradientMatrix x)).adjoint =
          Matrix.toEuclideanLin (problem.constraintGradientMatrix x).transpose := by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
        (Matrix.toEuclideanLin_conjTranspose_eq_adjoint
          (problem.constraintGradientMatrix x)).symm
    ext p i
    calc
      (((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m ↦ ℝ)).symm.toContinuousLinearMap.comp
            coordDeriv) p) i
          = (fderiv ℝ (problem.constraint i) x) p := by
              simp [coordDeriv]
      _ = (InnerProductSpace.toDual ℝ (LagrangeNewtonPoint n)
            (gradient (problem.constraint i) x)) p := by
            have hGrad :
                HasGradientAt (problem.constraint i) (gradient (problem.constraint i) x) x := by
              exact ((hConstraintContDiffAt i).differentiableAt (by norm_num)).hasGradientAt
            exact congrArg (fun f : LagrangeNewtonPoint n →L[ℝ] ℝ ↦ f p)
              hGrad.hasFDerivAt.fderiv
      _ = inner ℝ (gradient (problem.constraint i) x) p := by
            rw [InnerProductSpace.toDual_apply_apply]
      _ = dotProduct ((gradient (problem.constraint i) x).ofLp) p.ofLp := by
            rw [EuclideanSpace.inner_eq_star_dotProduct]
            simp only [star_trivial]
            rw [dotProduct_comm]
      _ = ((problem.constraintGradientMatrix x).transpose.mulVec p.ofLp) i := by
            simp only [EqualityConstrainedProblem.constraintGradientMatrix_apply, Matrix.mulVec,
              dotProduct, Matrix.transpose_apply]
      _ = ((Matrix.toEuclideanLin (problem.constraintGradientMatrix x).transpose) p) i := by
            simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply]
      _ = ((Matrix.toEuclideanLin (problem.constraintGradientMatrix x)).adjoint p) i := by
            rw [hAdj]
      _ = ((LinearMap.toContinuousLinearMap
              ((Matrix.toEuclideanLin (problem.constraintGradientMatrix x)).adjoint) p) i) := by
            rfl
      _ = ((ContinuousLinearMap.adjoint
              (matrixToCLM (problem.constraintGradientMatrix x)) p) i) := by
            rw [hAdjointContinuous]
      _ = ((((equalityConstrainedProblemConstraintGradientMap problem) x).adjoint) p) i := by
            rw [equalityConstrainedProblemConstraintGradientMap]
            rfl
  exact hComp.congr_fderiv hDerivEq

/-- Helper for Chapter12 Lemma 12.6.3: on a small closed ball around `xStar`, the next-iterate
constraint residual admits the quadratic Taylor-type normal form used by the residual bridge. -/
private lemma constraintVectorLinearizationError_le_mul_sq_on_closedBall
    (problem : EqualityConstrainedProblem n m)
    {xStar : LagrangeNewtonPoint n}
    {ρ : ℝ}
    (hρ_pos : 0 < ρ)
    (hConstraintContDiffOn :
      ContDiffOn ℝ 3 problem.constraintVector (Metric.closedBall xStar ρ)) :
    ∃ C > 0,
      ∀ {x y : LagrangeNewtonPoint n},
        x ∈ Metric.closedBall xStar (ρ / 2) →
        y ∈ Metric.closedBall xStar (ρ / 2) →
        ‖problem.constraintVector y - problem.constraintVector x -
            (((equalityConstrainedProblemConstraintGradientMap problem) x).adjoint (y - x))‖ ≤
          C * ‖y - x‖ ^ (2 : ℕ) := by
  let s : Set (LagrangeNewtonPoint n) := Metric.closedBall xStar ρ
  let AWithin : LagrangeNewtonPoint n → LagrangeNewtonPoint n →L[ℝ] LagrangeNewtonMultiplier m :=
    fderivWithin ℝ problem.constraintVector s
  let BWithin :
      LagrangeNewtonPoint n →
        ContinuousMultilinearMap ℝ (fun _ : Fin 1 ↦ LagrangeNewtonPoint n)
          (LagrangeNewtonMultiplier m) :=
    iteratedFDerivWithin ℝ 1 problem.constraintVector s
  have hsConvex : Convex ℝ s := by
    simpa [s] using convex_closedBall xStar ρ
  have hsInterior : (interior s).Nonempty := by
    rw [show interior s = Metric.ball xStar ρ by
      simpa [s] using interior_closedBall xStar hρ_pos.ne']
    exact ⟨xStar, Metric.mem_ball_self hρ_pos⟩
  have hsUnique : UniqueDiffOn ℝ s := by
    intro z hz
    exact uniqueDiffWithinAt_convex_of_isRCLikeNormedField hsConvex hsInterior (subset_closure hz)
  have hDiffOn : DifferentiableOn ℝ problem.constraintVector s :=
    hConstraintContDiffOn.differentiableOn (by norm_num)
  have hHasFDerivWithin :
      ∀ z ∈ s, HasFDerivWithinAt problem.constraintVector (AWithin z) s z := by
    intro z hz
    exact (hDiffOn z hz).hasFDerivWithinAt
  have hSecondCont :
      ContinuousOn (iteratedFDerivWithin ℝ 2 problem.constraintVector s) s :=
    hConstraintContDiffOn.continuousOn_iteratedFDerivWithin (by norm_num) hsUnique
  rcases (isCompact_closedBall xStar ρ).exists_bound_of_continuousOn hSecondCont with
    ⟨M, hM⟩
  let C : ℝ := max M 1
  have hC_pos : 0 < C := by
    dsimp [C]
    positivity
  let Cnn : NNReal := ⟨C, hC_pos.le⟩
  have hBWithinDiffOn : DifferentiableOn ℝ BWithin s :=
    by
      simpa [BWithin] using
        (hConstraintContDiffOn.differentiableOn_iteratedFDerivWithin
          (by norm_num) hsUnique :
          DifferentiableOn ℝ (iteratedFDerivWithin ℝ 1 problem.constraintVector s) s)
  have hBWithinBound :
      ∀ z ∈ s,
        ‖fderivWithin ℝ BWithin s z‖₊ ≤ Cnn := by
    intro z hz
    change ‖fderivWithin ℝ (iteratedFDerivWithin ℝ 1 problem.constraintVector s) s z‖ ≤ C
    rw [show
      ‖fderivWithin ℝ (iteratedFDerivWithin ℝ 1 problem.constraintVector s) s z‖ =
        ‖iteratedFDerivWithin ℝ 2 problem.constraintVector s z‖ by
          simpa using
            (norm_fderivWithin_iteratedFDerivWithin :
              ‖fderivWithin ℝ (iteratedFDerivWithin ℝ 1 problem.constraintVector s) s z‖ =
                ‖iteratedFDerivWithin ℝ 2 problem.constraintVector s z‖)]
    exact (hM z hz).trans (le_max_left _ _)
  have hBWithinLip : LipschitzOnWith Cnn BWithin s :=
    hsConvex.lipschitzOnWith_of_nnnorm_fderivWithin_le hBWithinDiffOn hBWithinBound
  refine ⟨C, hC_pos, ?_⟩
  intro x y hx hy
  have hxS : x ∈ s := by
    dsimp [s]
    exact Metric.closedBall_subset_closedBall (by linarith) hx
  have hyS : y ∈ s := by
    dsimp [s]
    exact Metric.closedBall_subset_closedBall (by linarith) hy
  have hxInterior : s ∈ nhds x :=
    closedBall_mem_nhds_of_mem_halfClosedBall hρ_pos hx
  have hPointwiseC2 :
      ∀ i : Fin m, ContDiffAt ℝ 2 (problem.constraint i) x := by
    intro i
    exact
      (constraintContDiffAt_of_constraintVectorContDiffOn_halfClosedBall
        problem hρ_pos hConstraintContDiffOn hx i).of_le (by norm_num)
  have hAdjointWithin :
      HasFDerivWithinAt
        problem.constraintVector
        (((equalityConstrainedProblemConstraintGradientMap problem) x).adjoint)
        s
        x := by
    rw [hasFDerivWithinAt_of_mem_nhds hxInterior]
    exact constraintVector_hasFDerivAt_constraintGradientAdjointAt problem x hPointwiseC2
  have hAeq :
      (((equalityConstrainedProblemConstraintGradientMap problem) x).adjoint) = AWithin x :=
    hsUnique.eq hxS hAdjointWithin (hHasFDerivWithin x hxS)
  let u : Set (LagrangeNewtonPoint n) := segment ℝ x y
  have huConvex : Convex ℝ u := by
    simpa [u] using convex_segment x y
  have huSubset : u ⊆ s := by
    intro z hz
    exact hsConvex.segment_subset hxS hyS hz
  have hBound :
      ∀ z ∈ u, ‖AWithin z - AWithin x‖ ≤ C * ‖y - x‖ := by
    intro z hz
    have hLip := hBWithinLip.dist_le_mul z (huSubset hz) x hxS
    have hIteratedDist :
        dist (BWithin z) (BWithin x) = dist (AWithin z) (AWithin x) := by
      simpa [BWithin, AWithin] using
        (dist_iteratedFDerivWithin_one
          problem.constraintVector
          problem.constraintVector
          (hsUnique z (huSubset hz))
          (hsUnique x hxS) :
          dist
              (iteratedFDerivWithin ℝ 1 problem.constraintVector s z)
              (iteratedFDerivWithin ℝ 1 problem.constraintVector s x) =
            dist
              (fderivWithin ℝ problem.constraintVector s z)
              (fderivWithin ℝ problem.constraintVector s x))
    have hLip' : ‖BWithin z - BWithin x‖ ≤ (Cnn : ℝ) * ‖z - x‖ := by
      simpa [BWithin, dist_eq_norm, mul_comm, sub_eq_add_neg, norm_sub_rev] using hLip
    have hSeg : ‖z - x‖ ≤ ‖y - x‖ := by
      simpa [u] using norm_sub_le_of_mem_segment hz
    calc
      ‖AWithin z - AWithin x‖ = ‖BWithin z - BWithin x‖ := by
        simpa [dist_eq_norm, sub_eq_add_neg] using hIteratedDist.symm
      _ ≤ (Cnn : ℝ) * ‖z - x‖ := hLip'
      _ = C * ‖z - x‖ := by rfl
      _ ≤ C * ‖y - x‖ := by
        gcongr
  have hMeanValue :
      ‖problem.constraintVector y - problem.constraintVector x - AWithin x (y - x)‖ ≤
        (C * ‖y - x‖) * ‖y - x‖ := by
    simpa using
      (huConvex.norm_image_sub_le_of_norm_hasFDerivWithin_le'
        (fun z hz ↦ (hHasFDerivWithin z (huSubset hz)).mono huSubset)
        hBound
        (by simpa [u] using left_mem_segment ℝ x y)
        (by simpa [u] using right_mem_segment ℝ x y) :
        ‖problem.constraintVector y - problem.constraintVector x - AWithin x (y - x)‖ ≤
          (C * ‖y - x‖) * ‖y - x‖)
  -- Route correction: work with the canonical within-derivative field on the fixed closed ball,
  -- then rewrite the base-point derivative back to the packaged Jacobian adjoint in the interior.
  calc
    ‖problem.constraintVector y - problem.constraintVector x -
        (((equalityConstrainedProblemConstraintGradientMap problem) x).adjoint (y - x))‖
        = ‖problem.constraintVector y - problem.constraintVector x - AWithin x (y - x)‖ := by
            rw [hAeq]
    _ ≤ (C * ‖y - x‖) * ‖y - x‖ := hMeanValue
    _ = C * ‖y - x‖ ^ (2 : ℕ) := by ring

/-- Helper for Chapter12 Lemma 12.6.3: under trial-point locality and base-step feasibility, the
next constraint residual is quadratically small in the base-step norm. -/
lemma constraintResidual_isBigO_sq_of_trialPointLocality
    (problem : EqualityConstrainedProblem n m)
    (x : ℕ → LagrangeNewtonPoint n)
    (xStar : LagrangeNewtonPoint n)
    (d : ℕ → LagrangeNewtonPoint n)
    (hConverge : secondOrderCorrectionIteratesConverge x xStar)
    (hTrialPointLocality :
      ∃ ρ > 0,
        ContDiffOn ℝ 3 problem.constraintVector (Metric.closedBall xStar ρ) ∧
          ∀ᶠ k in atTop, x k + d k ∈ Metric.closedBall xStar (ρ / 2))
    (hBaseFeasible :
      ∀ k : ℕ,
        satisfiesSqpLinearizedConstraints
          ((equalityConstrainedProblemConstraintGradientMap problem) (x k))
          (problem.constraintVector (x k))
          (d k)) :
    IsBigO atTop
      (fun k ↦ ‖problem.constraintVector (x k + d k)‖)
      (fun k ↦ ‖d k‖ ^ (2 : ℕ)) := by
  -- Route correction: package the analytic frontier as one closed-ball quadratic remainder, then
  -- use only eventual ball membership and the linearized feasibility rewrite on the sequence side.
  rcases hTrialPointLocality with ⟨ρ, hρ_pos, hClosedBallC3, hTrialTail⟩
  rcases constraintVectorLinearizationError_le_mul_sq_on_closedBall
      problem hρ_pos hClosedBallC3 with
    ⟨C, hC_pos, hTaylor⟩
  have hxTail :
      ∀ᶠ k in atTop, x k ∈ Metric.closedBall xStar (ρ / 2) := by
    exact hConverge.eventually (Metric.closedBall_mem_nhds xStar (by positivity))
  refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards [hxTail, hTrialTail] with k hkx hkTrial
  have hBaseLinearized :
      ((equalityConstrainedProblemConstraintGradientMap problem) (x k)).adjoint (d k) =
        -problem.constraintVector (x k) := by
    simpa using
      (satisfiesSqpLinearizedConstraints_iff
        ((equalityConstrainedProblemConstraintGradientMap problem) (x k))
        (problem.constraintVector (x k))
        (d k)).mp
        (hBaseFeasible k)
  have hTaylorAtK :
      ‖problem.constraintVector (x k + d k) - problem.constraintVector (x k) -
          (((equalityConstrainedProblemConstraintGradientMap problem) (x k)).adjoint
            ((x k + d k) - x k))‖ ≤
        C * ‖(x k + d k) - x k‖ ^ (2 : ℕ) :=
    hTaylor hkx hkTrial
  have hRewrite :
      problem.constraintVector (x k + d k) - problem.constraintVector (x k) -
          (((equalityConstrainedProblemConstraintGradientMap problem) (x k)).adjoint
            ((x k + d k) - x k)) =
        problem.constraintVector (x k + d k) := by
    calc
      problem.constraintVector (x k + d k) - problem.constraintVector (x k) -
          (((equalityConstrainedProblemConstraintGradientMap problem) (x k)).adjoint
            ((x k + d k) - x k)) =
          problem.constraintVector (x k + d k) - problem.constraintVector (x k) -
            (((equalityConstrainedProblemConstraintGradientMap problem) (x k)).adjoint (d k)) := by
              simp
      _ = problem.constraintVector (x k + d k) - problem.constraintVector (x k) -
            (-problem.constraintVector (x k)) := by
              rw [hBaseLinearized]
      _ = problem.constraintVector (x k + d k) := by
            abel
  have hPointwise :
      ‖problem.constraintVector (x k + d k)‖ ≤ C * ‖d k‖ ^ (2 : ℕ) := by
    calc
      ‖problem.constraintVector (x k + d k)‖ =
          ‖problem.constraintVector (x k + d k) - problem.constraintVector (x k) -
              (((equalityConstrainedProblemConstraintGradientMap problem) (x k)).adjoint
                ((x k + d k) - x k))‖ := by
                  rw [hRewrite]
      _ ≤ C * ‖(x k + d k) - x k‖ ^ (2 : ℕ) := hTaylorAtK
      _ = C * ‖d k‖ ^ (2 : ℕ) := by
            simp
  have hPowNonneg : 0 ≤ ‖d k‖ ^ (2 : ℕ) := by positivity
  have hRightNonneg : 0 ≤ C * ‖d k‖ ^ (2 : ℕ) := by positivity
  simpa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), abs_of_nonneg hRightNonneg] using
    hPointwise

/-- Under the neighborhood-`C³` hypothesis and the explicit trial-point locality
side condition needed to apply it, the canonical equality-constrained correction estimate holds.
This is a stronger bridge theorem than the textbook Lemma `12.6.3`. -/
theorem exists_norm_secondOrderCorrection_le_mul_sq_norm_of_trialPointLocality
    (problem : EqualityConstrainedProblem n m)
    (x : ℕ → LagrangeNewtonPoint n)
    (xStar : LagrangeNewtonPoint n)
    (g : ℕ → LagrangeNewtonPoint n)
    (B : ℕ → LagrangeNewtonPoint n →L[ℝ] LagrangeNewtonPoint n)
    (d dHat : ℕ → LagrangeNewtonPoint n)
    (hConverge : secondOrderCorrectionIteratesConverge x xStar)
    (hTrialPointLocality :
      ∃ ρ > 0,
        ContDiffOn ℝ 3 problem.constraintVector (Metric.closedBall xStar ρ) ∧
          ∀ᶠ k in atTop, x k + d k ∈ Metric.closedBall xStar (ρ / 2))
    (hFullColumnRank :
      secondOrderCorrectionJacobianHasFullColumnRankAt
        (equalityConstrainedProblemConstraintGradientMap problem)
        xStar)
    (hUniformBounds :
      secondOrderCorrectionUniformModelBounds
        x
        (equalityConstrainedProblemConstraintGradientMap problem)
        B)
    (hBaseStep :
      ∀ k : ℕ,
        isSqpSubproblemSolution
          (g k)
          (B k)
          ((equalityConstrainedProblemConstraintGradientMap problem) (x k))
          (problem.constraintVector (x k))
          (d k))
    (hCorrectionStep :
      ∀ k : ℕ,
        IsLeastNormSecondOrderCorrectionSubproblemSolution
          (g k)
          (d k)
          (B k)
          ((equalityConstrainedProblemConstraintGradientMap problem) (x k))
          (problem.constraintVector (x k + d k))
          (dHat k)) :
    ∃ etaBar : ℝ,
      0 < etaBar ∧
        ∀ k : ℕ, ‖dHat k‖ ≤ etaBar * ‖d k‖ ^ (2 : ℕ) := by
  rcases hTrialPointLocality with ⟨ρ, hρ_pos, hClosedBallC3, hTrialTail⟩
  have hConstraintContDiffOn : constraintVectorContDiffOnNhds problem xStar := by
    exact
      ⟨Metric.closedBall xStar ρ, Metric.closedBall_mem_nhds xStar hρ_pos, hClosedBallC3⟩
  have hAcont :
      ContinuousAt (equalityConstrainedProblemConstraintGradientMap problem) xStar :=
    EqualityConstrainedProblem.constraintGradientMap_continuousAt_of_constraintVectorContDiffOnNhds
      problem xStar hConstraintContDiffOn
  have hResidualQuadratic :
      IsBigO atTop
        (fun k ↦ ‖problem.constraintVector (x k + d k)‖)
        (fun k ↦ ‖d k‖ ^ (2 : ℕ)) :=
    constraintResidual_isBigO_sq_of_trialPointLocality
      problem
      x
      xStar
      d
      hConverge
      ⟨ρ, hρ_pos, hClosedBallC3, hTrialTail⟩
      (fun k ↦ (hBaseStep k).feasible)
  -- The canonical theorem is now just the generic residual-based estimate with the packaged
  -- Jacobian field and the locally supplied quadratic residual bound.
  exact
    exists_norm_secondOrderCorrection_le_mul_sq_norm_of_residualQuadratic
      x
      xStar
      g
      problem.constraintVector
      (equalityConstrainedProblemConstraintGradientMap problem)
      B
      d
      dHat
      hConverge
      hAcont
      hFullColumnRank
      hUniformBounds
      hResidualQuadratic
      hBaseStep
      hCorrectionStep

/-- Lemma 12 6 3

Chapter12 Lemma 12.6.3: under Assumption `12.6.1` together with the explicit neighborhood-`C³`
and trial-point-locality side condition needed to make the constraint residual quadratic, the
least-norm second-order correction step from `(12.6.3)`-`(12.6.5)` satisfies the quadratic
estimate `‖dHat k‖ ≤ etaBar * ‖d k‖^2`. The bridge theorem
`exists_norm_secondOrderCorrection_le_mul_sq_norm_of_trialPointLocality` exposes the same
regularity/locality route as a separate stronger interface. -/
theorem exists_norm_secondOrderCorrection_le_mul_sq_norm
    (problem : EqualityConstrainedProblem n m)
    (x : ℕ → LagrangeNewtonPoint n)
    (xStar : LagrangeNewtonPoint n)
    (g : ℕ → LagrangeNewtonPoint n)
    (B : ℕ → LagrangeNewtonPoint n →L[ℝ] LagrangeNewtonPoint n)
    (d dHat : ℕ → LagrangeNewtonPoint n)
    (hConverge : secondOrderCorrectionIteratesConverge x xStar)
    (hTrialPointLocality :
      ∃ ρ > 0,
        ContDiffOn ℝ 3 problem.constraintVector (Metric.closedBall xStar ρ) ∧
          ∀ᶠ k in atTop, x k + d k ∈ Metric.closedBall xStar (ρ / 2))
    (hFullColumnRank :
      secondOrderCorrectionJacobianHasFullColumnRankAt
        (equalityConstrainedProblemConstraintGradientMap problem)
        xStar)
    (hUniformBounds :
      secondOrderCorrectionUniformModelBounds
        x
        (equalityConstrainedProblemConstraintGradientMap problem)
        B)
    (hBaseStep :
      ∀ k : ℕ,
        isSqpSubproblemSolution
          (g k)
          (B k)
          ((equalityConstrainedProblemConstraintGradientMap problem) (x k))
          (problem.constraintVector (x k))
          (d k))
    (hCorrectionStep :
      ∀ k : ℕ,
        IsLeastNormSecondOrderCorrectionSubproblemSolution
          (g k)
          (d k)
          (B k)
          ((equalityConstrainedProblemConstraintGradientMap problem) (x k))
          (problem.constraintVector (x k + d k))
          (dHat k)) :
    ∃ etaBar > 0, ∀ k : ℕ, ‖dHat k‖ ≤ etaBar * ‖d k‖ ^ (2 : ℕ) := by
  -- Reuse the stronger bridge theorem directly; the target only repackages the existential
  -- conclusion from `∃ etaBar, 0 < etaBar ∧ ...` into `∃ etaBar > 0, ...`.
  simpa using
    exists_norm_secondOrderCorrection_le_mul_sq_norm_of_trialPointLocality
      problem
      x
      xStar
      g
      B
      d
      dHat
      hConverge
      hTrialPointLocality
      hFullColumnRank
      hUniformBounds
      hBaseStep
      hCorrectionStep

end CanonicalProblem

/-- Assuming the explicit continuity and quadratic-residual hypotheses used in the current
Chapter 12 bridge development, the correction estimate holds eventually with an explicit
threshold. -/
theorem exists_eventually_norm_secondOrderCorrection_le_mul_sq_norm
    [FiniteDimensional ℝ Point]
    [FiniteDimensional ℝ Multiplier]
    (hConverge : secondOrderCorrectionIteratesConverge x xStar)
    (hAcont : ContinuousAt A xStar)
    (hFullColumnRank : secondOrderCorrectionJacobianHasFullColumnRankAt A xStar)
    (hUniformBounds : secondOrderCorrectionUniformModelBounds x A B)
    (hResidualQuadratic :
      IsBigO atTop (fun k ↦ ‖c (x k + d k)‖) (fun k ↦ ‖d k‖ ^ (2 : ℕ)))
    (hBaseStep :
      ∀ k : ℕ,
        isSqpSubproblemSolution (g k) (B k) (A (x k)) (c (x k)) (d k))
    (hCorrectionSolution :
      ∀ k : ℕ,
        IsSecondOrderCorrectionSubproblemSolution
          (g k) (d k) (B k) (A (x k)) (c (x k + d k)) (dHat k))
    (hCorrectionLeastNorm :
      ∀ k : ℕ, ∀ d' : Point,
        IsSecondOrderCorrectionSubproblemSolution
            (g k) (d k) (B k) (A (x k)) (c (x k + d k)) d' →
          ‖dHat k‖ ≤ ‖d'‖) :
    ∃ etaBar : ℝ,
      0 < etaBar ∧
        ∃ K : ℕ,
          ∀ ⦃k : ℕ⦄, K ≤ k → ‖dHat k‖ ≤ etaBar * ‖d k‖ ^ (2 : ℕ) := by
  have hCorrectionStep :
      ∀ k : ℕ,
        IsLeastNormSecondOrderCorrectionSubproblemSolution
          (g k) (d k) (B k) (A (x k)) (c (x k + d k)) (dHat k) := by
    intro k
    exact ⟨hCorrectionSolution k, hCorrectionLeastNorm k⟩
  rcases exists_norm_secondOrderCorrection_le_mul_sq_norm_of_residualQuadratic
      x xStar g c A B d dHat
      hConverge hAcont hFullColumnRank hUniformBounds hResidualQuadratic
      hBaseStep hCorrectionStep with ⟨etaBar, hEtaBarPos, hBound⟩
  refine ⟨etaBar, hEtaBarPos, 0, ?_⟩
  intro k hk
  exact hBound k

/-- The strengthened eventual correction-size estimate has the canonical asymptotic form
`IsBigO atTop (fun k ↦ ‖dHat k‖) (fun k ↦ ‖d k‖^2)`. -/
theorem secondOrderCorrection_isBigO_sq_norm
    [FiniteDimensional ℝ Point]
    [FiniteDimensional ℝ Multiplier]
    (hConverge : secondOrderCorrectionIteratesConverge x xStar)
    (hAcont : ContinuousAt A xStar)
    (hFullColumnRank : secondOrderCorrectionJacobianHasFullColumnRankAt A xStar)
    (hUniformBounds : secondOrderCorrectionUniformModelBounds x A B)
    (hResidualQuadratic :
      IsBigO atTop (fun k ↦ ‖c (x k + d k)‖) (fun k ↦ ‖d k‖ ^ (2 : ℕ)))
    (hBaseStep :
      ∀ k : ℕ,
        isSqpSubproblemSolution (g k) (B k) (A (x k)) (c (x k)) (d k))
    (hCorrectionSolution :
      ∀ k : ℕ,
        IsSecondOrderCorrectionSubproblemSolution
          (g k) (d k) (B k) (A (x k)) (c (x k + d k)) (dHat k))
    (hCorrectionLeastNorm :
      ∀ k : ℕ, ∀ d' : Point,
        IsSecondOrderCorrectionSubproblemSolution
            (g k) (d k) (B k) (A (x k)) (c (x k + d k)) d' →
          ‖dHat k‖ ≤ ‖d'‖) :
    IsBigO atTop (fun k ↦ ‖dHat k‖) (fun k ↦ ‖d k‖ ^ (2 : ℕ)) := by
  rcases exists_norm_secondOrderCorrection_le_mul_sq_norm_of_residualQuadratic
      x xStar g c A B d dHat
      hConverge hAcont hFullColumnRank hUniformBounds hResidualQuadratic
      hBaseStep
      (fun k ↦ ⟨hCorrectionSolution k, hCorrectionLeastNorm k⟩) with
    ⟨etaBar, _, hBound⟩
  refine Asymptotics.IsBigO.of_bound etaBar <| Filter.Eventually.of_forall ?_
  intro k
  simpa
    [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _),
      abs_of_nonneg (pow_nonneg (norm_nonneg _) _)]
    using hBound k

end

end Chapter12Lemma1263
