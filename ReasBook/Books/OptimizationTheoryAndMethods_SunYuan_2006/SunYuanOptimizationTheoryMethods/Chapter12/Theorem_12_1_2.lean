/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Topology.MetricSpace.Sequences
import Mathlib.Order.Filter.AtTopBot.Basic
import SunYuanOptimizationTheoryMethods.Chapter02.Theorem_2_2_3
import SunYuanOptimizationTheoryMethods.Chapter08.Theorem_8_2_7
import SunYuanOptimizationTheoryMethods.Chapter09.Theorem_9_3_2
import SunYuanOptimizationTheoryMethods.Chapter03.Theorem_3_4_3
import SunYuanOptimizationTheoryMethods.Chapter10.Definition_10_6_extra_1
import SunYuanOptimizationTheoryMethods.Chapter10.StandardPenaltyProblemBridge
import SunYuanOptimizationTheoryMethods.Chapter12.Theorem_12_1_2.Bridge

open Filter
open scoped Matrix.Norms.Elementwise

noncomputable section

section

variable {n m : ℕ}

/-- Helper for Chapter12 Theorem 12.1.2: the subsequence-generation hypothesis already forces
every stage `j ≥ 1` to stay active, because a strictly monotone self-map `φ : ℕ → ℕ`
dominates the identity on `ℕ`. -/
lemma allStagesNotTerminated
    (method :
      _root_.LagrangeNewtonMethod (LagrangeNewtonPoint n) (LagrangeNewtonMultiplier m))
    {φ : ℕ → ℕ}
    (hφ : StrictMono φ)
    (hGeneratedAlongSubsequence :
      ∀ k j : ℕ, 1 ≤ j → j ≤ φ k → ¬ method.terminatedAt j) :
    ∀ j : ℕ, 1 ≤ j → ¬ method.terminatedAt j := by
  intro j hj
  -- A strictly monotone self-map of `ℕ` dominates the identity, so stage `j` lies before `φ j`.
  exact hGeneratedAlongSubsequence j j hj hφ.le_apply

/-- Helper for Chapter12 Theorem 12.1.2: if some stage terminates, then the source-facing
primal-dual sequence is eventually constant at the first terminated pair. -/
lemma sourcePrimalDualIterate_eventually_eq_terminalPair
    (method :
      _root_.LagrangeNewtonMethod (LagrangeNewtonPoint n) (LagrangeNewtonMultiplier m))
    (hTerminated : ∃ j : ℕ, 1 ≤ j ∧ method.terminatedAt j) :
    ∃ j0 : ℕ,
      1 ≤ j0 ∧ method.terminatedAt j0 ∧
        (∀ j : ℕ, 1 ≤ j → j < j0 → ¬ method.terminatedAt j) ∧
        ∀ᶠ k in atTop, method.sourcePrimalDualIterate k = method.primalDualIterate j0 := by
  classical
  let j0 := Nat.find hTerminated
  have hj0_ge1 : 1 ≤ j0 := (Nat.find_spec hTerminated).1
  have hj0_term : method.terminatedAt j0 := (Nat.find_spec hTerminated).2
  refine ⟨j0, hj0_ge1, hj0_term, ?_, ?_⟩
  · intro j hj1 hjlt hjTerm
    -- Minimality of `j0` rules out any earlier terminated stage.
    have hj0_le : j0 ≤ j := Nat.find_min' hTerminated ⟨hj1, hjTerm⟩
    exact (Nat.not_le_of_gt hjlt) hj0_le
  · filter_upwards [eventually_ge_atTop (j0 + 1)] with k hk
    have hj0_lt_k : j0 < k := lt_of_lt_of_le (Nat.lt_succ_self j0) hk
    have hPast : ∃ j : ℕ, 1 ≤ j ∧ j < k ∧ method.terminatedAt j :=
      ⟨j0, hj0_ge1, hj0_lt_k, hj0_term⟩
    have hFindEq : Nat.find hPast = j0 := by
      -- The witness `j0` is admissible for the stage-`k` freeze condition, and minimality
      -- identifies the two `Nat.find` indices.
      apply Nat.le_antisymm
      · exact Nat.find_min' hPast ⟨hj0_ge1, hj0_lt_k, hj0_term⟩
      · exact Nat.find_min' hTerminated
          ⟨(Nat.find_spec hPast).1, (Nat.find_spec hPast).2.2⟩
    simpa [LagrangeNewtonMethod.sourcePrimalDualIterate, hPast, hFindEq]

/-- Helper for Chapter12 Theorem 12.1.2: under the global `C²` hypotheses from the source,
the primal-dual root residual map `(x, λ) ↦ (∇f(x) - A(x) λ, c(x))` is continuous. This is the
stable analytic owner used both for the merit-limit identification and for the remaining
accumulation-point contradiction. -/
lemma lagrangeNewtonRootResidual_continuous
    (problem : EqualityConstrainedProblem n m)
    (hObjectiveC2 : ContDiff ℝ 2 problem.objective)
    (hConstraintC2 : ∀ i : Fin m, ContDiff ℝ 2 (problem.constraint i)) :
    Continuous
      (fun p : LagrangeNewtonPoint n × LagrangeNewtonMultiplier m ↦
        lagrangeNewtonRootResidual problem p.1 p.2) := by
  have hObjectiveC1 : ContDiff ℝ 1 problem.objective :=
    hObjectiveC2.of_le (by norm_num)
  have hObjectiveGradientContinuous : Continuous (gradient problem.objective) := by
    -- Continuity of `gradient problem.objective` comes from the continuous Fréchet derivative.
    have hGradientAux :
        Continuous
          (fun x : LagrangeNewtonPoint n ↦
            (InnerProductSpace.toDual ℝ (LagrangeNewtonPoint n)).symm (fderiv ℝ problem.objective x)) :=
      (InnerProductSpace.toDual ℝ (LagrangeNewtonPoint n)).symm.continuous.comp
        (hObjectiveC1.continuous_fderiv one_ne_zero)
    change
      Continuous
        (fun x : LagrangeNewtonPoint n ↦
          (InnerProductSpace.toDual ℝ (LagrangeNewtonPoint n)).symm (fderiv ℝ problem.objective x))
    exact hGradientAux
  have hConstraintContinuous :
      Continuous problem.constraintVector := by
    -- The equality-constraint vector is the `ℓ²` packaging of the continuous coordinate maps.
    have hCoordContinuous :
        Continuous
          (fun x : LagrangeNewtonPoint n ↦ fun i : Fin m ↦ problem.constraint i x) :=
      continuous_pi fun i ↦ (hConstraintC2 i).continuous
    have hToLp :
        Continuous
          (fun x : LagrangeNewtonPoint n ↦
            WithLp.toLp 2 (fun i : Fin m ↦ problem.constraint i x)) :=
      (PiLp.continuous_toLp 2 (fun _ : Fin m ↦ ℝ)).comp hCoordContinuous
    change
      Continuous
        (fun x : LagrangeNewtonPoint n ↦
          WithLp.toLp 2 (fun i : Fin m ↦ problem.constraint i x))
    exact hToLp
  have hConstraintGradientContinuous :
      Continuous problem.constraintGradientMatrix := by
    -- Each matrix entry is one coordinate of the continuous gradient of a `C¹` constraint.
    refine continuous_pi fun row ↦ ?_
    refine continuous_pi fun col ↦ ?_
    have hConstraintC1 : ContDiff ℝ 1 (problem.constraint col) :=
      (hConstraintC2 col).of_le (by norm_num)
    have hConstraintGradient :
        Continuous (gradient (problem.constraint col)) := by
      have hGradientAux :
          Continuous
            (fun x : LagrangeNewtonPoint n ↦
              (InnerProductSpace.toDual ℝ (LagrangeNewtonPoint n)).symm
                (fderiv ℝ (problem.constraint col) x)) :=
        (InnerProductSpace.toDual ℝ (LagrangeNewtonPoint n)).symm.continuous.comp
          (hConstraintC1.continuous_fderiv one_ne_zero)
      change
        Continuous
          (fun x : LagrangeNewtonPoint n ↦
            (InnerProductSpace.toDual ℝ (LagrangeNewtonPoint n)).symm
              (fderiv ℝ (problem.constraint col) x))
      exact hGradientAux
    have hConstraintCoordinate :
        Continuous
          (fun x : LagrangeNewtonPoint n ↦ (gradient (problem.constraint col) x) row) :=
      (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) row).comp hConstraintGradient
    simpa [EqualityConstrainedProblem.constraintGradientMatrix_apply] using hConstraintCoordinate
  have hConstraintActionContinuous :
      Continuous
        (fun p : LagrangeNewtonPoint n × LagrangeNewtonMultiplier m ↦
          Matrix.toEuclideanLin (problem.constraintGradientMatrix p.1) p.2) := by
    -- Move to coordinate `mulVec`, prove continuity there, and then package back to `ℓ²`.
    have hCoordContinuous :
        Continuous
          (fun p : LagrangeNewtonPoint n × LagrangeNewtonMultiplier m ↦
            (problem.constraintGradientMatrix p.1).mulVec (WithLp.ofLp p.2)) :=
      Continuous.matrix_mulVec
        (hConstraintGradientContinuous.comp continuous_fst)
        ((PiLp.continuous_ofLp 2 (fun _ : Fin m ↦ ℝ)).comp continuous_snd)
    have hToLp :
        Continuous
          (fun p : LagrangeNewtonPoint n × LagrangeNewtonMultiplier m ↦
            WithLp.toLp 2
              ((problem.constraintGradientMatrix p.1).mulVec (WithLp.ofLp p.2))) :=
      (PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ)).comp hCoordContinuous
    simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply] using hToLp
  -- The root residual is the pair of the stationarity residual and the constraint vector.
  have hStationarityContinuous :
      Continuous
        (fun p : LagrangeNewtonPoint n × LagrangeNewtonMultiplier m ↦
          gradient problem.objective p.1 -
            Matrix.toEuclideanLin (problem.constraintGradientMatrix p.1) p.2) :=
    (hObjectiveGradientContinuous.comp continuous_fst).sub hConstraintActionContinuous
  simpa [lagrangeNewtonRootResidual_eq] using
    hStationarityContinuous.prodMk (hConstraintContinuous.comp continuous_fst)

/-- Helper for Chapter12 Theorem 12.1.2: under the same `C²` hypotheses, the source merit
function `P(x, λ) = ‖(∇f(x) - A(x) λ, c(x))‖²` is continuous on the primal-dual product space. -/
lemma lagrangeNewtonMeritFunction_continuous
    (problem : EqualityConstrainedProblem n m)
    (hObjectiveC2 : ContDiff ℝ 2 problem.objective)
    (hConstraintC2 : ∀ i : Fin m, ContDiff ℝ 2 (problem.constraint i)) :
    Continuous
      (fun p : LagrangeNewtonPoint n × LagrangeNewtonMultiplier m ↦
        lagrangeNewtonMeritFunction problem p.1 p.2) := by
  have hRootResidualContinuous :
      Continuous
        (fun p : LagrangeNewtonPoint n × LagrangeNewtonMultiplier m ↦
          lagrangeNewtonRootResidual problem p.1 p.2) :=
    lagrangeNewtonRootResidual_continuous problem hObjectiveC2 hConstraintC2
  have hRootResidualToLpContinuous :
      Continuous
        (fun p : LagrangeNewtonPoint n × LagrangeNewtonMultiplier m ↦
          WithLp.toLp 2 (lagrangeNewtonRootResidual problem p.1 p.2)) :=
    (WithLp.prod_continuous_toLp 2 (LagrangeNewtonPoint n) (LagrangeNewtonMultiplier m)).comp
      hRootResidualContinuous
  -- The merit function is the squared norm of the continuous L2 root residual.
  simpa [lagrangeNewtonMeritFunction] using!
    hRootResidualToLpContinuous.norm.pow (2 : ℕ)

/-- Helper for Chapter12 Theorem 12.1.2: the equality-constraint Jacobian matrix
`x ↦ problem.constraintGradientMatrix x` is continuous under the global `C²` hypotheses on the
constraint coordinates. This isolates the matrix-level continuity needed for the residual-ray
multiplier term and the later limit transport. -/
lemma constraintGradientMatrix_continuous
    (problem : EqualityConstrainedProblem n m)
    (hConstraintC2 : ∀ i : Fin m, ContDiff ℝ 2 (problem.constraint i)) :
    Continuous problem.constraintGradientMatrix := by
  -- Prove continuity entrywise by viewing each matrix entry as one coordinate of a continuous
  -- scalar-constraint gradient.
  refine continuous_pi fun row ↦ ?_
  refine continuous_pi fun col ↦ ?_
  have hConstraintC1 : ContDiff ℝ 1 (problem.constraint col) :=
    (hConstraintC2 col).of_le (by norm_num)
  have hConstraintGradient :
      Continuous (gradient (problem.constraint col)) := by
    have hGradientAux :
        Continuous
          (fun x : LagrangeNewtonPoint n ↦
            (InnerProductSpace.toDual ℝ (LagrangeNewtonPoint n)).symm
              (fderiv ℝ (problem.constraint col) x)) :=
      (InnerProductSpace.toDual ℝ (LagrangeNewtonPoint n)).symm.continuous.comp
        (hConstraintC1.continuous_fderiv one_ne_zero)
    change
      Continuous
        (fun x : LagrangeNewtonPoint n ↦
          (InnerProductSpace.toDual ℝ (LagrangeNewtonPoint n)).symm
            (fderiv ℝ (problem.constraint col) x))
    exact hGradientAux
  have hConstraintCoordinate :
      Continuous
        (fun x : LagrangeNewtonPoint n ↦ (gradient (problem.constraint col) x) row) :=
    (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) row).comp hConstraintGradient
  simpa [EqualityConstrainedProblem.constraintGradientMatrix_apply] using hConstraintCoordinate

/-- Helper for Chapter12 Theorem 12.1.2: the Jacobian action
`(x, λ) ↦ Matrix.toEuclideanLin (problem.constraintGradientMatrix x) λ` is continuous under the
global `C²` hypotheses on the equality constraints. -/
lemma constraintGradientAction_continuous
    (problem : EqualityConstrainedProblem n m)
    (hConstraintC2 : ∀ i : Fin m, ContDiff ℝ 2 (problem.constraint i)) :
    Continuous
      (fun p : LagrangeNewtonPoint n × LagrangeNewtonMultiplier m ↦
        Matrix.toEuclideanLin (problem.constraintGradientMatrix p.1) p.2) := by
  have hGradientContinuous :
      Continuous problem.constraintGradientMatrix :=
    constraintGradientMatrix_continuous problem hConstraintC2
  have hCoordContinuous :
      Continuous
        (fun p : LagrangeNewtonPoint n × LagrangeNewtonMultiplier m ↦
          (problem.constraintGradientMatrix p.1).mulVec (WithLp.ofLp p.2)) :=
    Continuous.matrix_mulVec
      (hGradientContinuous.comp continuous_fst)
      ((PiLp.continuous_ofLp 2 (fun _ : Fin m ↦ ℝ)).comp continuous_snd)
  have hToLp :
      Continuous
        (fun p : LagrangeNewtonPoint n × LagrangeNewtonMultiplier m ↦
          WithLp.toLp 2
            ((problem.constraintGradientMatrix p.1).mulVec (WithLp.ofLp p.2))) :=
    (PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ)).comp hCoordContinuous
  -- Repackage the coordinate `mulVec` action as the Euclidean linear map used in the root
  -- residual.
  simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply] using hToLp

/-- Helper for Chapter12 Theorem 12.1.2: fixing the multiplier `lam`, the Lagrangian
`y ↦ problem.lagrangian y lam` is globally `C²` under the source hypotheses on `f` and `c`. -/
lemma lagrangian_contDiff_two
    (problem : EqualityConstrainedProblem n m)
    (lam : LagrangeNewtonMultiplier m)
    (hObjectiveC2 : ContDiff ℝ 2 problem.objective)
    (hConstraintC2 : ∀ i : Fin m, ContDiff ℝ 2 (problem.constraint i)) :
    ContDiff ℝ 2 (fun y : LagrangeNewtonPoint n ↦ problem.lagrangian y lam) := by
  have hConstraintSumC2 :
      ContDiff ℝ 2
        (fun y : LagrangeNewtonPoint n ↦ ∑ i : Fin m, lam i * problem.constraint i y) := by
    -- Each constraint coordinate is `C²`, so their fixed multiplier-weighted sum stays `C²`.
    refine ContDiff.sum fun i _ ↦ ?_
    exact contDiff_const.mul (hConstraintC2 i)
  -- Assemble the objective and weighted constraint sum into the Lagrangian.
  simpa [EqualityConstrainedProblem.lagrangian_eq] using hObjectiveC2.sub hConstraintSumC2

/-- Helper for Chapter12 Theorem 12.1.2: if `(x, λ)` is not already a Chapter 12 root, then the
underlying KKT residual cannot vanish. This keeps the contradiction route on the concrete source
residual instead of the imported zero-set bridge. -/
lemma lagrangeNewtonRootResidual_ne_zero_of_not_root
    (problem : EqualityConstrainedProblem n m)
    {x : LagrangeNewtonPoint n}
    {lam : LagrangeNewtonMultiplier m}
    (hNotRoot : ¬ IsLagrangeNewtonRoot problem x lam) :
    lagrangeNewtonRootResidual problem x lam ≠ 0 := by
  -- `IsLagrangeNewtonRoot` is definitionally the vanishing of the concrete residual.
  simpa [isLagrangeNewtonRoot_iff] using hNotRoot

/-- Helper for Chapter12 Theorem 12.1.2: a nonroot has strictly positive source merit because the
merit function is the squared norm of the concrete KKT residual. -/
lemma lagrangeNewtonMeritFunction_pos_of_not_root
    (problem : EqualityConstrainedProblem n m)
    {x : LagrangeNewtonPoint n}
    {lam : LagrangeNewtonMultiplier m}
    (hNotRoot : ¬ IsLagrangeNewtonRoot problem x lam) :
    0 < lagrangeNewtonMeritFunction problem x lam := by
  -- Convert the nonroot assumption to a nonzero residual and then use positivity of `‖r‖²`.
  rw [lagrangeNewtonMeritFunction_eq]
  have hResidualNe :
      lagrangeNewtonRootResidual problem x lam ≠ 0 :=
    lagrangeNewtonRootResidual_ne_zero_of_not_root problem hNotRoot
  have hResidualToLpNe :
      WithLp.toLp 2 (lagrangeNewtonRootResidual problem x lam) ≠ 0 := by
    intro hZero
    exact hResidualNe ((WithLp.toLp_eq_zero 2).mp hZero)
  exact pow_pos (norm_pos_iff.mpr
    hResidualToLpNe) _

/-- Helper for Chapter12 Theorem 12.1.2: because `method` uses the exact Chapter 12 merit
function and tolerance `0`, a terminated stage is exactly a root of the primal-dual residual. -/
lemma terminatedAt_iff_isLagrangeNewtonRoot
    (problem : EqualityConstrainedProblem n m)
    (method :
      _root_.LagrangeNewtonMethod (LagrangeNewtonPoint n) (LagrangeNewtonMultiplier m))
    (hMethod :
      method.IsFor problem
        (fun x lam ↦ hessianMatrixAt (fun y ↦ problem.lagrangian y lam) x))
    {k : ℕ} :
    method.terminatedAt k ↔
      IsLagrangeNewtonRoot problem (method.iterate k) (method.multiplier k) := by
  -- The stopping test is `merit ≤ 0`, and the Chapter 12 merit is a squared norm.
  rw [LagrangeNewtonMethod.terminatedAt_iff, hMethod.tolerance_eq_zero]
  constructor
  · intro hTerminated
    have hNonneg :
        0 ≤ method.meritFunction (method.iterate k) (method.multiplier k) := by
      rw [hMethod.meritFunction_eq, lagrangeNewtonMeritFunction_eq]
      positivity
    have hZero :
        method.meritFunction (method.iterate k) (method.multiplier k) = 0 :=
      le_antisymm hTerminated hNonneg
    exact (hMethod.meritFunction_eq_zero_iff (method.iterate k) (method.multiplier k)).1 hZero
  · intro hRoot
    exact
      (hMethod.meritFunction_eq_zero_iff (method.iterate k) (method.multiplier k)).2 hRoot |>
        le_of_eq

/-- Helper for Chapter12 Theorem 12.1.2: if the stage-merit sequence
`k ↦ method.meritFunction (method.iterate (k + 1)) (method.multiplier (k + 1))` is generated by
the Chapter 12 owner bridge `hMethod`, then antitonicity plus one convergent accumulation
subsequence identify its global limit as the source merit value at `(xStar, lamStar)`. -/
lemma meritSequence_tendstoAccumulationMerit
    (problem : EqualityConstrainedProblem n m)
    (method :
      _root_.LagrangeNewtonMethod (LagrangeNewtonPoint n) (LagrangeNewtonMultiplier m))
    (hMethod :
      method.IsFor problem
        (fun x lam ↦ hessianMatrixAt (fun y ↦ problem.lagrangian y lam) x))
    (hObjectiveC2 : ContDiff ℝ 2 problem.objective)
    (hConstraintC2 : ∀ i : Fin m, ContDiff ℝ 2 (problem.constraint i))
    {xStar : LagrangeNewtonPoint n}
    {lamStar : LagrangeNewtonMultiplier m}
    {φ : ℕ → ℕ}
    (hφ : StrictMono φ)
    (hAllStagesNotTerminated :
      ∀ j : ℕ, 1 ≤ j → ¬ method.terminatedAt j)
    (hAccumulation :
      Tendsto
        (fun k : ℕ ↦ method.primalDualIterate (φ k + 1))
        atTop
        (nhds (xStar, lamStar))) :
    Tendsto
      (fun k : ℕ ↦ method.meritFunction (method.iterate (k + 1)) (method.multiplier (k + 1)))
      atTop
      (nhds (lagrangeNewtonMeritFunction problem xStar lamStar)) := by
  let stageMerit :=
    fun k : ℕ ↦ method.meritFunction (method.iterate (k + 1)) (method.multiplier (k + 1))
  have hMeritFunctionEq :
      method.meritFunction = lagrangeNewtonMeritFunction problem :=
    hMethod.meritFunction_eq
  have hMeritContinuous :
      Continuous
        (fun p : LagrangeNewtonPoint n × LagrangeNewtonMultiplier m ↦
          lagrangeNewtonMeritFunction problem p.1 p.2) :=
    lagrangeNewtonMeritFunction_continuous problem hObjectiveC2 hConstraintC2
  have hSubseqMerit :
      Tendsto
        (fun k : ℕ ↦ method.meritFunction (method.iterate (φ k + 1)) (method.multiplier (φ k + 1)))
        atTop
        (nhds (lagrangeNewtonMeritFunction problem xStar lamStar)) := by
    -- Apply continuity of the merit function to the accumulating primal-dual subsequence.
    have hLimit :
        Tendsto
          (fun k : ℕ ↦
            lagrangeNewtonMeritFunction problem
              (method.iterate (φ k + 1))
              (method.multiplier (φ k + 1)))
          atTop
          (nhds (lagrangeNewtonMeritFunction problem xStar lamStar)) := by
      have hMeritContinuousAt :
          ContinuousAt
            (fun p : LagrangeNewtonPoint n × LagrangeNewtonMultiplier m ↦
              lagrangeNewtonMeritFunction problem p.1 p.2)
            (xStar, lamStar) :=
        hMeritContinuous.continuousAt
      change
        Tendsto
          ((fun p : LagrangeNewtonPoint n × LagrangeNewtonMultiplier m ↦
              lagrangeNewtonMeritFunction problem p.1 p.2) ∘
            fun k : ℕ ↦ (method.iterate (φ k + 1), method.multiplier (φ k + 1)))
          atTop
          (nhds (lagrangeNewtonMeritFunction problem xStar lamStar))
      simpa only [Function.comp, LagrangeNewtonMethod.primalDualIterate_eq] using
        hMeritContinuousAt.tendsto.comp hAccumulation
    simpa [hMeritFunctionEq] using hLimit
  have hStageMeritAntitone : Antitone stageMerit := by
    refine antitone_nat_of_succ_le fun k ↦ ?_
    have hNotTerminated : ¬ method.terminatedAt (k + 1) :=
      hAllStagesNotTerminated (k + 1) (Nat.succ_le_succ (Nat.zero_le _))
    have hSufficientDecrease :
        lagrangeNewtonSufficientDecrease
          method.meritFunction
          method.beta
          (method.iterate (k + 1))
          (method.multiplier (k + 1))
          (method.pointDirection (k + 1))
          (method.multiplierDirection (k + 1))
          (method.stepSizeAt (k + 1)) :=
      method.sufficientDecrease_at (Nat.succ_le_succ (Nat.zero_le _)) hNotTerminated
    have hPointUpdate :
        method.iterate (k + 2) =
          lagrangeNewtonTrialPoint
            (method.iterate (k + 1))
            (method.pointDirection (k + 1))
            (method.stepSizeAt (k + 1)) :=
      method.iterate_succ_eq_trialPoint (Nat.succ_le_succ (Nat.zero_le _)) hNotTerminated
    have hMultiplierUpdate :
        method.multiplier (k + 2) =
          lagrangeNewtonTrialMultiplier
            (method.multiplier (k + 1))
            (method.multiplierDirection (k + 1))
            (method.stepSizeAt (k + 1)) :=
      method.multiplier_succ_eq_trialMultiplier (Nat.succ_le_succ (Nat.zero_le _)) hNotTerminated
    have hCurrentMeritNonneg : 0 ≤ stageMerit k := by
      -- The recorded merit is a squared norm under `hMethod`.
      dsimp [stageMerit]
      rw [hMeritFunctionEq, lagrangeNewtonMeritFunction_eq]
      positivity
    have hStepNonneg : 0 ≤ method.stepSizeAt (k + 1) := by
      rw [LagrangeNewtonMethod.stepSizeAt_eq, lagrangeNewtonStepSize_eq]
      positivity
    have hDecrease :
        stageMerit (k + 1) ≤
          (1 - method.beta * method.stepSizeAt (k + 1)) * stageMerit k := by
      -- Rewrite the accepted trial point as the next stage iterate and multiplier.
      dsimp [stageMerit]
      rw [lagrangeNewtonSufficientDecrease_iff] at hSufficientDecrease
      simpa [hPointUpdate, hMultiplierUpdate, Nat.add_assoc] using hSufficientDecrease
    have hFactorBound :
        (1 - method.beta * method.stepSizeAt (k + 1)) * stageMerit k ≤ stageMerit k := by
      have hBetaStepNonneg : 0 ≤ method.beta * method.stepSizeAt (k + 1) :=
        mul_nonneg method.beta_mem.1.le hStepNonneg
      nlinarith
    exact hDecrease.trans hFactorBound
  -- An antitone real sequence has the same limit as any convergent subsequence.
  exact
    (tendsto_iff_tendsto_subseq_of_antitone hStageMeritAntitone hφ.tendsto_atTop).2
      hSubseqMerit

/-- Helper for Chapter12 Theorem 12.1.2: consecutive quartered step sizes differ by the factor
`4`, so once a stage has at least one quartering, the previous trial step is exactly four times
the accepted one. -/
lemma lagrangeNewtonStepSize_pred_eq_four_mul
    {q : ℕ} (hq : 0 < q) :
    lagrangeNewtonStepSize (q - 1) = 4 * lagrangeNewtonStepSize q := by
  let j : ℕ := q - 1
  have hpred_eq : q - 1 = j := rfl
  have hq_eq : q = j + 1 := by
    calc
      q = (q - 1).succ := by
        exact (Nat.succ_pred_eq_of_pos hq).symm
      _ = j + 1 := by simp [j, Nat.succ_eq_add_one]
  rw [hpred_eq, lagrangeNewtonStepSize_eq, lagrangeNewtonStepSize_eq, hq_eq, pow_succ]
  have hpow_ne : (4 : ℝ) ^ j ≠ 0 := by positivity
  field_simp [hpow_ne]

/-- Helper for Chapter12 Theorem 12.1.2: if the accumulation-point merit is positive, then the
accepted selected step sizes tend to `0`, so the previous quarter-step is eventually the rejected
trial size from the source contradiction `(12.1.17)`. -/
lemma selectedStepSize_tendsto_zero_of_positiveAccumulationMerit
    (problem : EqualityConstrainedProblem n m)
    (method :
      _root_.LagrangeNewtonMethod (LagrangeNewtonPoint n) (LagrangeNewtonMultiplier m))
    (hMethod :
      method.IsFor problem
        (fun x lam ↦ hessianMatrixAt (fun y ↦ problem.lagrangian y lam) x))
    {xStar : LagrangeNewtonPoint n}
    {lamStar : LagrangeNewtonMultiplier m}
    {φ : ℕ → ℕ}
    (hφ : StrictMono φ)
    (hAllStagesNotTerminated :
      ∀ j : ℕ, 1 ≤ j → ¬ method.terminatedAt j)
    (hMeritLimit :
      Tendsto
        (fun k : ℕ ↦ method.meritFunction (method.iterate (k + 1)) (method.multiplier (k + 1)))
        atTop
        (nhds (lagrangeNewtonMeritFunction problem xStar lamStar)))
    (hPositiveMerit : 0 < lagrangeNewtonMeritFunction problem xStar lamStar) :
    Tendsto (fun k : ℕ ↦ method.stepSizeAt (φ k + 1)) atTop (nhds 0) ∧
      ∀ᶠ k in atTop,
        ¬ lagrangeNewtonSufficientDecrease
          method.meritFunction
          method.beta
          (method.iterate (φ k + 1))
          (method.multiplier (φ k + 1))
          (method.pointDirection (φ k + 1))
          (method.multiplierDirection (φ k + 1))
          (4 * method.stepSizeAt (φ k + 1)) := by
  let selectedMerit :=
    fun k : ℕ ↦
      method.meritFunction (method.iterate (φ k + 1)) (method.multiplier (φ k + 1))
  let selectedNextMerit :=
    fun k : ℕ ↦
      method.meritFunction (method.iterate (φ k + 2)) (method.multiplier (φ k + 2))
  let selectedStep := fun k : ℕ ↦ method.stepSizeAt (φ k + 1)
  have hBetaPos : 0 < method.beta := method.beta_mem.1
  have hSelectedNotTerminated :
      ∀ k : ℕ, ¬ method.terminatedAt (φ k + 1) := by
    intro k
    exact hAllStagesNotTerminated (φ k + 1) (Nat.succ_le_succ (Nat.zero_le _))
  have hSelectedMerit :
      Tendsto selectedMerit atTop (nhds (lagrangeNewtonMeritFunction problem xStar lamStar)) := by
    change
      Tendsto
        ((fun j : ℕ ↦ method.meritFunction (method.iterate (j + 1)) (method.multiplier (j + 1))) ∘ φ)
        atTop
        (nhds (lagrangeNewtonMeritFunction problem xStar lamStar))
    exact hMeritLimit.comp hφ.tendsto_atTop
  have hShiftedSubsequence :
      Tendsto (fun k : ℕ ↦ φ k + 1) atTop atTop := by
    exact tendsto_atTop_mono (fun k ↦ Nat.le_add_right (φ k) 1) hφ.tendsto_atTop
  have hSelectedNextMerit :
      Tendsto selectedNextMerit atTop (nhds (lagrangeNewtonMeritFunction problem xStar lamStar)) := by
    change
      Tendsto
        ((fun j : ℕ ↦ method.meritFunction (method.iterate (j + 1)) (method.multiplier (j + 1))) ∘
          fun k : ℕ ↦ φ k + 1)
        atTop
        (nhds (lagrangeNewtonMeritFunction problem xStar lamStar))
    exact hMeritLimit.comp hShiftedSubsequence
  have hDiffTendstoZero :
      Tendsto (fun k : ℕ ↦ selectedMerit k - selectedNextMerit k) atTop (nhds 0) := by
    simpa using hSelectedMerit.sub hSelectedNextMerit
  have hSelectedMeritEventuallyLarge :
      ∀ᶠ k : ℕ in atTop,
        lagrangeNewtonMeritFunction problem xStar lamStar / 2 < selectedMerit k := by
    have hHalfLt : lagrangeNewtonMeritFunction problem xStar lamStar / 2 <
        lagrangeNewtonMeritFunction problem xStar lamStar := by
      nlinarith
    exact (tendsto_order.1 hSelectedMerit).1 _ hHalfLt
  have hSelectedStepNonneg :
      ∀ᶠ k : ℕ in atTop, 0 ≤ selectedStep k := by
    refine Filter.Eventually.of_forall fun k ↦ ?_
    dsimp [selectedStep]
    rw [LagrangeNewtonMethod.stepSizeAt_eq, lagrangeNewtonStepSize_eq]
    positivity
  have hSelectedStepBound :
      ∀ᶠ k : ℕ in atTop,
        selectedStep k ≤
          ((1 / (method.beta * (lagrangeNewtonMeritFunction problem xStar lamStar / 2))) *
            (selectedMerit k - selectedNextMerit k)) := by
    filter_upwards [hSelectedMeritEventuallyLarge] with k hkLarge
    have hSelectedDecrease :
        lagrangeNewtonSufficientDecrease
          method.meritFunction
          method.beta
          (method.iterate (φ k + 1))
          (method.multiplier (φ k + 1))
          (method.pointDirection (φ k + 1))
          (method.multiplierDirection (φ k + 1))
          (method.stepSizeAt (φ k + 1)) :=
      method.sufficientDecrease_at
        (Nat.succ_le_succ (Nat.zero_le _))
        (hSelectedNotTerminated k)
    have hPointUpdate :
        method.iterate (φ k + 2) =
          lagrangeNewtonTrialPoint
            (method.iterate (φ k + 1))
            (method.pointDirection (φ k + 1))
            (method.stepSizeAt (φ k + 1)) :=
      method.iterate_succ_eq_trialPoint
        (Nat.succ_le_succ (Nat.zero_le _))
        (hSelectedNotTerminated k)
    have hMultiplierUpdate :
        method.multiplier (φ k + 2) =
          lagrangeNewtonTrialMultiplier
            (method.multiplier (φ k + 1))
            (method.multiplierDirection (φ k + 1))
            (method.stepSizeAt (φ k + 1)) :=
      method.multiplier_succ_eq_trialMultiplier
        (Nat.succ_le_succ (Nat.zero_le _))
        (hSelectedNotTerminated k)
    have hStepNonneg : 0 ≤ selectedStep k := by
      dsimp [selectedStep]
      rw [LagrangeNewtonMethod.stepSizeAt_eq, lagrangeNewtonStepSize_eq]
      positivity
    have hDecrease :
        selectedNextMerit k ≤
          (1 - method.beta * selectedStep k) * selectedMerit k := by
      rw [lagrangeNewtonSufficientDecrease_iff] at hSelectedDecrease
      simpa [selectedMerit, selectedNextMerit, selectedStep, hPointUpdate, hMultiplierUpdate,
        Nat.add_assoc] using hSelectedDecrease
    have hDecreaseRearranged :
        method.beta * selectedStep k * selectedMerit k ≤
          selectedMerit k - selectedNextMerit k := by
      nlinarith
    have hHalfPos : 0 < lagrangeNewtonMeritFunction problem xStar lamStar / 2 := by
      linarith
    have hDenPos : 0 < method.beta * (lagrangeNewtonMeritFunction problem xStar lamStar / 2) := by
      exact mul_pos hBetaPos hHalfPos
    have hLowerBound :
        method.beta * (lagrangeNewtonMeritFunction problem xStar lamStar / 2) * selectedStep k ≤
          method.beta * selectedStep k * selectedMerit k := by
      have hScaled :
          selectedStep k * (lagrangeNewtonMeritFunction problem xStar lamStar / 2) ≤
            selectedStep k * selectedMerit k :=
        mul_le_mul_of_nonneg_left hkLarge.le hStepNonneg
      exact
        by simpa [mul_assoc, mul_left_comm, mul_comm] using
          mul_le_mul_of_nonneg_left hScaled hBetaPos.le
    have hCombined :
        method.beta * (lagrangeNewtonMeritFunction problem xStar lamStar / 2) * selectedStep k ≤
          selectedMerit k - selectedNextMerit k :=
      hLowerBound.trans hDecreaseRearranged
    have hMulBound :
        selectedStep k * (method.beta * (lagrangeNewtonMeritFunction problem xStar lamStar / 2)) ≤
          selectedMerit k - selectedNextMerit k := by
      simpa [mul_assoc, mul_left_comm, mul_comm] using hCombined
    have hDiv :=
      (le_div_iff₀ hDenPos).2 hMulBound
    dsimp [selectedStep, selectedMerit, selectedNextMerit] at hDiv ⊢
    simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hDiv
  have hMajorTendstoZero :
      Tendsto
        (fun k : ℕ ↦
          (1 / (method.beta * (lagrangeNewtonMeritFunction problem xStar lamStar / 2))) *
            (selectedMerit k - selectedNextMerit k))
        atTop
        (nhds 0) := by
    simpa using hDiffTendstoZero.const_mul
      (1 / (method.beta * (lagrangeNewtonMeritFunction problem xStar lamStar / 2)))
  have hSelectedStepTendstoZero :
      Tendsto selectedStep atTop (nhds 0) :=
    squeeze_zero' hSelectedStepNonneg hSelectedStepBound hMajorTendstoZero
  have hEventuallyQuartered :
      ∀ᶠ k : ℕ in atTop, 0 < method.quarteringCount (φ k + 1) := by
    have hEventuallySmall :
        ∀ᶠ k : ℕ in atTop, selectedStep k < 1 := by
      exact (tendsto_order.1 hSelectedStepTendstoZero).2 1 zero_lt_one
    filter_upwards [hEventuallySmall] with k hkSmall
    by_contra hNotPos
    have hQuarteringZero : method.quarteringCount (φ k + 1) = 0 :=
      Nat.eq_zero_of_not_pos hNotPos
    have hStepEqOne : selectedStep k = 1 := by
      dsimp [selectedStep]
      rw [LagrangeNewtonMethod.stepSizeAt_eq, hQuarteringZero, lagrangeNewtonStepSize_eq]
      norm_num
    linarith
  have hEventuallyRejectedPreviousQuarter :
      ∀ᶠ k : ℕ in atTop,
        ¬ lagrangeNewtonSufficientDecrease
          method.meritFunction
          method.beta
          (method.iterate (φ k + 1))
          (method.multiplier (φ k + 1))
          (method.pointDirection (φ k + 1))
          (method.multiplierDirection (φ k + 1))
          (4 * method.stepSizeAt (φ k + 1)) := by
    filter_upwards [hEventuallyQuartered] with k hkQuartered
    have hPredLt :
        method.quarteringCount (φ k + 1) - 1 < method.quarteringCount (φ k + 1) := by
      simpa [Nat.pred_eq_sub_one] using Nat.pred_lt (Nat.ne_of_gt hkQuartered)
    have hRejected :=
      method.minimal_quarteringCount
        (Nat.succ_le_succ (Nat.zero_le _))
        (hSelectedNotTerminated k)
        hPredLt
    simpa [LagrangeNewtonMethod.stepSizeAt_eq,
      lagrangeNewtonStepSize_pred_eq_four_mul hkQuartered] using hRejected
  exact ⟨by simpa [selectedStep] using hSelectedStepTendstoZero, hEventuallyRejectedPreviousQuarter⟩

/-- Helper for Chapter12 Theorem 12.1.2: at every selected active stage, the Step-2 direction
pair solves the source-facing residual equation `lagrangeNewtonDirectionEquation = 0` directly.
This is the normalization needed before any limit passage, and it avoids reopening the block KKT
matrix in the closing half of the theorem. -/
lemma selectedDirectionEquation_eq_zero
    (problem : EqualityConstrainedProblem n m)
    (method :
      _root_.LagrangeNewtonMethod (LagrangeNewtonPoint n) (LagrangeNewtonMultiplier m))
    (hMethod :
      method.IsFor problem
        (fun x lam ↦ hessianMatrixAt (fun y ↦ problem.lagrangian y lam) x))
    {φ : ℕ → ℕ}
    (hAllStagesNotTerminated :
      ∀ j : ℕ, 1 ≤ j → ¬ method.terminatedAt j)
    (k : ℕ) :
    lagrangeNewtonDirectionEquation problem
      (fun x lam ↦ hessianMatrixAt (fun y ↦ problem.lagrangian y lam) x)
      0
      (method.iterate (φ k + 1))
      (method.multiplier (φ k + 1))
      (method.pointDirection (φ k + 1))
      (method.multiplierDirection (φ k + 1)) = 0 := by
  have hNotTerminated : ¬ method.terminatedAt (φ k + 1) :=
    hAllStagesNotTerminated (φ k + 1) (Nat.succ_le_succ (Nat.zero_le _))
  have hSolve : method.solvesDirectionEquationAt (φ k + 1) :=
    method.directionsSolveEquation_at
      (Nat.succ_le_succ (Nat.zero_le _))
      hNotTerminated
  -- Read the owner-level Step-2 equation in the source-facing residual normalization.
  rw [LagrangeNewtonMethod.solvesDirectionEquationAt_iff,
    solvesLagrangeNewtonDirectionEquation_iff] at hSolve
  simpa [hMethod.directionEquation_eq, lagrangeNewtonDirectionEquation] using hSolve

/-- Helper for Chapter12 Theorem 12.1.2: any strict-mono refinement of the accumulating selected
primal-dual subsequence converges to the same accumulation point. This isolates the subsequence
bookkeeping from the later analytic contradiction. -/
lemma selectedPrimalDual_tendsto_along_refinement
    (method :
      _root_.LagrangeNewtonMethod (LagrangeNewtonPoint n) (LagrangeNewtonMultiplier m))
    {xStar : LagrangeNewtonPoint n}
    {lamStar : LagrangeNewtonMultiplier m}
    {φ ψ : ℕ → ℕ}
    (hψ : StrictMono ψ)
    (hAccumulation :
      Tendsto
        (fun k : ℕ ↦ method.primalDualIterate (φ k + 1))
        atTop
        (nhds (xStar, lamStar))) :
    Tendsto
      (fun k : ℕ ↦ method.primalDualIterate (φ (ψ k) + 1))
      atTop
      (nhds (xStar, lamStar)) := by
  -- Compose the original accumulation subsequence with the strict-mono refinement `ψ`.
  change
    Tendsto
      ((fun k : ℕ ↦ method.primalDualIterate (φ k + 1)) ∘ ψ)
      atTop
      (nhds (xStar, lamStar))
  simpa [Function.comp] using hAccumulation.comp hψ.tendsto_atTop

/-- Helper for Chapter12 Theorem 12.1.2: if the selected accepted step sizes tend to `0`, then
the rejected previous-quarter trial sizes also tend to `0` along any strict-mono refinement. -/
lemma selectedPreviousQuarterStep_tendsto_zero_along_refinement
    (method :
      _root_.LagrangeNewtonMethod (LagrangeNewtonPoint n) (LagrangeNewtonMultiplier m))
    {φ ψ : ℕ → ℕ}
    (hψ : StrictMono ψ)
    (hStep :
      Tendsto (fun k : ℕ ↦ method.stepSizeAt (φ k + 1)) atTop (nhds 0)) :
    Tendsto
      (fun k : ℕ ↦ 4 * method.stepSizeAt (φ (ψ k) + 1))
      atTop
      (nhds 0) := by
  -- First restrict the accepted step-size limit to the refinement, then scale by the fixed
  -- quartering factor `4`.
  simpa [Function.comp] using (hStep.comp hψ.tendsto_atTop).const_mul (4 : ℝ)

/-- Helper for Chapter12 Theorem 12.1.2: passing to a strict-mono refinement does not change the
exact selected Step-2 residual equation, because each refined index is still one of the already
proved selected active stages. -/
lemma selectedDirectionEquation_eq_zero_along_refinement
    (problem : EqualityConstrainedProblem n m)
    (method :
      _root_.LagrangeNewtonMethod (LagrangeNewtonPoint n) (LagrangeNewtonMultiplier m))
    (hMethod :
      method.IsFor problem
        (fun x lam ↦ hessianMatrixAt (fun y ↦ problem.lagrangian y lam) x))
    {φ ψ : ℕ → ℕ}
    (hAllStagesNotTerminated :
      ∀ j : ℕ, 1 ≤ j → ¬ method.terminatedAt j)
    (k : ℕ) :
    lagrangeNewtonDirectionEquation problem
      (fun x lam ↦ hessianMatrixAt (fun y ↦ problem.lagrangian y lam) x)
      0
      (method.iterate (φ (ψ k) + 1))
      (method.multiplier (φ (ψ k) + 1))
      (method.pointDirection (φ (ψ k) + 1))
      (method.multiplierDirection (φ (ψ k) + 1)) = 0 := by
  -- Reindex the already proved selected-stage equation along the refinement `ψ`.
  simpa using selectedDirectionEquation_eq_zero
    problem method hMethod hAllStagesNotTerminated (ψ k)

/-- Helper for Chapter12 Theorem 12.1.2: at every selected active stage, the Step-2 direction
pair solves the block KKT linear system with right-hand side given by the negative root
residual. This is the exact algebraic bridge from the owner-level direction equation to the
source matrix system `(12.1.18)`. -/
lemma selectedDirectionEquation_asKktSolve
    (problem : EqualityConstrainedProblem n m)
    (method :
      _root_.LagrangeNewtonMethod (LagrangeNewtonPoint n) (LagrangeNewtonMultiplier m))
    (hMethod :
      method.IsFor problem
        (fun x lam ↦ hessianMatrixAt (fun y ↦ problem.lagrangian y lam) x))
    {φ : ℕ → ℕ}
    (hAllStagesNotTerminated :
      ∀ j : ℕ, 1 ≤ j → ¬ method.terminatedAt j)
    (k : ℕ) :
    (method.kktMatrixAt problem
        (fun x lam ↦ hessianMatrixAt (fun y ↦ problem.lagrangian y lam) x)
        (φ k + 1)).mulVec
      (Sum.elim (method.pointDirection (φ k + 1)) (method.multiplierDirection (φ k + 1))) =
        Sum.elim
          (-(lagrangeNewtonRootResidual problem
              (method.iterate (φ k + 1))
              (method.multiplier (φ k + 1))).1)
          (lagrangeNewtonRootResidual problem
              (method.iterate (φ k + 1))
              (method.multiplier (φ k + 1))).2 := by
  have hNotTerminated : ¬ method.terminatedAt (φ k + 1) :=
    hAllStagesNotTerminated (φ k + 1) (Nat.succ_le_succ (Nat.zero_le _))
  have hDirectionEq :
      method.directionEquation
          (φ k + 1)
          (method.iterate (φ k + 1))
          (method.multiplier (φ k + 1))
          (method.pointDirection (φ k + 1))
          (method.multiplierDirection (φ k + 1)) = 0 := by
    -- The owner-level Step-2 equation gives the selected stage residual equation directly.
    simpa [LagrangeNewtonMethod.solvesDirectionEquationAt,
      solvesLagrangeNewtonDirectionEquation] using
      method.directionsSolveEquation_at
        (Nat.succ_le_succ (Nat.zero_le _))
        hNotTerminated
  rw [hMethod.directionEquation_eq] at hDirectionEq
  have hPrimalEq :
      (hessianMatrixAt
          (fun y ↦ problem.lagrangian y (method.multiplier (φ k + 1)))
          (method.iterate (φ k + 1))).mulVec
          (method.pointDirection (φ k + 1)).ofLp -
        (problem.constraintGradientMatrix (method.iterate (φ k + 1))).mulVec
          (method.multiplierDirection (φ k + 1)).ofLp =
          (-(lagrangeNewtonRootResidual problem
              (method.iterate (φ k + 1))
              (method.multiplier (φ k + 1))).1).ofLp := by
    -- Read the upper component of the residual equation coordinatewise and rearrange it.
    ext i
    have hfst_i := congrArg (fun z ↦ z.1 i) hDirectionEq
    have hfst_i' :
        (hessianMatrixAt
            (fun y ↦ problem.lagrangian y (method.multiplier (φ k + 1)))
            (method.iterate (φ k + 1))).mulVec
            (method.pointDirection (φ k + 1)).ofLp i -
          (problem.constraintGradientMatrix (method.iterate (φ k + 1))).mulVec
            (method.multiplierDirection (φ k + 1)).ofLp i =
          (-(lagrangeNewtonRootResidual problem
              (method.iterate (φ k + 1))
              (method.multiplier (φ k + 1))).1).ofLp i := by
      simp [lagrangeNewtonDirectionEquation, lagrangeNewtonRootResidual_eq,
        Matrix.toEuclideanLin_apply, sub_eq_add_neg, add_comm, add_left_comm, add_assoc] at hfst_i ⊢
      linarith
    exact hfst_i'
  have hDualEq :
      -(problem.constraintGradientMatrix (method.iterate (φ k + 1))).transpose.mulVec
          (method.pointDirection (φ k + 1)).ofLp =
        (lagrangeNewtonRootResidual problem
            (method.iterate (φ k + 1))
            (method.multiplier (φ k + 1))).2.ofLp := by
    -- The lower block is the linearized-feasibility equation `Aᵀ δx + c(x) = 0`.
    ext i
    have hsnd_i := congrArg (fun z ↦ z.2 i) hDirectionEq
    have hsnd_i' :
        (-(problem.constraintGradientMatrix (method.iterate (φ k + 1))).transpose.mulVec
            (method.pointDirection (φ k + 1)).ofLp) i =
          (lagrangeNewtonRootResidual problem
              (method.iterate (φ k + 1))
              (method.multiplier (φ k + 1))).2.ofLp i := by
      have hTransposeMulVec :
          ((problem.constraintGradientMatrix (method.iterate (φ k + 1))).transpose.mulVec
              (method.pointDirection (φ k + 1)).ofLp) i =
            ∑ x,
              (problem.constraintGradientMatrix (method.iterate (φ k + 1)) x i) *
                (method.pointDirection (φ k + 1)).ofLp x := by
        simp [Matrix.mulVec, dotProduct]
      simp [lagrangeNewtonDirectionEquation, lagrangeNewtonRootResidual_eq,
        EqualityConstrainedProblem.constraintLinearization_eq, Matrix.toEuclideanLin_apply,
        dotProduct] at hsnd_i ⊢
      rw [hTransposeMulVec]
      simp [EqualityConstrainedProblem.constraintGradientMatrix_apply]
      have hsnd_i_comm :
          problem.constraint i (method.iterate (φ k + 1)) +
              ∑ x,
                (gradient (problem.constraint i) (method.iterate (φ k + 1))).ofLp x *
                  (method.pointDirection (φ k + 1)).ofLp x = 0 := by
        simpa [mul_comm] using hsnd_i
      linarith
    exact hsnd_i'
  -- Package the primal and dual equations back into the block matrix identity.
  simpa [LagrangeNewtonMethod.kktMatrixAt_eq, EqualityConstrainedProblem.lagrangeNewtonKKTMatrix_eq,
    kktMatrix_eq] using
    (kktMatrix_mulVec_sumElim_iff
      (hessianMatrixAt
        (fun y ↦ problem.lagrangian y (method.multiplier (φ k + 1)))
        (method.iterate (φ k + 1)))
      (problem.constraintGradientMatrix (method.iterate (φ k + 1)))
      (-(lagrangeNewtonRootResidual problem
          (method.iterate (φ k + 1))
          (method.multiplier (φ k + 1))).1)
      (lagrangeNewtonRootResidual problem
          (method.iterate (φ k + 1))
          (method.multiplier (φ k + 1))).2
      (method.pointDirection (φ k + 1))
      (method.multiplierDirection (φ k + 1))).2 ⟨hPrimalEq, hDualEq⟩

/-- Helper for Chapter12 Theorem 12.1.2: once the selected direction pairs are known to have
bounded range, every further strict-mono refinement admits a convergent subsubsequence. This
packages the compactness step separately from the inverse-bound estimate. -/
lemma selectedDirections_hasClusterPointAlong_of_bounded
    (method :
      _root_.LagrangeNewtonMethod (LagrangeNewtonPoint n) (LagrangeNewtonMultiplier m))
    {φ : ℕ → ℕ}
    (hDirectionBounded :
      Bornology.IsBounded
        (Set.range
          (fun k : ℕ ↦
            (method.pointDirection (φ k + 1), method.multiplierDirection (φ k + 1)))))
    {ψ : ℕ → ℕ}
    (hψ : StrictMono ψ) :
    ∃ χ : ℕ → ℕ, ∃ δBar : LagrangeNewtonPoint n × LagrangeNewtonMultiplier m,
      StrictMono χ ∧
        Tendsto
          (fun k : ℕ ↦
            (method.pointDirection (φ (ψ (χ k)) + 1),
              method.multiplierDirection (φ (ψ (χ k)) + 1)))
          atTop
          (nhds δBar) := by
  let selectedDirections : ℕ → LagrangeNewtonPoint n × LagrangeNewtonMultiplier m :=
    fun k : ℕ ↦
      (method.pointDirection (φ k + 1), method.multiplierDirection (φ k + 1))
  have hBoundedAlong :
      Bornology.IsBounded (Set.range (selectedDirections ∘ ψ)) :=
    hDirectionBounded.subset <| by
      rintro _ ⟨k, rfl⟩
      exact ⟨ψ k, rfl⟩
  -- Apply Bolzano-Weierstrass to the bounded refined direction sequence.
  obtain ⟨δBar, _hδBarClosure, χ, hχ, hχTendsto⟩ :=
    tendsto_subseq_of_bounded hBoundedAlong
      (fun k : ℕ ↦ by exact ⟨k, rfl⟩)
  refine ⟨χ, δBar, hχ, ?_⟩
  convert hχTendsto using 1
  funext k
  rfl

/-- Helper for Chapter12 Theorem 12.1.2: on `ℝ^q`, a uniform coordinate bound implies a global
Euclidean bound via the transported `ℓ₁` norm. This is the stable way to turn coordinate control
of the direction components into the bounded product-range needed for compactness. -/
lemma euclideanNorm_le_card_mul_of_coord_le
    {q : ℕ} {x : EuclideanSpace ℝ (Fin q)} {C : ℝ}
    (hC : 0 ≤ C)
    (hcoord : ∀ i : Fin q, ‖x i‖ ≤ C) :
    ‖x‖ ≤ (q : ℝ) * C := by
  -- Replace the Euclidean norm by the transported `ℓ₁` norm and then bound each summand.
  calc
    ‖x‖ ≤ ‖x‖₁ := EuclideanSpace.norm_le_l1Norm x
    _ = ∑ i, |x i| := by rw [← EuclideanSpace.l1Norm_eq, EuclideanSpace.l1Norm_eq_sum_abs]
    _ ≤ ∑ _ : Fin q, C := by
      refine Finset.sum_le_sum ?_
      intro i hi
      simpa [Real.norm_eq_abs] using hcoord i
    _ = (q : ℝ) * C := by simp

/-- Helper for Chapter12 Theorem 12.1.2: if every entry of `v` is bounded by `C`, then every
entry of `A.mulVec v` is bounded by the dimension times the elementwise matrix norm of `A` times
`C`. This matches the exact matrix norm used in `HasUniformlyBoundedKKTInverse`, so no
`ℓ₂`-operator conversion is required. -/
lemma matrixMulVec_coord_bound_of_entrywiseNorm
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) {v : ι → ℝ} {C : ℝ}
    (hC : 0 ≤ C)
    (hv : ∀ j : ι, ‖v j‖ ≤ C)
    (i : ι) :
    ‖A.mulVec v i‖ ≤ (Fintype.card ι : ℝ) * ‖A‖ * C := by
  -- Expand the matrix-vector product coordinatewise and bound each summand by the entrywise norm.
  calc
    ‖A.mulVec v i‖ = ‖∑ j, A i j * v j‖ := by
      simp [Matrix.mulVec, dotProduct]
    _ ≤ ∑ j, ‖A i j * v j‖ := norm_sum_le _ _
    _ ≤ ∑ _ : ι, ‖A‖ * C := by
      refine Finset.sum_le_sum ?_
      intro j hj
      have hEntry : ‖A i j‖ ≤ ‖A‖ :=
        Matrix.norm_entry_le_entrywise_sup_norm A
      calc
        ‖A i j * v j‖ = ‖A i j‖ * ‖v j‖ := norm_mul _ _
        _ ≤ ‖A‖ * C := by
          nlinarith [hEntry, hv j, norm_nonneg (A i j), norm_nonneg (v j), hC, norm_nonneg A]
    _ = (Fintype.card ι : ℝ) * ‖A‖ * C := by
      simp [mul_assoc]

/-- Helper for Chapter12 Theorem 12.1.2: the uniformly bounded inverse KKT matrices force the
selected Newton direction pairs to have bounded range along the accumulation subsequence. This
isolates the boundedness/compactness step from the later limit-equation and descent arguments. -/
lemma selectedDirections_bounded
    (problem : EqualityConstrainedProblem n m)
    (method :
      _root_.LagrangeNewtonMethod (LagrangeNewtonPoint n) (LagrangeNewtonMultiplier m))
    (hMethod :
      method.IsFor problem
        (fun x lam ↦ hessianMatrixAt (fun y ↦ problem.lagrangian y lam) x))
    (hObjectiveC2 : ContDiff ℝ 2 problem.objective)
    (hConstraintC2 : ∀ i : Fin m, ContDiff ℝ 2 (problem.constraint i))
    (hBoundedInverse :
      method.HasUniformlyBoundedSourceKKTInverse problem
        (fun x lam ↦ hessianMatrixAt (fun y ↦ problem.lagrangian y lam) x))
    {xStar : LagrangeNewtonPoint n}
    {lamStar : LagrangeNewtonMultiplier m}
    {φ : ℕ → ℕ}
    (hφ : StrictMono φ)
    (hAllStagesNotTerminated :
      ∀ j : ℕ, 1 ≤ j → ¬ method.terminatedAt j)
    (hAccumulation :
      Tendsto
        (fun k : ℕ ↦ method.primalDualIterate (φ k + 1))
        atTop
        (nhds (xStar, lamStar))) :
    Bornology.IsBounded
      (Set.range
        (fun k : ℕ ↦
          (method.pointDirection (φ k + 1), method.multiplierDirection (φ k + 1)))) := by
  rw [LagrangeNewtonMethod.hasUniformlyBoundedSourceKKTInverse_iff] at hBoundedInverse
  rcases hBoundedInverse with ⟨inverseBound, hInverseBoundNonneg, hInverseBound⟩
  let selectedMerit : ℕ → ℝ :=
    fun k : ℕ ↦
      lagrangeNewtonMeritFunction problem
        (method.iterate (φ k + 1))
        (method.multiplier (φ k + 1))
  let selectedResidual : ℕ → LagrangeNewtonPoint n × LagrangeNewtonMultiplier m :=
    fun k : ℕ ↦
      lagrangeNewtonRootResidual problem
        (method.iterate (φ k + 1))
        (method.multiplier (φ k + 1))
  let selectedResidualStack : ℕ → Fin n ⊕ Fin m → ℝ :=
    fun k : ℕ ↦ Sum.elim (-(selectedResidual k).1.ofLp) (selectedResidual k).2.ofLp
  let selectedDirectionStack : ℕ → Fin n ⊕ Fin m → ℝ :=
    fun k : ℕ ↦
      Sum.elim
        (method.pointDirection (φ k + 1)).ofLp
        (method.multiplierDirection (φ k + 1)).ofLp
  have hMeritLimit :
      Tendsto
        (fun k : ℕ ↦ method.meritFunction (method.iterate (k + 1)) (method.multiplier (k + 1)))
        atTop
        (nhds (lagrangeNewtonMeritFunction problem xStar lamStar)) :=
    meritSequence_tendstoAccumulationMerit
      problem method hMethod hObjectiveC2 hConstraintC2 hφ hAllStagesNotTerminated hAccumulation
  have hSelectedMerit :
      Tendsto selectedMerit atTop (nhds (lagrangeNewtonMeritFunction problem xStar lamStar)) := by
    -- Restrict the already identified merit limit to the chosen accumulation subsequence.
    convert hMeritLimit.comp hφ.tendsto_atTop using 1
    funext k
    simp [selectedMerit, Function.comp, hMethod.meritFunction_eq]
  have hSelectedMeritBounded :
      Bornology.IsBounded (Set.range selectedMerit) :=
    Metric.isBounded_range_of_tendsto selectedMerit hSelectedMerit
  rcases (Metric.isBounded_iff_subset_closedBall (0 : ℝ)).1 hSelectedMeritBounded with
    ⟨meritBound, hMeritBoundRange⟩
  let residualScalarBound : ℝ := meritBound + 1
  let directionCoordBound : ℝ := (n + m : ℝ) * inverseBound * residualScalarBound
  let pairBound : ℝ := max ((n : ℝ) * directionCoordBound) ((m : ℝ) * directionCoordBound)
  have hMeritBoundNonneg : 0 ≤ meritBound := by
    have hMem : selectedMerit 0 ∈ Metric.closedBall (0 : ℝ) meritBound :=
      hMeritBoundRange ⟨0, rfl⟩
    have hDist :
        dist (selectedMerit 0) (0 : ℝ) ≤ meritBound := by
      simpa [Metric.mem_closedBall] using hMem
    exact le_trans (by positivity) hDist
  have hResidualScalarBoundNonneg : 0 ≤ residualScalarBound := by
    dsimp [residualScalarBound]
    linarith
  have hDirectionCoordBoundNonneg : 0 ≤ directionCoordBound := by
    dsimp [directionCoordBound]
    positivity
  have hResidualNormBound :
      ∀ k : ℕ, ‖WithLp.toLp 2 (selectedResidual k)‖ ≤ residualScalarBound := by
    intro k
    have hMem : selectedMerit k ∈ Metric.closedBall (0 : ℝ) meritBound :=
      hMeritBoundRange ⟨k, rfl⟩
    have hMeritLe : selectedMerit k ≤ meritBound := by
      have hAbs : |selectedMerit k| ≤ meritBound := by
        simpa [Metric.mem_closedBall, Real.dist_eq] using hMem
      have hMeritNonneg : 0 ≤ selectedMerit k := by
        dsimp [selectedMerit]
        rw [lagrangeNewtonMeritFunction_eq]
        positivity
      simpa [abs_of_nonneg hMeritNonneg] using hAbs
    have hNormSqLe : ‖WithLp.toLp 2 (selectedResidual k)‖ ^ (2 : ℕ) ≤ meritBound := by
      simpa [selectedMerit, selectedResidual, lagrangeNewtonMeritFunction_eq] using hMeritLe
    dsimp [residualScalarBound]
    nlinarith [hNormSqLe, norm_nonneg (WithLp.toLp 2 (selectedResidual k)), hMeritBoundNonneg]
  have hResidualCoordBound :
      ∀ k : ℕ, ∀ i : Fin n ⊕ Fin m, ‖selectedResidualStack k i‖ ≤ residualScalarBound := by
    intro k i
    cases i with
    | inl i =>
        have hCoord :
            ‖(WithLp.toLp 2 (selectedResidual k)).fst i‖ ≤
              ‖(WithLp.toLp 2 (selectedResidual k)).fst‖ := by
          simpa using PiLp.norm_apply_le ((WithLp.toLp 2 (selectedResidual k)).fst) i
        have hPair :
            ‖(WithLp.toLp 2 (selectedResidual k)).fst‖ ≤ ‖WithLp.toLp 2 (selectedResidual k)‖ :=
          WithLp.norm_fst_le (LagrangeNewtonPoint n) (WithLp.toLp 2 (selectedResidual k))
        simpa [selectedResidualStack] using hCoord.trans (hPair.trans (hResidualNormBound k))
    | inr i =>
        have hCoord :
            ‖(WithLp.toLp 2 (selectedResidual k)).snd i‖ ≤
              ‖(WithLp.toLp 2 (selectedResidual k)).snd‖ := by
          simpa using PiLp.norm_apply_le ((WithLp.toLp 2 (selectedResidual k)).snd) i
        have hPair :
            ‖(WithLp.toLp 2 (selectedResidual k)).snd‖ ≤ ‖WithLp.toLp 2 (selectedResidual k)‖ :=
          WithLp.norm_snd_le (LagrangeNewtonPoint n) (WithLp.toLp 2 (selectedResidual k))
        simpa [selectedResidualStack] using hCoord.trans (hPair.trans (hResidualNormBound k))
  have hDirectionCoordBound :
      ∀ k : ℕ, ∀ i : Fin n ⊕ Fin m, ‖selectedDirectionStack k i‖ ≤ directionCoordBound := by
    intro k
    let A :=
      method.kktMatrixAt problem
        (fun x lam ↦ hessianMatrixAt (fun y ↦ problem.lagrangian y lam) x)
        (φ k + 1)
    have hOne : 1 ≤ φ k + 1 := Nat.succ_le_succ (Nat.zero_le _)
    have hSourceEq :
        method.sourceKktMatrixAt problem
            (fun x lam ↦ hessianMatrixAt (fun y ↦ problem.lagrangian y lam) x)
            (φ k + 1) = A := by
      simpa [A] using
        LagrangeNewtonMethod.sourceKktMatrixAt_eq_kktMatrixAt_of_no_termination
          method
          problem
          (fun x lam ↦ hessianMatrixAt (fun y ↦ problem.lagrangian y lam) x)
          hAllStagesNotTerminated
          (φ k + 1)
    rcases hInverseBound (φ k + 1) hOne with ⟨hSourceAUnit, hSourceAInvNorm⟩
    have hAUnit : IsUnit A := by
      simpa [hSourceEq] using hSourceAUnit
    have hAInvNorm : ‖A⁻¹‖ ≤ inverseBound := by
      simpa [hSourceEq] using hSourceAInvNorm
    have hADetUnit : IsUnit A.det :=
      (Matrix.isUnit_iff_isUnit_det A).1 hAUnit
    have hSolve :
        A.mulVec (selectedDirectionStack k) = selectedResidualStack k := by
      simpa [A, selectedDirectionStack, selectedResidualStack] using
        selectedDirectionEquation_asKktSolve problem method hMethod hAllStagesNotTerminated k
    have hDirectionStackEq :
        selectedDirectionStack k = A⁻¹.mulVec (selectedResidualStack k) := by
      apply (Matrix.mulVec_injective_of_isUnit hAUnit)
      calc
        A.mulVec (selectedDirectionStack k) = selectedResidualStack k := hSolve
        _ = (1 : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ).mulVec (selectedResidualStack k) := by
          symm
          exact Matrix.one_mulVec (selectedResidualStack k)
        _ = (A * A⁻¹).mulVec (selectedResidualStack k) := by
          rw [Matrix.mul_nonsing_inv A hADetUnit]
        _ = A.mulVec (A⁻¹.mulVec (selectedResidualStack k)) := by
          symm
          rw [Matrix.mulVec_mulVec]
    intro i
    calc
      ‖selectedDirectionStack k i‖ = ‖(A⁻¹).mulVec (selectedResidualStack k) i‖ := by
        rw [hDirectionStackEq]
      _ ≤ (n + m : ℝ) * ‖A⁻¹‖ * residualScalarBound := by
        simpa [Fintype.card_sum, mul_assoc] using
          matrixMulVec_coord_bound_of_entrywiseNorm
            A⁻¹
            hResidualScalarBoundNonneg
            (hResidualCoordBound k)
            i
      _ ≤ (n + m : ℝ) * inverseBound * residualScalarBound := by
        gcongr
      _ = directionCoordBound := rfl
  -- Package the componentwise Euclidean bounds into a bounded closed ball in the product space.
  refine (Metric.isBounded_iff_subset_closedBall (0 : LagrangeNewtonPoint n × LagrangeNewtonMultiplier m)).2 ?_
  refine ⟨pairBound, ?_⟩
  rintro _ ⟨k, rfl⟩
  have hPointNorm :
      ‖method.pointDirection (φ k + 1)‖ ≤ (n : ℝ) * directionCoordBound := by
    refine
      euclideanNorm_le_card_mul_of_coord_le
        hDirectionCoordBoundNonneg ?_ |>.trans ?_
    · intro i
      have hCoord :
          ‖(method.pointDirection (φ k + 1)).ofLp i‖ ≤ directionCoordBound := by
        simpa [selectedDirectionStack] using hDirectionCoordBound k (Sum.inl i)
      simpa using hCoord
    · simp
  have hMultiplierNorm :
      ‖method.multiplierDirection (φ k + 1)‖ ≤ (m : ℝ) * directionCoordBound := by
    refine
      euclideanNorm_le_card_mul_of_coord_le
        hDirectionCoordBoundNonneg ?_ |>.trans ?_
    · intro i
      have hCoord :
          ‖(method.multiplierDirection (φ k + 1)).ofLp i‖ ≤ directionCoordBound := by
        simpa [selectedDirectionStack] using hDirectionCoordBound k (Sum.inr i)
      simpa using hCoord
    · simp
  have hPairNorm :
      ‖(method.pointDirection (φ k + 1), method.multiplierDirection (φ k + 1))‖ ≤ pairBound := by
    rw [Prod.norm_def]
    exact max_le_iff.mpr ⟨hPointNorm.trans (le_max_left _ _), hMultiplierNorm.trans (le_max_right _ _)⟩
  simpa [Metric.mem_closedBall, dist_eq_norm, pairBound] using hPairNorm

/-- Helper for Chapter12 Theorem 12.1.2: the Jacobian action
`Matrix.toEuclideanLin (problem.constraintGradientMatrix x) lam` is the multiplier-weighted sum
of the equality-constraint gradients. This explicit formula is used in the fixed-ray residual
derivative computation. -/
lemma constraintGradientMatrix_mul_eq_constraintGradientCombination
    (problem : EqualityConstrainedProblem n m)
    (x : LagrangeNewtonPoint n)
    (lam : LagrangeNewtonMultiplier m) :
    Matrix.toEuclideanLin (problem.constraintGradientMatrix x) lam =
      problem.constraintGradientCombination x lam := by
  -- Compare both vectors coordinatewise after unfolding the matrix action and the gradient sum.
  ext row
  simp [EqualityConstrainedProblem.constraintGradientCombination_eq,
    EqualityConstrainedProblem.constraintGradientMatrix_apply,
    Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, mul_comm]

/-- Helper for Chapter12 Theorem 12.1.2: under the global `C²` hypotheses, the equality-constrained
Lagrangian gradient is the stationarity residual `∇ f(x) - A(x) λ`. This keeps the later
derivative argument on the concrete Chapter 12 objects instead of the imported zero-set bridge. -/
lemma gradientLagrangian_eq_stationarityResidual
    (problem : EqualityConstrainedProblem n m)
    (x : LagrangeNewtonPoint n)
    (lam : LagrangeNewtonMultiplier m)
    (hObjectiveC2 : ContDiff ℝ 2 problem.objective)
    (hConstraintC2 : ∀ i : Fin m, ContDiff ℝ 2 (problem.constraint i)) :
    gradient (fun y : LagrangeNewtonPoint n ↦ problem.lagrangian y lam) x =
      gradient problem.objective x -
        Matrix.toEuclideanLin (problem.constraintGradientMatrix x) lam := by
  -- Route correction: transport the Chapter 8 Euclidean Lagrangian-gradient identity back to the
  -- native Chapter 12 equality-constrained owners before using it in the residual derivative.
  have hToLp : ContDiffAt ℝ 2 (WithLp.toLp 2 : (Fin n → ℝ) → LagrangeNewtonPoint n) x.ofLp :=
    PiLp.contDiff_toLp.contDiffAt
  let penalty := problem.toStandardPenaltyProblem
  let constrained := penalty.toConstrainedOptimizationProblem
  have hBridgeData :
      ContDiffAt ℝ 2 constrained.objective x.ofLp ∧
        ∀ i, ContDiffAt ℝ 2 (constrained.constraint i) x.ofLp := by
    constructor
    · -- The transported objective is the source objective precomposed with the linear `toLp` map.
      change ContDiffAt ℝ 2 (problem.objective ∘ WithLp.toLp 2) x.ofLp
      simpa [Function.comp, StandardPenaltyProblem.toConstrainedOptimizationProblem] using
        hObjectiveC2.contDiffAt.comp x.ofLp hToLp
    · intro i
      -- Each transported equality constraint is the original constraint along the same bridge.
      change ContDiffAt ℝ 2 (problem.constraint i ∘ WithLp.toLp 2) x.ofLp
      simpa [Function.comp, StandardPenaltyProblem.toConstrainedOptimizationProblem] using
        (hConstraintC2 i).contDiffAt.comp x.ofLp hToLp
  have hObjectiveDiff :
      DifferentiableAt ℝ constrained.objective x.ofLp :=
    hBridgeData.1.differentiableAt (by norm_num)
  have hConstraintGradients :
      constrained.HasConstraintGradientsAt x.ofLp := by
    intro i
    exact (hBridgeData.2 i).differentiableAt (by norm_num)
  have hGradientEq :=
    ConstrainedOptimizationProblem.gradient_euclideanLagrangian_eq_objective_sub_sum
      constrained x.ofLp lam.ofLp hObjectiveDiff hConstraintGradients
  have hEuclideanObjective :
      constrained.euclideanObjective = problem.objective := by
    funext y
    rfl
  have hEuclideanConstraint :
      ∀ i : Fin m,
        constrained.euclideanConstraint i = problem.constraint i := by
    intro i
    funext y
    rfl
  rw [hEuclideanObjective] at hGradientEq
  simp_rw [hEuclideanConstraint] at hGradientEq
  have hEuclideanLagrangian :
      constrained.euclideanLagrangian lam.ofLp =
        fun y : LagrangeNewtonPoint n ↦ problem.lagrangian y lam := by
    funext y
    have hcoord : WithLp.toLp 2 ((EuclideanSpace.equiv (Fin n) ℝ) y) = y := by
      ext i
      rfl
    -- Expand the Euclidean Lagrangian once and rewrite it back to the equality-only owners.
    rw [ConstrainedOptimizationProblem.euclideanLagrangian_apply,
      ConstrainedOptimizationProblem.lagrangian_eq, EqualityConstrainedProblem.lagrangian_eq]
    simpa [constrained, penalty, StandardPenaltyProblem.toConstrainedOptimizationProblem,
      EqualityConstrainedProblem.toStandardPenaltyProblem, hcoord]
  rw [hEuclideanLagrangian] at hGradientEq
  -- The final rewrite replaces the Chapter 8 gradient sum by the Chapter 12 Jacobian action.
  simpa [EqualityConstrainedProblem.toStandardPenaltyProblem,
    EqualityConstrainedProblem.lagrangian_eq,
    EqualityConstrainedProblem.constraintGradientCombination_eq,
    constraintGradientMatrix_mul_eq_constraintGradientCombination]
    using hGradientEq

/-- Helper for Chapter12 Theorem 12.1.2: at a `C²` point, the gradient of a scalar function has
Fréchet derivative given by the Hessian matrix viewed as a Euclidean linear map. -/
lemma gradient_hasFDerivAt_hessianMatrix
    {f : LagrangeNewtonPoint n → ℝ}
    {x : LagrangeNewtonPoint n}
    (hC2 : ContDiffAt ℝ 2 f x) :
    HasFDerivAt (gradient f)
      ((Matrix.toEuclideanCLM :
          Matrix (Fin n) (Fin n) ℝ ≃⋆ₐ[ℝ]
            LagrangeNewtonPoint n →L[ℝ] LagrangeNewtonPoint n)
        (hessianMatrixAt f x))
      x := by
  let e' : StrongDual ℝ (LagrangeNewtonPoint n) ≃L[ℝ] LagrangeNewtonPoint n :=
    (InnerProductSpace.toDual ℝ (LagrangeNewtonPoint n)).symm.toContinuousLinearEquiv
  -- Differentiate `fderiv ℝ f` once and transport it through the Riesz isomorphism for `gradient`.
  have hFDerivC1 : ContDiffAt ℝ 1 (fderiv ℝ f) x :=
    hC2.fderiv_right (by norm_num)
  have hfd : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) x) x :=
    hFDerivC1.differentiableAt (by norm_num) |>.hasFDerivAt
  have hgrad := by
    simpa [gradient, Function.comp, e'] using ((e'.hasFDerivAt).comp x hfd)
  have hclmEq :
      ((Matrix.toEuclideanCLM :
          Matrix (Fin n) (Fin n) ℝ ≃⋆ₐ[ℝ]
            LagrangeNewtonPoint n →L[ℝ] LagrangeNewtonPoint n)
        (hessianMatrixAt f x)) =
        fderiv ℝ (gradient f) x := by
    rw [toEuclideanCLM_hessianMatrixAt, hessianAt]
  have htarget :
      (e'.toContinuousLinearMap ∘SL fderiv ℝ (fderiv ℝ f) x) =
        ((Matrix.toEuclideanCLM :
            Matrix (Fin n) (Fin n) ℝ ≃⋆ₐ[ℝ]
              LagrangeNewtonPoint n →L[ℝ] LagrangeNewtonPoint n)
          (hessianMatrixAt f x)) := by
      exact
      (show fderiv ℝ (gradient f) x = _ from
        (show HasFDerivAt (gradient f) _ x from hgrad).fderiv).symm.trans hclmEq.symm
  simpa using (show HasFDerivAt (gradient f) _ x from hgrad).congr_fderiv htarget

/-- Helper for Chapter12 Theorem 12.1.2: evaluating the Hessian operator on a direction agrees
with applying the Euclidean Hessian matrix to that direction. -/
lemma hessianAt_apply_eq_toEuclideanLin_hessianMatrixAt
    {f : LagrangeNewtonPoint n → ℝ}
    {x d : LagrangeNewtonPoint n} :
    hessianAt f x d = Matrix.toEuclideanLin (hessianMatrixAt f x) d := by
  -- Unfold the matrix Hessian once, then cancel the bundled Euclidean linear equivalence.
  unfold hessianMatrixAt
  rw [← Matrix.coe_toEuclideanCLM_eq_toEuclideanLin]
  simp

/-- Helper for Chapter12 Theorem 12.1.2: for a `C²` scalar function, the Hessian action
`(x, d) ↦ hessianMatrixAt f x • d` is continuous on the product of base points and directions.
This packages the Hessian transport into one reusable owner before returning to the Step-2
equation limit. -/
lemma hessianAction_continuous
    {f : LagrangeNewtonPoint n → ℝ}
    (hC2 : ContDiff ℝ 2 f) :
    Continuous
      (fun p : LagrangeNewtonPoint n × LagrangeNewtonPoint n ↦
        Matrix.toEuclideanLin (hessianMatrixAt f p.1) p.2) := by
  refine continuous_iff_continuousAt.2 ?_
  intro p
  have hHessianContAt :
      ContinuousAt (fun x : LagrangeNewtonPoint n ↦ hessianAt f x) p.1 := by
    -- A `C²` scalar function has continuous Hessian operator field on the whole space.
    simpa [hessianAt] using
      (continuousAt_gradientFDeriv_of_contDiffOn
        (D := Set.univ) f isOpen_univ hC2.contDiffOn (by simp : p.1 ∈ Set.univ))
  have hApplyContAt :
      ContinuousAt
        (fun q : LagrangeNewtonPoint n × LagrangeNewtonPoint n ↦ hessianAt f q.1 q.2)
        p := by
    -- Compose the continuous Hessian field with the second coordinate evaluation.
    have hFieldContAt :
        ContinuousAt
          (fun q : LagrangeNewtonPoint n × LagrangeNewtonPoint n ↦ hessianAt f q.1)
          p :=
      hHessianContAt.comp continuousAt_fst
    simpa using hFieldContAt.clm_apply continuousAt_snd
  -- Return from the canonical Hessian operator owner to the Euclidean matrix action.
  rw [show
      (fun q : LagrangeNewtonPoint n × LagrangeNewtonPoint n ↦
        Matrix.toEuclideanLin (hessianMatrixAt f q.1) q.2) =
      (fun q : LagrangeNewtonPoint n × LagrangeNewtonPoint n ↦ hessianAt f q.1 q.2) by
        funext q
        exact
          (hessianAt_apply_eq_toEuclideanLin_hessianMatrixAt (f := f) (x := q.1) (d := q.2)).symm]
  exact hApplyContAt

/-- Helper for Chapter12 Theorem 12.1.2: along an affine ray `t ↦ x + t • d`, the derivative of
`gradient f` at `t = 0` is the Hessian action `hessianMatrixAt f x • d`. -/
lemma gradientAlongRay_hasDerivAt_hessianAction
    {f : LagrangeNewtonPoint n → ℝ}
    {x d : LagrangeNewtonPoint n}
    (hC2 : ContDiffAt ℝ 2 f x) :
    HasDerivAt
      (fun t : ℝ ↦ gradient f (x + t • d))
      (Matrix.toEuclideanLin (hessianMatrixAt f x) d)
      0 := by
  have hRay : HasDerivAt (fun t : ℝ ↦ x + t • d) d 0 := by
    -- The affine ray has derivative equal to its fixed direction.
    simpa [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const d).const_add x
  have hGradient :
      HasFDerivAt (gradient f) (hessianAt f x) x := by
    -- Normalize the Fréchet derivative to the canonical Hessian operator before composing.
    simpa [toEuclideanCLM_hessianMatrixAt] using
      gradient_hasFDerivAt_hessianMatrix hC2
  have hGradientAtRayBase :
      HasFDerivAt (gradient f) (hessianAt f x) ((fun t : ℝ ↦ x + t • d) 0) := by
    simpa using hGradient
  have hComp :
      HasDerivAt
        ((gradient f) ∘ fun t : ℝ ↦ x + t • d)
        ((hessianAt f x) d)
        0 :=
    hGradientAtRayBase.comp_hasDerivAt (0 : ℝ) hRay
  -- Compose the Hessian Fréchet derivative with the affine ray and normalize the matrix action.
  change
    HasDerivAt
      ((gradient f) ∘ fun t : ℝ ↦ x + t • d)
      (Matrix.toEuclideanLin (hessianMatrixAt f x) d)
      0
  simpa [hessianAt_apply_eq_toEuclideanLin_hessianMatrixAt] using hComp

/-- Helper for Chapter12 Theorem 12.1.2: if `g` is continuous at `0`, then the scalar-multiplied
ray `t ↦ t • g t` has derivative `g 0` at `0`. This is the exact calculus bridge needed for the
varying-multiplier contribution in the residual derivative. -/
lemma hasDerivAt_id_smul_of_continuousAt
    {E : Type*}
    [NormedAddCommGroup E]
    [NormedSpace ℝ E]
    {g : ℝ → E}
    (hg : ContinuousAt g 0) :
    HasDerivAt (fun t : ℝ ↦ t • g t) (g 0) 0 := by
  -- Identify the slope with `g t` off `t = 0`, then use continuity of `g` at the origin.
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have hSlope :
      Filter.EventuallyEq
        (nhdsWithin (0 : ℝ) ({0}ᶜ))
        (fun t : ℝ ↦
          t⁻¹ • (((0 : ℝ) + t) • g ((0 : ℝ) + t) - (0 : ℝ) • g 0))
        g := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht0 : t ≠ 0 := by
      simpa using ht
    simp [ht0]
  exact Tendsto.congr' hSlope.symm (hg.tendsto.mono_left nhdsWithin_le_nhds)

/-- Helper for Chapter12 Theorem 12.1.2: fixing the multiplier `lam`, the Lagrangian Hessian
action splits into the objective Hessian action minus the multiplier-weighted sum of the
constraint Hessian actions. This is the stable normal form for the upper Step-2 block when
transporting selected equations to the accumulation quadruple. -/
lemma lagrangianHessianAction_eq
    (problem : EqualityConstrainedProblem n m)
    (x : LagrangeNewtonPoint n)
    (lam : LagrangeNewtonMultiplier m)
    (d : LagrangeNewtonPoint n)
    (hObjectiveC2 : ContDiff ℝ 2 problem.objective)
    (hConstraintC2 : ∀ i : Fin m, ContDiff ℝ 2 (problem.constraint i)) :
    Matrix.toEuclideanLin
        (hessianMatrixAt (fun y : LagrangeNewtonPoint n ↦ problem.lagrangian y lam) x)
        d =
      Matrix.toEuclideanLin (hessianMatrixAt problem.objective x) d -
        ∑ i : Fin m, lam i • Matrix.toEuclideanLin (hessianMatrixAt (problem.constraint i) x) d := by
  let lagrangianGrad : LagrangeNewtonPoint n → LagrangeNewtonPoint n :=
    fun y : LagrangeNewtonPoint n ↦
      gradient (fun z : LagrangeNewtonPoint n ↦ problem.lagrangian z lam) y
  let constraintGradSum : LagrangeNewtonPoint n → LagrangeNewtonPoint n :=
    ∑ i : Fin m, fun y : LagrangeNewtonPoint n ↦ lam i • gradient (problem.constraint i) y
  let rhsGrad : LagrangeNewtonPoint n → LagrangeNewtonPoint n :=
    (fun y : LagrangeNewtonPoint n ↦ gradient problem.objective y) - constraintGradSum
  have hGradEq : lagrangianGrad = rhsGrad := by
    -- Normalize the frozen-multiplier Lagrangian gradient to the finite weighted sum of
    -- objective and constraint gradients.
    funext y
    simp [lagrangianGrad, rhsGrad, constraintGradSum, gradientLagrangian_eq_stationarityResidual,
      constraintGradientMatrix_mul_eq_constraintGradientCombination,
      EqualityConstrainedProblem.constraintGradientCombination_eq, hObjectiveC2, hConstraintC2]
  have hLagC2 : ContDiff ℝ 2 (fun y : LagrangeNewtonPoint n ↦ problem.lagrangian y lam) := by
    -- The frozen-multiplier Lagrangian inherits global `C²` regularity from the source data.
    have hConstraintSumC2 :
        ContDiff ℝ 2 (fun y : LagrangeNewtonPoint n ↦ ∑ i : Fin m, lam i * problem.constraint i y) := by
      refine ContDiff.sum fun i _ ↦ ?_
      exact contDiff_const.mul (hConstraintC2 i)
    simpa [EqualityConstrainedProblem.lagrangian_eq] using hObjectiveC2.sub hConstraintSumC2
  have hLagFDeriv :
      HasFDerivAt lagrangianGrad
        ((Matrix.toEuclideanCLM : Matrix (Fin n) (Fin n) ℝ ≃⋆ₐ[ℝ]
          LagrangeNewtonPoint n →L[ℝ] LagrangeNewtonPoint n)
          (hessianMatrixAt (fun y : LagrangeNewtonPoint n ↦ problem.lagrangian y lam) x))
        x := by
    -- Differentiate the canonical frozen-multiplier Lagrangian gradient directly.
    simpa [lagrangianGrad] using
      gradient_hasFDerivAt_hessianMatrix
        (f := fun y : LagrangeNewtonPoint n ↦ problem.lagrangian y lam)
        (x := x)
        hLagC2.contDiffAt
  have hConstraintSumFDeriv :
      HasFDerivAt constraintGradSum
        (∑ i : Fin m,
          lam i •
            ((Matrix.toEuclideanCLM : Matrix (Fin n) (Fin n) ℝ ≃⋆ₐ[ℝ]
              LagrangeNewtonPoint n →L[ℝ] LagrangeNewtonPoint n)
              (hessianMatrixAt (problem.constraint i) x)))
        x := by
    -- Differentiate the finite multiplier-weighted sum of constraint gradients termwise.
    simpa [constraintGradSum] using
      (HasFDerivAt.sum (u := Finset.univ)
        (A := fun i : Fin m => fun y : LagrangeNewtonPoint n ↦ lam i • gradient (problem.constraint i) y)
        (A' := fun i : Fin m => lam i •
          ((Matrix.toEuclideanCLM : Matrix (Fin n) (Fin n) ℝ ≃⋆ₐ[ℝ]
            LagrangeNewtonPoint n →L[ℝ] LagrangeNewtonPoint n)
            (hessianMatrixAt (problem.constraint i) x)))
        (x := x)
        (by
          intro i _
          exact
            (gradient_hasFDerivAt_hessianMatrix
              (f := problem.constraint i)
              (x := x)
              (hConstraintC2 i).contDiffAt).const_smul (lam i)))
  have hRhsFDeriv :
      HasFDerivAt rhsGrad
        (((Matrix.toEuclideanCLM : Matrix (Fin n) (Fin n) ℝ ≃⋆ₐ[ℝ]
            LagrangeNewtonPoint n →L[ℝ] LagrangeNewtonPoint n)
            (hessianMatrixAt problem.objective x)) -
          ∑ i : Fin m,
            lam i •
              ((Matrix.toEuclideanCLM : Matrix (Fin n) (Fin n) ℝ ≃⋆ₐ[ℝ]
                LagrangeNewtonPoint n →L[ℝ] LagrangeNewtonPoint n)
                (hessianMatrixAt (problem.constraint i) x)))
        x := by
    -- Assemble the objective Hessian action and the constraint Hessian sum into one derivative.
    simpa [rhsGrad] using
      (gradient_hasFDerivAt_hessianMatrix
        (f := problem.objective)
        (x := x)
        hObjectiveC2.contDiffAt).sub hConstraintSumFDeriv
  have hLagFDeriv' :
      HasFDerivAt rhsGrad
        ((Matrix.toEuclideanCLM : Matrix (Fin n) (Fin n) ℝ ≃⋆ₐ[ℝ]
          LagrangeNewtonPoint n →L[ℝ] LagrangeNewtonPoint n)
          (hessianMatrixAt (fun y : LagrangeNewtonPoint n ↦ problem.lagrangian y lam) x))
        x := by
    -- Transport the frozen-multiplier Lagrangian derivative to the normalized gradient owner.
    exact hLagFDeriv.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ by
      simpa [hGradEq] using rfl)
  have hCLMEq :
      ((Matrix.toEuclideanCLM : Matrix (Fin n) (Fin n) ℝ ≃⋆ₐ[ℝ]
          LagrangeNewtonPoint n →L[ℝ] LagrangeNewtonPoint n)
          (hessianMatrixAt (fun y : LagrangeNewtonPoint n ↦ problem.lagrangian y lam) x)) =
        (((Matrix.toEuclideanCLM : Matrix (Fin n) (Fin n) ℝ ≃⋆ₐ[ℝ]
            LagrangeNewtonPoint n →L[ℝ] LagrangeNewtonPoint n)
            (hessianMatrixAt problem.objective x)) -
          ∑ i : Fin m,
            lam i •
              ((Matrix.toEuclideanCLM : Matrix (Fin n) (Fin n) ℝ ≃⋆ₐ[ℝ]
                LagrangeNewtonPoint n →L[ℝ] LagrangeNewtonPoint n)
                (hessianMatrixAt (problem.constraint i) x))) := by
    -- The two derivative computations identify the same Hessian operator.
    exact hLagFDeriv'.unique hRhsFDeriv
  -- Evaluate the operator identity on the chosen direction and return to matrix actions.
  simpa [hessianAt_apply_eq_toEuclideanLin_hessianMatrixAt] using
    congrArg (fun T : LagrangeNewtonPoint n →L[ℝ] LagrangeNewtonPoint n ↦ T d) hCLMEq

/-- Helper for Chapter12 Theorem 12.1.2: the full Step-2 residual map is continuous on the
canonical quadruple owner `((x, λ), (δx, δλ))`. This avoids reopening the KKT blocks when
transporting the exact selected equations to the accumulation quadruple. -/
lemma lagrangeNewtonDirectionEquation_continuous
    (problem : EqualityConstrainedProblem n m)
    (hObjectiveC2 : ContDiff ℝ 2 problem.objective)
    (hConstraintC2 : ∀ i : Fin m, ContDiff ℝ 2 (problem.constraint i)) :
    Continuous
      (fun q :
        (LagrangeNewtonPoint n × LagrangeNewtonMultiplier m) ×
          (LagrangeNewtonPoint n × LagrangeNewtonMultiplier m) ↦
        lagrangeNewtonDirectionEquation problem
          (fun x lam ↦ hessianMatrixAt (fun y ↦ problem.lagrangian y lam) x)
          0
          q.1.1
          q.1.2
          q.2.1
          q.2.2) := by
  let baseLam :
      ((LagrangeNewtonPoint n × LagrangeNewtonMultiplier m) ×
          (LagrangeNewtonPoint n × LagrangeNewtonMultiplier m)) →
        (LagrangeNewtonPoint n × LagrangeNewtonMultiplier m) :=
    fun q ↦ q.1
  let baseDir :
      ((LagrangeNewtonPoint n × LagrangeNewtonMultiplier m) ×
          (LagrangeNewtonPoint n × LagrangeNewtonMultiplier m)) →
        (LagrangeNewtonPoint n × LagrangeNewtonPoint n) :=
    fun q ↦ (q.1.1, q.2.1)
  let constraintMul :
      ((LagrangeNewtonPoint n × LagrangeNewtonMultiplier m) ×
          (LagrangeNewtonPoint n × LagrangeNewtonMultiplier m)) →
        (LagrangeNewtonPoint n × LagrangeNewtonMultiplier m) :=
    fun q ↦ (q.1.1, q.2.2)
  have hBaseX :
      Continuous
        (fun q :
          (LagrangeNewtonPoint n × LagrangeNewtonMultiplier m) ×
            (LagrangeNewtonPoint n × LagrangeNewtonMultiplier m) ↦
          q.1.1) :=
    continuous_fst.comp continuous_fst
  have hDirX :
      Continuous
        (fun q :
          (LagrangeNewtonPoint n × LagrangeNewtonMultiplier m) ×
            (LagrangeNewtonPoint n × LagrangeNewtonMultiplier m) ↦
          q.2.1) :=
    continuous_fst.comp continuous_snd
  have hDirLam :
      Continuous
        (fun q :
          (LagrangeNewtonPoint n × LagrangeNewtonMultiplier m) ×
            (LagrangeNewtonPoint n × LagrangeNewtonMultiplier m) ↦
          q.2.2) :=
    continuous_snd.comp continuous_snd
  have hBaseLam : Continuous baseLam := by
    -- The primal-dual base owner is just the first projection of the quadruple.
    exact continuous_fst
  have hBaseDir : Continuous baseDir := by
    -- The Hessian-action owner keeps only the base point and primal direction.
    exact hBaseX.prodMk hDirX
  have hConstraintMul : Continuous constraintMul := by
    -- The Jacobian action for `δλ` depends on the base point and multiplier direction only.
    exact hBaseX.prodMk hDirLam
  have hObjectiveHessian :
      Continuous
        (fun q :
          (LagrangeNewtonPoint n × LagrangeNewtonMultiplier m) ×
            (LagrangeNewtonPoint n × LagrangeNewtonMultiplier m) ↦
          Matrix.toEuclideanLin (hessianMatrixAt problem.objective q.1.1) q.2.1) := by
    -- Transport the objective Hessian action through the `(x, δx)` owner only once.
    convert (hessianAction_continuous hObjectiveC2).comp hBaseDir using 1
    funext q
    simp [baseDir]
  have hConstraintHessianSum :
      Continuous
        (fun q :
          (LagrangeNewtonPoint n × LagrangeNewtonMultiplier m) ×
            (LagrangeNewtonPoint n × LagrangeNewtonMultiplier m) ↦
          ∑ i : Fin m,
            q.1.2 i •
              Matrix.toEuclideanLin (hessianMatrixAt (problem.constraint i) q.1.1) q.2.1) := by
    -- Sum the multiplier-weighted constraint Hessian actions coordinatewise on the same owner.
    refine continuous_finsetSum _ fun i _ ↦ ?_
    have hMultiplierCoord :
        Continuous
          (fun q :
            (LagrangeNewtonPoint n × LagrangeNewtonMultiplier m) ×
              (LagrangeNewtonPoint n × LagrangeNewtonMultiplier m) ↦
            q.1.2 i) := by
      exact
        (PiLp.continuous_apply 2 (fun _ : Fin m ↦ ℝ) i).comp
          (by continuity)
    have hConstraintHessian :
        Continuous
          (fun q :
            (LagrangeNewtonPoint n × LagrangeNewtonMultiplier m) ×
              (LagrangeNewtonPoint n × LagrangeNewtonMultiplier m) ↦
            Matrix.toEuclideanLin (hessianMatrixAt (problem.constraint i) q.1.1) q.2.1) := by
      -- Each constraint Hessian action uses the same `(x, δx)` owner as the objective term.
      convert (hessianAction_continuous (hConstraintC2 i)).comp hBaseDir using 1
      funext q
      simp [baseDir]
    exact hMultiplierCoord.smul hConstraintHessian
  have hLagrangianHessian :
      Continuous
        (fun q :
          (LagrangeNewtonPoint n × LagrangeNewtonMultiplier m) ×
            (LagrangeNewtonPoint n × LagrangeNewtonMultiplier m) ↦
          Matrix.toEuclideanLin
            (hessianMatrixAt (fun y ↦ problem.lagrangian y q.1.2) q.1.1)
            q.2.1) := by
    have hRewrite :
        (fun q :
          (LagrangeNewtonPoint n × LagrangeNewtonMultiplier m) ×
            (LagrangeNewtonPoint n × LagrangeNewtonMultiplier m) ↦
          Matrix.toEuclideanLin
            (hessianMatrixAt (fun y ↦ problem.lagrangian y q.1.2) q.1.1)
            q.2.1) =
          (fun q :
            (LagrangeNewtonPoint n × LagrangeNewtonMultiplier m) ×
              (LagrangeNewtonPoint n × LagrangeNewtonMultiplier m) ↦
            Matrix.toEuclideanLin (hessianMatrixAt problem.objective q.1.1) q.2.1 -
              ∑ i : Fin m,
                q.1.2 i •
                  Matrix.toEuclideanLin (hessianMatrixAt (problem.constraint i) q.1.1) q.2.1) := by
      -- Normalize the frozen-multiplier Hessian once before taking limits.
      funext q
      simpa using
        lagrangianHessianAction_eq problem q.1.1 q.1.2 q.2.1 hObjectiveC2 hConstraintC2
    rw [hRewrite]
    exact hObjectiveHessian.sub hConstraintHessianSum
  have hConstraintAction :
      Continuous
        (fun q :
          (LagrangeNewtonPoint n × LagrangeNewtonMultiplier m) ×
            (LagrangeNewtonPoint n × LagrangeNewtonMultiplier m) ↦
          Matrix.toEuclideanLin (problem.constraintGradientMatrix q.1.1) q.2.2) := by
    -- The Jacobian action in the `δλ` block is already available as a continuous pair map.
    convert (constraintGradientAction_continuous problem hConstraintC2).comp hConstraintMul using 1
    funext q
    simp [constraintMul]
  have hRootResidualFirst :
      Continuous
        (fun q :
          (LagrangeNewtonPoint n × LagrangeNewtonMultiplier m) ×
            (LagrangeNewtonPoint n × LagrangeNewtonMultiplier m) ↦
          gradient problem.objective q.1.1 -
            Matrix.toEuclideanLin (problem.constraintGradientMatrix q.1.1) q.1.2) := by
    -- Project the upper stationarity residual block from the continuous root-residual owner.
    have hRootResidualFirstRaw :
        Continuous
          (fun q :
            (LagrangeNewtonPoint n × LagrangeNewtonMultiplier m) ×
              (LagrangeNewtonPoint n × LagrangeNewtonMultiplier m) ↦
            (lagrangeNewtonRootResidual problem q.1.1 q.1.2).1) := by
      convert
        continuous_fst.comp
          ((lagrangeNewtonRootResidual_continuous problem hObjectiveC2 hConstraintC2).comp
            hBaseLam) using 1
      funext q
      simp [baseLam]
    simpa [lagrangeNewtonRootResidual_eq] using hRootResidualFirstRaw
  have hConstraintMatrixOnBase :
      Continuous
        (fun q :
          (LagrangeNewtonPoint n × LagrangeNewtonMultiplier m) ×
            (LagrangeNewtonPoint n × LagrangeNewtonMultiplier m) ↦
          problem.constraintGradientMatrix q.1.1) := by
    -- Restrict the Jacobian matrix field to the base-point owner `x`.
    exact (constraintGradientMatrix_continuous problem hConstraintC2).comp (by continuity)
  have hConstraintTranspose :
      Continuous
        (fun q :
          (LagrangeNewtonPoint n × LagrangeNewtonMultiplier m) ×
            (LagrangeNewtonPoint n × LagrangeNewtonMultiplier m) ↦
          (problem.constraintGradientMatrix q.1.1).transpose) := by
    -- Matrix transposition is coordinatewise, so continuity is inherited entrywise.
    refine continuous_pi fun row ↦ ?_
    refine continuous_pi fun col ↦ ?_
    simpa [Matrix.transpose] using hConstraintMatrixOnBase.matrix_elem col row
  have hConstraintTransposeAction :
      Continuous
        (fun q :
          (LagrangeNewtonPoint n × LagrangeNewtonMultiplier m) ×
            (LagrangeNewtonPoint n × LagrangeNewtonMultiplier m) ↦
          WithLp.toLp 2
            (((problem.constraintGradientMatrix q.1.1).transpose).mulVec
              (WithLp.ofLp q.2.1))) := by
    have hMulVec :
        Continuous
          (fun q :
            (LagrangeNewtonPoint n × LagrangeNewtonMultiplier m) ×
              (LagrangeNewtonPoint n × LagrangeNewtonMultiplier m) ↦
            ((problem.constraintGradientMatrix q.1.1).transpose).mulVec
              (WithLp.ofLp q.2.1)) := by
      -- Evaluate the transposed Jacobian on the primal direction and repackage to `ℓ²`.
      exact
        Continuous.matrix_mulVec
          hConstraintTranspose
          ((PiLp.continuous_ofLp 2 (fun _ : Fin n ↦ ℝ)).comp (by continuity))
    exact (PiLp.continuous_toLp 2 (fun _ : Fin m ↦ ℝ)).comp hMulVec
  have hConstraintVector :
      Continuous
        (fun q :
          (LagrangeNewtonPoint n × LagrangeNewtonMultiplier m) ×
            (LagrangeNewtonPoint n × LagrangeNewtonMultiplier m) ↦
          problem.constraintVector q.1.1) := by
    -- The lower root-residual block is exactly the constraint vector `c(x)`.
    exact
      continuous_snd.comp
        ((lagrangeNewtonRootResidual_continuous problem hObjectiveC2 hConstraintC2).comp
          hBaseLam)
  have hLower :
      Continuous
        (fun q :
          (LagrangeNewtonPoint n × LagrangeNewtonMultiplier m) ×
            (LagrangeNewtonPoint n × LagrangeNewtonMultiplier m) ↦
          WithLp.toLp 2 fun i : Fin m ↦
            problem.constraintLinearization q.1.1 q.2.1 i) := by
    have hRewrite :
        (fun q :
          (LagrangeNewtonPoint n × LagrangeNewtonMultiplier m) ×
            (LagrangeNewtonPoint n × LagrangeNewtonMultiplier m) ↦
          WithLp.toLp 2 fun i : Fin m ↦
            problem.constraintLinearization q.1.1 q.2.1 i) =
          (fun q :
            (LagrangeNewtonPoint n × LagrangeNewtonMultiplier m) ×
              (LagrangeNewtonPoint n × LagrangeNewtonMultiplier m) ↦
            problem.constraintVector q.1.1 +
              WithLp.toLp 2
                (((problem.constraintGradientMatrix q.1.1).transpose).mulVec
                  (WithLp.ofLp q.2.1))) := by
      -- Normalize the lower Step-2 block to `c(x) + A(x)ᵀ δx`.
      funext q
      ext i
      simp [EqualityConstrainedProblem.constraintLinearization_eq,
        EqualityConstrainedProblem.constraintVector,
        EqualityConstrainedProblem.constraintGradientMatrix_apply,
        Matrix.mulVec, Matrix.transpose, dotProduct, add_comm, add_left_comm, add_assoc,
        mul_comm]
    rw [hRewrite]
    exact hConstraintVector.add hConstraintTransposeAction
  have hUpper :
      Continuous
        (fun q :
          (LagrangeNewtonPoint n × LagrangeNewtonMultiplier m) ×
            (LagrangeNewtonPoint n × LagrangeNewtonMultiplier m) ↦
          Matrix.toEuclideanLin
              (hessianMatrixAt (fun y ↦ problem.lagrangian y q.1.2) q.1.1)
              q.2.1 -
            Matrix.toEuclideanLin (problem.constraintGradientMatrix q.1.1) q.2.2 +
              (gradient problem.objective q.1.1 -
                Matrix.toEuclideanLin (problem.constraintGradientMatrix q.1.1) q.1.2)) :=
    (hLagrangianHessian.sub hConstraintAction).add hRootResidualFirst
  -- Assemble the upper and lower residual blocks back into the exact Step-2 owner.
  simpa [lagrangeNewtonDirectionEquation] using hUpper.prodMk hLower

/-- Helper for Chapter12 Theorem 12.1.2: the extracted direction limit satisfies the limiting
source Step-2 equation `(12.1.18)`. This packages the transport of the exact selected-stage
equations to the accumulation quadruple. -/
lemma selectedLimitDirectionEquation_eq_zero
    (problem : EqualityConstrainedProblem n m)
    (method :
      _root_.LagrangeNewtonMethod (LagrangeNewtonPoint n) (LagrangeNewtonMultiplier m))
    (hMethod :
      method.IsFor problem
        (fun x lam ↦ hessianMatrixAt (fun y ↦ problem.lagrangian y lam) x))
    (hObjectiveC2 : ContDiff ℝ 2 problem.objective)
    (hConstraintC2 : ∀ i : Fin m, ContDiff ℝ 2 (problem.constraint i))
    {φ χ : ℕ → ℕ}
    {xStar : LagrangeNewtonPoint n}
    {lamStar : LagrangeNewtonMultiplier m}
    {δBar : LagrangeNewtonPoint n × LagrangeNewtonMultiplier m}
    (hAccumulationAlongχ :
      Tendsto
        (fun k : ℕ ↦ method.primalDualIterate (φ (χ k) + 1))
        atTop
        (nhds (xStar, lamStar)))
    (hSelectedDirectionSubseq :
      Tendsto
        (fun k : ℕ ↦
          (method.pointDirection (φ (χ k) + 1),
            method.multiplierDirection (φ (χ k) + 1)))
        atTop
        (nhds δBar))
    (hSelectedDirectionEqAlongχ :
      ∀ k : ℕ,
        lagrangeNewtonDirectionEquation problem
          (fun x lam ↦ hessianMatrixAt (fun y ↦ problem.lagrangian y lam) x)
          0
          (method.iterate (φ (χ k) + 1))
          (method.multiplier (φ (χ k) + 1))
          (method.pointDirection (φ (χ k) + 1))
          (method.multiplierDirection (φ (χ k) + 1)) = 0) :
    lagrangeNewtonDirectionEquation problem
      (fun x lam ↦ hessianMatrixAt (fun y ↦ problem.lagrangian y lam) x)
      0
      xStar
      lamStar
      δBar.1
      δBar.2 = 0 := by
  let selectedQuad :
      ℕ →
        (LagrangeNewtonPoint n × LagrangeNewtonMultiplier m) ×
          (LagrangeNewtonPoint n × LagrangeNewtonMultiplier m) :=
    fun k ↦
      ( method.primalDualIterate (φ (χ k) + 1)
      , (method.pointDirection (φ (χ k) + 1), method.multiplierDirection (φ (χ k) + 1)) )
  let directionResidual :
      ((LagrangeNewtonPoint n × LagrangeNewtonMultiplier m) ×
          (LagrangeNewtonPoint n × LagrangeNewtonMultiplier m)) →
        (LagrangeNewtonPoint n × LagrangeNewtonMultiplier m) :=
    fun q ↦
      lagrangeNewtonDirectionEquation problem
        (fun x lam ↦ hessianMatrixAt (fun y ↦ problem.lagrangian y lam) x)
        0
        q.1.1
        q.1.2
        q.2.1
        q.2.2
  have hSelectedQuad :
      Tendsto selectedQuad atTop (nhds ((xStar, lamStar), δBar)) := by
    -- Package the accumulating primal-dual pair and the convergent direction pair on one owner.
    have hSelectedQuadProd :
        Tendsto
          (fun k : ℕ ↦
            (method.primalDualIterate (φ (χ k) + 1),
              (method.pointDirection (φ (χ k) + 1), method.multiplierDirection (φ (χ k) + 1))))
          atTop
          (nhds (xStar, lamStar) ×ˢ nhds δBar) :=
      hAccumulationAlongχ.prodMk hSelectedDirectionSubseq
    simpa [selectedQuad, nhds_prod_eq] using hSelectedQuadProd
  have hResidualLimit :
      Tendsto
        (fun k : ℕ ↦ directionResidual (selectedQuad k))
        atTop
        (nhds (directionResidual ((xStar, lamStar), δBar))) := by
    -- Push the same-filter quadruple limit through the stabilized Step-2 continuity interface.
    have hDirectionResidualContinuous : Continuous directionResidual := by
      simpa [directionResidual] using
        lagrangeNewtonDirectionEquation_continuous problem hObjectiveC2 hConstraintC2
    have hDirectionResidualTendsto :
        Tendsto directionResidual (nhds ((xStar, lamStar), δBar))
          (nhds (directionResidual ((xStar, lamStar), δBar))) := by
      exact
        (show ContinuousAt directionResidual ((xStar, lamStar), δBar) from
          hDirectionResidualContinuous.continuousAt).tendsto
    exact hDirectionResidualTendsto.comp hSelectedQuad
  have hResidualZero :
      Tendsto
        (fun k : ℕ ↦ directionResidual (selectedQuad k))
        atTop
        (nhds (0 : LagrangeNewtonPoint n × LagrangeNewtonMultiplier m)) := by
    -- Every selected stage solves the exact Step-2 equation, so the residual sequence is
    -- literally the constant zero sequence.
    have hEventuallyZero :
        (fun k : ℕ ↦ directionResidual (selectedQuad k)) =ᶠ[atTop] fun _ : ℕ ↦ 0 := by
      filter_upwards with k
      simpa [directionResidual, selectedQuad, LagrangeNewtonMethod.primalDualIterate_eq] using
        hSelectedDirectionEqAlongχ k
    exact Tendsto.congr' hEventuallyZero.symm tendsto_const_nhds
  -- The same residual sequence has both limits, so the accumulation quadruple satisfies the
  -- limiting Step-2 equation.
  exact tendsto_nhds_unique hResidualLimit hResidualZero

/-- Helper for Chapter12 Theorem 12.1.2: along the affine primal ray `t ↦ x + t • δx`, the
constraint vector has derivative equal to the Jacobian action `A(x)ᵀ δx` packaged back into the
canonical multiplier space. This isolates the lower residual block from the upper
Lagrangian-gradient calculus. -/
lemma constraintVectorAlongRay_hasDerivAt
    (problem : EqualityConstrainedProblem n m)
    (hConstraintC2 : ∀ i : Fin m, ContDiff ℝ 2 (problem.constraint i))
    {x : LagrangeNewtonPoint n}
    {δx : LagrangeNewtonPoint n} :
    HasDerivAt
      (fun t : ℝ ↦ problem.constraintVector (x + t • δx))
      (WithLp.toLp 2 fun i : Fin m ↦
        dotProduct δx.ofLp (gradient (problem.constraint i) x).ofLp)
      0 := by
  have hRay : HasDerivAt (fun t : ℝ ↦ x + t • δx) δx 0 := by
    -- The affine primal ray has derivative equal to the fixed direction `δx`.
    simpa [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const δx).const_add x
  have hLowerCoordinateDerivative :
      HasDerivAt
        (fun t : ℝ ↦ fun i : Fin m ↦ problem.constraint i (x + t • δx))
        (fun i : Fin m ↦
          dotProduct δx (@gradient ℝ (LagrangeNewtonPoint n) _ _ _ _ (problem.constraint i) x))
        0 := by
    -- Differentiate each constraint coordinate along the affine ray and repackage by `pi`.
    rw [hasDerivAt_pi]
    intro i
    have hConstraintGradient :
        HasGradientAt (problem.constraint i) (gradient (problem.constraint i) x) x :=
      ((hConstraintC2 i).contDiffAt.differentiableAt (by norm_num)).hasGradientAt
    have hConstraintGradientAtRayBase :
        HasFDerivAt
          (problem.constraint i)
          ((InnerProductSpace.toDual ℝ (LagrangeNewtonPoint n)
              (gradient (problem.constraint i) x)))
          ((fun t : ℝ ↦ x + t • δx) 0) := by
      simpa using hConstraintGradient.hasFDerivAt
    have hComp :
        HasDerivAt
          ((problem.constraint i) ∘ fun t : ℝ ↦ x + t • δx)
          ((InnerProductSpace.toDual ℝ (LagrangeNewtonPoint n)
              (gradient (problem.constraint i) x)) δx)
          0 :=
      hConstraintGradientAtRayBase.comp_hasDerivAt (0 : ℝ) hRay
    have hDerivEq :
        ((InnerProductSpace.toDual ℝ (LagrangeNewtonPoint n)
            (gradient (problem.constraint i) x)) δx) =
          dotProduct δx.ofLp (gradient (problem.constraint i) x).ofLp := by
      rw [InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_eq_star_dotProduct]
      simp only [star_trivial]
    convert hComp.congr_deriv hDerivEq using 1
    funext t
    rfl
  have hToLp :
      HasFDerivAt
        (WithLp.toLp 2 : (Fin m → ℝ) → LagrangeNewtonMultiplier m)
        ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m ↦ ℝ)).symm.toContinuousLinearMap)
        (fun i : Fin m ↦ problem.constraint i x) := by
    simpa using
      (PiLp.hasFDerivAt_toLp 2 (fun i : Fin m ↦ problem.constraint i x) :
        HasFDerivAt
          (WithLp.toLp 2 : (Fin m → ℝ) → LagrangeNewtonMultiplier m)
          ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m ↦ ℝ)).symm.toContinuousLinearMap)
          (fun i : Fin m ↦ problem.constraint i x))
  have hToLpAtRayBase :
      HasFDerivAt
        (WithLp.toLp 2 : (Fin m → ℝ) → LagrangeNewtonMultiplier m)
        ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m ↦ ℝ)).symm.toContinuousLinearMap)
        ((fun t : ℝ ↦ fun i : Fin m ↦ problem.constraint i (x + t • δx)) 0) := by
    simpa using hToLp
  -- Compose the coordinate derivative with the canonical `WithLp.toLp` packaging.
  change
    HasDerivAt
      (((WithLp.toLp 2 : (Fin m → ℝ) → LagrangeNewtonMultiplier m) ∘
        fun t : ℝ ↦ fun i : Fin m ↦ problem.constraint i (x + t • δx)))
      (WithLp.toLp 2 fun i : Fin m ↦
        dotProduct δx.ofLp (gradient (problem.constraint i) x).ofLp)
      0
  simpa using
    hToLpAtRayBase.comp_hasDerivAt (0 : ℝ) hLowerCoordinateDerivative

/-- Helper for Chapter12 Theorem 12.1.2: along the affine primal-dual ray
`t ↦ (x + t • δx, λ + t • δλ)`, the upper residual block differentiates to the fixed-multiplier
Lagrangian Hessian action minus the Jacobian action on `δλ`. This separates the stable
Lagrangian-gradient derivative from the varying-multiplier transport term. -/
lemma rootResidualUpperBlock_hasDerivAt
    (problem : EqualityConstrainedProblem n m)
    (hObjectiveC2 : ContDiff ℝ 2 problem.objective)
    (hConstraintC2 : ∀ i : Fin m, ContDiff ℝ 2 (problem.constraint i))
    {x : LagrangeNewtonPoint n}
    {lam : LagrangeNewtonMultiplier m}
    {δx : LagrangeNewtonPoint n}
    {δlam : LagrangeNewtonMultiplier m} :
    HasDerivAt
      (fun t : ℝ ↦
        (lagrangeNewtonRootResidual problem (x + t • δx) (lam + t • δlam)).1)
      (Matrix.toEuclideanLin
          (hessianMatrixAt (fun y ↦ problem.lagrangian y lam) x) δx -
        Matrix.toEuclideanLin (problem.constraintGradientMatrix x) δlam)
      0 := by
  have hGradientAlongRay :
      HasDerivAt
        (fun t : ℝ ↦ gradient (fun y : LagrangeNewtonPoint n ↦ problem.lagrangian y lam) (x + t • δx))
        (Matrix.toEuclideanLin
          (hessianMatrixAt (fun y ↦ problem.lagrangian y lam) x) δx)
        0 := by
    -- Differentiate the fixed-multiplier Lagrangian gradient along the primal ray.
    exact gradientAlongRay_hasDerivAt_hessianAction
      (f := fun y : LagrangeNewtonPoint n ↦ problem.lagrangian y lam)
      (x := x)
      (d := δx)
      ((lagrangian_contDiff_two problem lam hObjectiveC2 hConstraintC2).contDiffAt)
  have hConstraintActionContinuous :
      Continuous
        (fun p : LagrangeNewtonPoint n × LagrangeNewtonMultiplier m ↦
          Matrix.toEuclideanLin (problem.constraintGradientMatrix p.1) p.2) :=
    constraintGradientAction_continuous problem hConstraintC2
  let varyingJacobianAction :
      ℝ → LagrangeNewtonPoint n :=
    fun t : ℝ ↦ Matrix.toEuclideanLin (problem.constraintGradientMatrix (x + t • δx)) δlam
  have hVaryingJacobianActionCont :
      ContinuousAt varyingJacobianAction 0 := by
    -- The Jacobian action is continuous in `(x, λ)`, so freezing `δλ` and following the affine
    -- primal ray preserves continuity at the base point.
    let ray :
        ℝ → LagrangeNewtonPoint n × LagrangeNewtonMultiplier m :=
      fun t : ℝ ↦ (x + t • δx, δlam)
    have hRayContinuous : Continuous ray := by
      continuity
    have hRayAt :
        ray 0 = (x, δlam) := by
      simp [ray]
    have hComp :
        ContinuousAt
          (fun t : ℝ ↦
            Matrix.toEuclideanLin (problem.constraintGradientMatrix (x + t • δx)) δlam)
          0 := by
      change
        ContinuousAt
          ((fun p : LagrangeNewtonPoint n × LagrangeNewtonMultiplier m ↦
              Matrix.toEuclideanLin (problem.constraintGradientMatrix p.1) p.2) ∘ ray)
          0
      simpa [ray, hRayAt] using (hConstraintActionContinuous.comp hRayContinuous).continuousAt
    exact hComp
  have hVaryingMultiplierTerm :
      HasDerivAt
        (fun t : ℝ ↦ t • varyingJacobianAction t)
        (Matrix.toEuclideanLin (problem.constraintGradientMatrix x) δlam)
        0 := by
    -- The only genuinely varying multiplier contribution is exactly of the form `t • g t`.
    simpa [varyingJacobianAction] using
      hasDerivAt_id_smul_of_continuousAt hVaryingJacobianActionCont
  have hUpperEq :
      (fun t : ℝ ↦
        (lagrangeNewtonRootResidual problem (x + t • δx) (lam + t • δlam)).1) =
        fun t : ℝ ↦
          gradient (fun y : LagrangeNewtonPoint n ↦ problem.lagrangian y lam) (x + t • δx) -
            t • varyingJacobianAction t := by
    -- Rewrite the upper residual block with `lam` frozen inside the Lagrangian and isolate the
    -- scalar-multiplied Jacobian action on `δlam`.
    funext t
    have hStationarity :
        gradient (fun y : LagrangeNewtonPoint n ↦ problem.lagrangian y lam) (x + t • δx) =
          gradient problem.objective (x + t • δx) -
            Matrix.toEuclideanLin (problem.constraintGradientMatrix (x + t • δx)) lam :=
      gradientLagrangian_eq_stationarityResidual
        problem
        (x + t • δx)
        lam
        hObjectiveC2
        hConstraintC2
    rw [lagrangeNewtonRootResidual_eq, hStationarity]
    simp [varyingJacobianAction, map_add, map_smul, sub_eq_add_neg, add_comm, add_left_comm,
      add_assoc, smul_eq_mul, mul_comm, mul_left_comm, mul_assoc]
  -- Combine the fixed-multiplier Lagrangian derivative with the scalar-multiplied Jacobian term.
  rw [hUpperEq]
  exact hGradientAlongRay.sub hVaryingMultiplierTerm

/-- Helper for Chapter12 Theorem 12.1.2: if the Chapter 12 direction equation vanishes at
`(x, λ, δx, δλ)`, then along the affine ray
`t ↦ (x + t • δx, λ + t • δλ)` the root residual has derivative `-r(x, λ)` at `t = 0`. This
is the source Step-2 calculus bridge used before returning to the merit function. -/
lemma rootResidualRay_hasDerivAt_negResidual
    (problem : EqualityConstrainedProblem n m)
    (hObjectiveC2 : ContDiff ℝ 2 problem.objective)
    (hConstraintC2 : ∀ i : Fin m, ContDiff ℝ 2 (problem.constraint i))
    {x : LagrangeNewtonPoint n}
    {lam : LagrangeNewtonMultiplier m}
    {δx : LagrangeNewtonPoint n}
    {δlam : LagrangeNewtonMultiplier m}
    (hDirectionEq :
      lagrangeNewtonDirectionEquation problem
        (fun x lam ↦ hessianMatrixAt (fun y ↦ problem.lagrangian y lam) x)
        0
        x
        lam
        δx
        δlam = 0) :
    HasDerivAt
      (fun t : ℝ ↦ lagrangeNewtonRootResidual problem (x + t • δx) (lam + t • δlam))
      (-lagrangeNewtonRootResidual problem x lam)
      0 := by
  have hUpper :
      HasDerivAt
        (fun t : ℝ ↦
          (lagrangeNewtonRootResidual problem (x + t • δx) (lam + t • δlam)).1)
        (Matrix.toEuclideanLin
            (hessianMatrixAt (fun y ↦ problem.lagrangian y lam) x) δx -
          Matrix.toEuclideanLin (problem.constraintGradientMatrix x) δlam)
        0 :=
    rootResidualUpperBlock_hasDerivAt problem hObjectiveC2 hConstraintC2
  have hLower :
      HasDerivAt
        (fun t : ℝ ↦ problem.constraintVector (x + t • δx))
        (WithLp.toLp 2 fun i : Fin m ↦
          dotProduct δx.ofLp (gradient (problem.constraint i) x).ofLp)
        0 :=
    constraintVectorAlongRay_hasDerivAt problem hConstraintC2
  have hUpperEq :
      Matrix.toEuclideanLin
          (hessianMatrixAt (fun y ↦ problem.lagrangian y lam) x) δx -
        Matrix.toEuclideanLin (problem.constraintGradientMatrix x) δlam =
          -(lagrangeNewtonRootResidual problem x lam).1 := by
    -- Read the upper block of the vanishing Step-2 equation as the negative stationarity residual.
    ext i
    have hfst := congrArg (fun z : LagrangeNewtonPoint n × LagrangeNewtonMultiplier m ↦ z.1 i)
      hDirectionEq
    simp [lagrangeNewtonDirectionEquation, lagrangeNewtonRootResidual_eq, sub_eq_add_neg,
      add_comm, add_left_comm, add_assoc] at hfst ⊢
    linarith
  have hLowerEq :
      WithLp.toLp 2
          (fun i : Fin m ↦ dotProduct δx.ofLp (gradient (problem.constraint i) x).ofLp) =
        -(lagrangeNewtonRootResidual problem x lam).2 := by
    -- Read the lower block of the vanishing Step-2 equation as the negative constraint vector.
    ext i
    have hsnd := congrArg (fun z : LagrangeNewtonPoint n × LagrangeNewtonMultiplier m ↦ z.2 i)
      hDirectionEq
    simp [lagrangeNewtonDirectionEquation, lagrangeNewtonRootResidual_eq,
      EqualityConstrainedProblem.constraintLinearization_eq] at hsnd ⊢
    linarith
  -- Package the two differentiated blocks back into the full residual derivative.
  simpa [lagrangeNewtonRootResidual_eq, hUpperEq, hLowerEq] using hUpper.prodMk hLower

/-- Helper for Chapter12 Theorem 12.1.2: once the source Step-2 equation holds at
`(x, λ, δx, δλ)`, the merit profile along the affine ray
`t ↦ (x + t • δx, λ + t • δλ)` has derivative `-2 * P(x, λ)` at `t = 0`. -/
lemma meritProfile_hasDerivAt_negTwoMerit
    (problem : EqualityConstrainedProblem n m)
    (hObjectiveC2 : ContDiff ℝ 2 problem.objective)
    (hConstraintC2 : ∀ i : Fin m, ContDiff ℝ 2 (problem.constraint i))
    {x : LagrangeNewtonPoint n}
    {lam : LagrangeNewtonMultiplier m}
    {δx : LagrangeNewtonPoint n}
    {δlam : LagrangeNewtonMultiplier m}
    (hDirectionEq :
      lagrangeNewtonDirectionEquation problem
        (fun x lam ↦ hessianMatrixAt (fun y ↦ problem.lagrangian y lam) x)
        0
        x
        lam
        δx
        δlam = 0) :
    HasDerivAt
      (fun t : ℝ ↦ lagrangeNewtonMeritFunction problem (x + t • δx) (lam + t • δlam))
      (-2 * lagrangeNewtonMeritFunction problem x lam)
      0 := by
  let residualRay : ℝ → LagrangeNewtonPoint n × LagrangeNewtonMultiplier m :=
    fun t : ℝ ↦ lagrangeNewtonRootResidual problem (x + t • δx) (lam + t • δlam)
  have hResidual :
      HasDerivAt residualRay (-lagrangeNewtonRootResidual problem x lam) 0 := by
    -- First differentiate the concrete KKT residual ray using the limiting Step-2 equation.
    simpa [residualRay] using
      rootResidualRay_hasDerivAt_negResidual problem hObjectiveC2 hConstraintC2 hDirectionEq
  have hResidualLp :
      HasDerivAt
        ((WithLp.prodContinuousLinearEquiv 2 ℝ
            (LagrangeNewtonPoint n)
            (LagrangeNewtonMultiplier m)).symm ∘ residualRay)
        ((WithLp.prodContinuousLinearEquiv 2 ℝ
            (LagrangeNewtonPoint n)
            (LagrangeNewtonMultiplier m)).symm
          (-lagrangeNewtonRootResidual problem x lam))
        0 := by
    -- Package the residual once into the canonical `WithLp` product owner.
    simpa [residualRay] using
      ((WithLp.prodContinuousLinearEquiv 2 ℝ
          (LagrangeNewtonPoint n)
          (LagrangeNewtonMultiplier m)).symm.hasFDerivAt.comp_hasDerivAt 0 hResidual)
  have hNormSq := hResidualLp.norm_sq
  -- Route correction: stay on the canonical `WithLp` owner for the whole merit computation
  -- instead of switching back and forth between product and L2 spellings.
  change
    HasDerivAt
      (fun t : ℝ ↦ ‖WithLp.toLp 2 (residualRay t)‖ ^ 2)
      (-2 * lagrangeNewtonMeritFunction problem x lam)
      0
  convert hNormSq using 1
  · funext t
    simp [Function.comp, residualRay, WithLp.prodContinuousLinearEquiv_symm_apply]
  · rw [lagrangeNewtonMeritFunction_eq]
    simp [residualRay, WithLp.prodContinuousLinearEquiv_symm_apply]

/-- Helper for Chapter12 Theorem 12.1.2: the lower residual derivative can be written as the
transpose Jacobian matrix applied to the primal direction. This is the continuous owner used in
the mean-value proof of the selected merit quotient limit. -/
lemma constraintGradientTransposeAction_eq
    (problem : EqualityConstrainedProblem n m)
    (x : LagrangeNewtonPoint n)
    (δx : LagrangeNewtonPoint n) :
    WithLp.toLp 2 (((problem.constraintGradientMatrix x).transpose).mulVec (WithLp.ofLp δx)) =
      WithLp.toLp 2 (fun i : Fin m ↦
        dotProduct δx.ofLp (gradient (problem.constraint i) x).ofLp) := by
  -- Compare both multiplier vectors coordinatewise after unfolding the transposed Jacobian action.
  ext i
  simp [Matrix.mulVec, Matrix.transpose, EqualityConstrainedProblem.constraintGradientMatrix_apply,
    dotProduct, mul_comm]

/-- Helper for Chapter12 Theorem 12.1.2: the derivative of the root residual along the affine
ray `t ↦ (x + t • δx, λ + t • δλ)`. -/
abbrev meritProfileResidualVelocity
    (problem : EqualityConstrainedProblem n m)
    (x : LagrangeNewtonPoint n)
    (lam : LagrangeNewtonMultiplier m)
    (δx : LagrangeNewtonPoint n)
    (δlam : LagrangeNewtonMultiplier m)
    (t : ℝ) :
    LagrangeNewtonPoint n × LagrangeNewtonMultiplier m :=
  ( Matrix.toEuclideanLin
      (hessianMatrixAt
        (fun y : LagrangeNewtonPoint n ↦ problem.lagrangian y (lam + t • δlam))
        (x + t • δx))
      δx -
      Matrix.toEuclideanLin (problem.constraintGradientMatrix (x + t • δx)) δlam
  , WithLp.toLp 2
      (((problem.constraintGradientMatrix (x + t • δx)).transpose).mulVec
        (WithLp.ofLp δx)) )

/-- Helper for Chapter12 Theorem 12.1.2: the explicit derivative coefficient of the scalar merit
profile along the affine ray `t ↦ (x + t • δx, λ + t • δλ)`. -/
abbrev meritProfileSlope
    (problem : EqualityConstrainedProblem n m)
    (x : LagrangeNewtonPoint n)
    (lam : LagrangeNewtonMultiplier m)
    (δx : LagrangeNewtonPoint n)
    (δlam : LagrangeNewtonMultiplier m)
    (t : ℝ) : ℝ :=
  2 *
    inner ℝ
      (WithLp.toLp 2 (lagrangeNewtonRootResidual problem (x + t • δx) (lam + t • δlam)))
      (WithLp.toLp 2 (meritProfileResidualVelocity problem x lam δx δlam t))

/-- Helper for Chapter12 Theorem 12.1.2: the Chapter 12 merit profile along an affine
primal-dual ray has derivative equal to the explicit slope owner `meritProfileSlope`. This is
the one-variable replacement for the previously blocked pair-space strict-derivative route. -/
lemma meritProfile_hasDerivAt
    (problem : EqualityConstrainedProblem n m)
    (hObjectiveC2 : ContDiff ℝ 2 problem.objective)
    (hConstraintC2 : ∀ i : Fin m, ContDiff ℝ 2 (problem.constraint i))
    {x : LagrangeNewtonPoint n}
    {lam : LagrangeNewtonMultiplier m}
    {δx : LagrangeNewtonPoint n}
    {δlam : LagrangeNewtonMultiplier m}
    (t : ℝ) :
    HasDerivAt
      (fun s : ℝ ↦ lagrangeNewtonMeritFunction problem (x + s • δx) (lam + s • δlam))
      (meritProfileSlope problem x lam δx δlam t)
      t := by
  let xShift : LagrangeNewtonPoint n := x + t • δx
  let lamShift : LagrangeNewtonMultiplier m := lam + t • δlam
  have hUpper :
      HasDerivAt
        (fun u : ℝ ↦
          (lagrangeNewtonRootResidual problem (xShift + u • δx) (lamShift + u • δlam)).1)
        (meritProfileResidualVelocity problem x lam δx δlam t).1
        0 := by
    -- Rebase the upper residual derivative to the shifted base point `(x + t • δx, λ + t • δλ)`.
    simpa [meritProfileResidualVelocity, xShift, lamShift] using
      (rootResidualUpperBlock_hasDerivAt
        (problem := problem)
        (hObjectiveC2 := hObjectiveC2)
        (hConstraintC2 := hConstraintC2)
        (x := xShift)
        (lam := lamShift)
        (δx := δx)
        (δlam := δlam))
  have hLower :
      HasDerivAt
        (fun u : ℝ ↦ problem.constraintVector (xShift + u • δx))
        (meritProfileResidualVelocity problem x lam δx δlam t).2
        0 := by
    -- Rebase the lower residual derivative and rewrite it through the transpose Jacobian action.
    convert
      (constraintVectorAlongRay_hasDerivAt
        (problem := problem)
        (hConstraintC2 := hConstraintC2)
        (x := xShift)
        (δx := δx)) using 1
    simpa [meritProfileResidualVelocity, xShift] using
      constraintGradientTransposeAction_eq problem xShift δx
  have hResidual :
      HasDerivAt
        (fun u : ℝ ↦ lagrangeNewtonRootResidual problem (xShift + u • δx) (lamShift + u • δlam))
        (meritProfileResidualVelocity problem x lam δx δlam t)
        0 := by
    -- Package the upper and lower block derivatives into the full residual derivative.
    simpa [lagrangeNewtonRootResidual_eq] using hUpper.prodMk hLower
  have hResidualLp :
      HasDerivAt
        ((WithLp.prodContinuousLinearEquiv 2 ℝ
            (LagrangeNewtonPoint n)
            (LagrangeNewtonMultiplier m)).symm ∘
          fun u : ℝ ↦ lagrangeNewtonRootResidual problem (xShift + u • δx) (lamShift + u • δlam))
        ((WithLp.prodContinuousLinearEquiv 2 ℝ
            (LagrangeNewtonPoint n)
            (LagrangeNewtonMultiplier m)).symm
          (meritProfileResidualVelocity problem x lam δx δlam t))
        0 := by
    -- Package the residual once through the canonical `WithLp` product owner before taking
    -- the norm-square derivative.
    simpa [xShift, lamShift] using
      ((WithLp.prodContinuousLinearEquiv 2 ℝ
          (LagrangeNewtonPoint n)
          (LagrangeNewtonMultiplier m)).symm.hasFDerivAt.comp_hasDerivAt 0 hResidual)
  have hShifted :
      HasDerivAt
        (fun u : ℝ ↦ lagrangeNewtonMeritFunction problem (xShift + u • δx) (lamShift + u • δlam))
        (meritProfileSlope problem x lam δx δlam t)
        0 := by
    have hNormSq := hResidualLp.norm_sq
    -- Keep the entire merit calculation on the `WithLp` owner to avoid product/L2 transport
    -- churn in the differentiated quotient.
    change
      HasDerivAt
        (fun u : ℝ ↦
          ‖WithLp.toLp 2
              (lagrangeNewtonRootResidual problem (xShift + u • δx) (lamShift + u • δlam))‖ ^ 2)
        (meritProfileSlope problem x lam δx δlam t)
        0
    convert hNormSq using 1
    · funext u
      simp [Function.comp, WithLp.prodContinuousLinearEquiv_symm_apply]
    · simp [meritProfileSlope, meritProfileResidualVelocity, lagrangeNewtonMeritFunction_eq,
        xShift, lamShift, WithLp.prodContinuousLinearEquiv_symm_apply]
  have hTranslate : HasDerivAt (fun s : ℝ ↦ s - t) 1 t := by
    -- Translate the origin-centered derivative back to the actual evaluation time `t`.
    simpa using (hasDerivAt_id t).sub_const t
  have hComp :
      HasDerivAt
        ((fun u : ℝ ↦ lagrangeNewtonMeritFunction problem (xShift + u • δx) (lamShift + u • δlam))
          ∘ fun s : ℝ ↦ s - t)
        (meritProfileSlope problem x lam δx δlam t)
        t :=
    by
      let translate : ℝ → ℝ := fun s ↦ s - t
      have hTranslate' : HasDerivAt translate 1 t := by
        simpa [translate] using hTranslate
      have hShiftedAtTranslate :
          HasDerivAt
            (fun u : ℝ ↦
              lagrangeNewtonMeritFunction problem (xShift + u • δx) (lamShift + u • δlam))
            (meritProfileSlope problem x lam δx δlam t)
            (translate t) := by
        simpa [translate] using hShifted
      simpa [translate, Function.comp] using hShiftedAtTranslate.comp t hTranslate'
  -- Route correction: prove the derivative directly on the scalar merit ray instead of trying
  -- to normalize a global pair-space `HasStrictFDerivAt`.
  convert hComp using 1
  funext s
  have hxShift :
      xShift + (s - t) • δx = x + s • δx := by
    calc
      xShift + (s - t) • δx = x + t • δx + (s - t) • δx := by
        rfl
      _ = x + (t • δx + (s - t) • δx) := by
        rw [add_assoc]
      _ = x + (t + (s - t)) • δx := by
        rw [← add_smul]
      _ = x + s • δx := by
        rw [show t + (s - t) = s by ring]
  have hLamShift :
      lamShift + (s - t) • δlam = lam + s • δlam := by
    calc
      lamShift + (s - t) • δlam = lam + t • δlam + (s - t) • δlam := by
        rfl
      _ = lam + (t • δlam + (s - t) • δlam) := by
        rw [add_assoc]
      _ = lam + (t + (s - t)) • δlam := by
        rw [← add_smul]
      _ = lam + s • δlam := by
        rw [show t + (s - t) = s by ring]
  simp [Function.comp, hxShift, hLamShift]

/-- Helper for Chapter12 Theorem 12.1.2: the explicit scalar slope owner for the merit profile is
continuous in the base point, direction, and ray time. This continuity carries the mean-value
witnesses to the limiting slope at the accumulation quadruple. -/
lemma meritProfileSlope_continuous
    (problem : EqualityConstrainedProblem n m)
    (hObjectiveC2 : ContDiff ℝ 2 problem.objective)
    (hConstraintC2 : ∀ i : Fin m, ContDiff ℝ 2 (problem.constraint i)) :
    Continuous
      (fun q :
        ((LagrangeNewtonPoint n × LagrangeNewtonMultiplier m) ×
            (LagrangeNewtonPoint n × LagrangeNewtonMultiplier m)) × ℝ ↦
        meritProfileSlope problem q.1.1.1 q.1.1.2 q.1.2.1 q.1.2.2 q.2) := by
  let shiftedX :
      (((LagrangeNewtonPoint n × LagrangeNewtonMultiplier m) ×
          (LagrangeNewtonPoint n × LagrangeNewtonMultiplier m)) × ℝ) →
        LagrangeNewtonPoint n :=
    fun q ↦ q.1.1.1 + q.2 • q.1.2.1
  let shiftedLam :
      (((LagrangeNewtonPoint n × LagrangeNewtonMultiplier m) ×
          (LagrangeNewtonPoint n × LagrangeNewtonMultiplier m)) × ℝ) →
        LagrangeNewtonMultiplier m :=
    fun q ↦ q.1.1.2 + q.2 • q.1.2.2
  let shiftedBase :
      (((LagrangeNewtonPoint n × LagrangeNewtonMultiplier m) ×
          (LagrangeNewtonPoint n × LagrangeNewtonMultiplier m)) × ℝ) →
        (LagrangeNewtonPoint n × LagrangeNewtonMultiplier m) :=
    fun q ↦ (shiftedX q, shiftedLam q)
  let shiftedBaseDir :
      (((LagrangeNewtonPoint n × LagrangeNewtonMultiplier m) ×
          (LagrangeNewtonPoint n × LagrangeNewtonMultiplier m)) × ℝ) →
        (LagrangeNewtonPoint n × LagrangeNewtonPoint n) :=
    fun q ↦ (shiftedX q, q.1.2.1)
  let shiftedBaseMultiplierDirection :
      (((LagrangeNewtonPoint n × LagrangeNewtonMultiplier m) ×
          (LagrangeNewtonPoint n × LagrangeNewtonMultiplier m)) × ℝ) →
        (LagrangeNewtonPoint n × LagrangeNewtonMultiplier m) :=
    fun q ↦ (shiftedX q, q.1.2.2)
  have hBaseX :
      Continuous
        (fun q :
          ((LagrangeNewtonPoint n × LagrangeNewtonMultiplier m) ×
              (LagrangeNewtonPoint n × LagrangeNewtonMultiplier m)) × ℝ ↦
          q.1.1.1) :=
    continuous_fst.comp (continuous_fst.comp continuous_fst)
  have hBaseLam :
      Continuous
        (fun q :
          ((LagrangeNewtonPoint n × LagrangeNewtonMultiplier m) ×
              (LagrangeNewtonPoint n × LagrangeNewtonMultiplier m)) × ℝ ↦
          q.1.1.2) :=
    continuous_snd.comp (continuous_fst.comp continuous_fst)
  have hDirX :
      Continuous
        (fun q :
          ((LagrangeNewtonPoint n × LagrangeNewtonMultiplier m) ×
              (LagrangeNewtonPoint n × LagrangeNewtonMultiplier m)) × ℝ ↦
          q.1.2.1) :=
    continuous_fst.comp (continuous_snd.comp continuous_fst)
  have hDirLam :
      Continuous
        (fun q :
          ((LagrangeNewtonPoint n × LagrangeNewtonMultiplier m) ×
              (LagrangeNewtonPoint n × LagrangeNewtonMultiplier m)) × ℝ ↦
          q.1.2.2) :=
    continuous_snd.comp (continuous_snd.comp continuous_fst)
  have hTime :
      Continuous
        (fun q :
          ((LagrangeNewtonPoint n × LagrangeNewtonMultiplier m) ×
              (LagrangeNewtonPoint n × LagrangeNewtonMultiplier m)) × ℝ ↦
          q.2) :=
    continuous_snd
  have hShiftedX : Continuous shiftedX := by
    -- The shifted primal base point is an affine combination of the current point and direction.
    convert hBaseX.add (hTime.smul hDirX) using 1
    funext q
    simp [shiftedX]
  have hShiftedLam : Continuous shiftedLam := by
    -- The shifted multiplier base point is the analogous affine combination in multiplier space.
    convert hBaseLam.add (hTime.smul hDirLam) using 1
    funext q
    simp [shiftedLam]
  have hShiftedBase : Continuous shiftedBase := by
    -- Bundle the shifted primal and multiplier base points into the canonical pair owner.
    exact hShiftedX.prodMk hShiftedLam
  have hShiftedBaseDir : Continuous shiftedBaseDir := by
    -- The Hessian action only needs the shifted base point and the primal direction.
    exact hShiftedX.prodMk (by continuity)
  have hShiftedBaseMultiplierDirection : Continuous shiftedBaseMultiplierDirection := by
    -- The Jacobian action on `δλ` uses the shifted primal base point and multiplier direction.
    exact hShiftedX.prodMk (by continuity)
  have hResidual :
      Continuous
        (fun q :
          ((LagrangeNewtonPoint n × LagrangeNewtonMultiplier m) ×
              (LagrangeNewtonPoint n × LagrangeNewtonMultiplier m)) × ℝ ↦
          lagrangeNewtonRootResidual problem (shiftedX q) (shiftedLam q)) := by
    -- Evaluate the continuous root residual map on the shifted base pair.
    have hResidual' :
        Continuous
          ((fun p : LagrangeNewtonPoint n × LagrangeNewtonMultiplier m ↦
              lagrangeNewtonRootResidual problem p.1 p.2) ∘ shiftedBase) :=
      (lagrangeNewtonRootResidual_continuous problem hObjectiveC2 hConstraintC2).comp
        hShiftedBase
    convert hResidual' using 1
    funext q
    simp [shiftedBase, Function.comp]
  have hResidualLp :
      Continuous
        (fun q :
          ((LagrangeNewtonPoint n × LagrangeNewtonMultiplier m) ×
              (LagrangeNewtonPoint n × LagrangeNewtonMultiplier m)) × ℝ ↦
          WithLp.toLp 2 (lagrangeNewtonRootResidual problem (shiftedX q) (shiftedLam q))) := by
    -- Package the residual into the `WithLp` product owner before pairing it with its velocity.
    exact
      (WithLp.prod_continuous_toLp 2 (LagrangeNewtonPoint n) (LagrangeNewtonMultiplier m)).comp
        hResidual
  have hObjectiveHessian :
      Continuous
        (fun q :
          ((LagrangeNewtonPoint n × LagrangeNewtonMultiplier m) ×
              (LagrangeNewtonPoint n × LagrangeNewtonMultiplier m)) × ℝ ↦
          Matrix.toEuclideanLin (hessianMatrixAt problem.objective (shiftedX q)) q.1.2.1) := by
    -- Transport the objective Hessian action through the shifted `(x, δx)` owner.
    convert (hessianAction_continuous hObjectiveC2).comp hShiftedBaseDir using 1
    funext q
    simp [shiftedBaseDir]
  have hConstraintHessianSum :
      Continuous
        (fun q :
          ((LagrangeNewtonPoint n × LagrangeNewtonMultiplier m) ×
              (LagrangeNewtonPoint n × LagrangeNewtonMultiplier m)) × ℝ ↦
          ∑ i : Fin m,
            shiftedLam q i •
              Matrix.toEuclideanLin (hessianMatrixAt (problem.constraint i) (shiftedX q)) q.1.2.1) := by
    -- Sum the shifted multiplier-weighted constraint Hessian actions coordinatewise.
    refine continuous_finsetSum _ fun i _ ↦ ?_
    have hMultiplierCoord :
        Continuous
          (fun q :
            ((LagrangeNewtonPoint n × LagrangeNewtonMultiplier m) ×
                (LagrangeNewtonPoint n × LagrangeNewtonMultiplier m)) × ℝ ↦
            shiftedLam q i) := by
      exact
        (PiLp.continuous_apply 2 (fun _ : Fin m ↦ ℝ) i).comp hShiftedLam
    have hConstraintHessian :
        Continuous
          (fun q :
            ((LagrangeNewtonPoint n × LagrangeNewtonMultiplier m) ×
                (LagrangeNewtonPoint n × LagrangeNewtonMultiplier m)) × ℝ ↦
            Matrix.toEuclideanLin (hessianMatrixAt (problem.constraint i) (shiftedX q)) q.1.2.1) := by
      -- Each constraint Hessian action uses the same shifted `(x, δx)` owner.
      convert (hessianAction_continuous (hConstraintC2 i)).comp hShiftedBaseDir using 1
      funext q
      simp [shiftedBaseDir]
    exact hMultiplierCoord.smul hConstraintHessian
  have hLagrangianHessian :
      Continuous
        (fun q :
          ((LagrangeNewtonPoint n × LagrangeNewtonMultiplier m) ×
              (LagrangeNewtonPoint n × LagrangeNewtonMultiplier m)) × ℝ ↦
          Matrix.toEuclideanLin
            (hessianMatrixAt (fun y ↦ problem.lagrangian y (shiftedLam q)) (shiftedX q))
            q.1.2.1) := by
    have hRewrite :
        (fun q :
          ((LagrangeNewtonPoint n × LagrangeNewtonMultiplier m) ×
              (LagrangeNewtonPoint n × LagrangeNewtonMultiplier m)) × ℝ ↦
          Matrix.toEuclideanLin
            (hessianMatrixAt (fun y ↦ problem.lagrangian y (shiftedLam q)) (shiftedX q))
            q.1.2.1) =
          (fun q :
            ((LagrangeNewtonPoint n × LagrangeNewtonMultiplier m) ×
                (LagrangeNewtonPoint n × LagrangeNewtonMultiplier m)) × ℝ ↦
            Matrix.toEuclideanLin (hessianMatrixAt problem.objective (shiftedX q)) q.1.2.1 -
              ∑ i : Fin m,
                shiftedLam q i •
                  Matrix.toEuclideanLin (hessianMatrixAt (problem.constraint i) (shiftedX q))
                    q.1.2.1) := by
      -- Normalize the varying-multiplier Hessian once before taking limits.
      funext q
      simpa [shiftedLam, shiftedX] using
        lagrangianHessianAction_eq
          problem
          (shiftedX q)
          (shiftedLam q)
          q.1.2.1
          hObjectiveC2
          hConstraintC2
    rw [hRewrite]
    exact hObjectiveHessian.sub hConstraintHessianSum
  have hConstraintAction :
      Continuous
        (fun q :
          ((LagrangeNewtonPoint n × LagrangeNewtonMultiplier m) ×
              (LagrangeNewtonPoint n × LagrangeNewtonMultiplier m)) × ℝ ↦
          Matrix.toEuclideanLin (problem.constraintGradientMatrix (shiftedX q)) q.1.2.2) := by
    -- Evaluate the continuous Jacobian action on the shifted base and multiplier direction.
    convert (constraintGradientAction_continuous problem hConstraintC2).comp
      hShiftedBaseMultiplierDirection using 1
    funext q
    simp [shiftedBaseMultiplierDirection]
  have hUpperVelocity :
      Continuous
        (fun q :
          ((LagrangeNewtonPoint n × LagrangeNewtonMultiplier m) ×
              (LagrangeNewtonPoint n × LagrangeNewtonMultiplier m)) × ℝ ↦
          (meritProfileResidualVelocity problem q.1.1.1 q.1.1.2 q.1.2.1 q.1.2.2 q.2).1) := by
    -- The upper residual velocity is the shifted Lagrangian Hessian action minus the Jacobian
    -- action on `δλ`.
    simpa [meritProfileResidualVelocity, shiftedX, shiftedLam] using!
      hLagrangianHessian.sub hConstraintAction
  have hConstraintMatrixOnShiftedBase :
      Continuous
        (fun q :
          ((LagrangeNewtonPoint n × LagrangeNewtonMultiplier m) ×
              (LagrangeNewtonPoint n × LagrangeNewtonMultiplier m)) × ℝ ↦
          problem.constraintGradientMatrix (shiftedX q)) := by
    -- Restrict the continuous Jacobian matrix field to the shifted primal base point.
    exact (constraintGradientMatrix_continuous problem hConstraintC2).comp hShiftedX
  have hConstraintTranspose :
      Continuous
        (fun q :
          ((LagrangeNewtonPoint n × LagrangeNewtonMultiplier m) ×
              (LagrangeNewtonPoint n × LagrangeNewtonMultiplier m)) × ℝ ↦
          (problem.constraintGradientMatrix (shiftedX q)).transpose) := by
    -- Matrix transposition is coordinatewise, so continuity is inherited entrywise.
    refine continuous_pi fun row ↦ ?_
    refine continuous_pi fun col ↦ ?_
    simpa [Matrix.transpose] using hConstraintMatrixOnShiftedBase.matrix_elem col row
  have hLowerVelocity :
      Continuous
        (fun q :
          ((LagrangeNewtonPoint n × LagrangeNewtonMultiplier m) ×
              (LagrangeNewtonPoint n × LagrangeNewtonMultiplier m)) × ℝ ↦
          (meritProfileResidualVelocity problem q.1.1.1 q.1.1.2 q.1.2.1 q.1.2.2 q.2).2) := by
    have hMulVec :
        Continuous
          (fun q :
            ((LagrangeNewtonPoint n × LagrangeNewtonMultiplier m) ×
                (LagrangeNewtonPoint n × LagrangeNewtonMultiplier m)) × ℝ ↦
            ((problem.constraintGradientMatrix (shiftedX q)).transpose).mulVec
              (WithLp.ofLp q.1.2.1)) := by
      -- Evaluate the transposed Jacobian on the primal direction and repackage the result.
      exact
        Continuous.matrix_mulVec
          hConstraintTranspose
          ((PiLp.continuous_ofLp 2 (fun _ : Fin n ↦ ℝ)).comp (by continuity))
    -- Package the lower velocity block through `WithLp.toLp`.
    have hLowerVelocity' :
        Continuous
          ((WithLp.toLp 2 : (Fin m → ℝ) → LagrangeNewtonMultiplier m) ∘
            fun q :
              ((LagrangeNewtonPoint n × LagrangeNewtonMultiplier m) ×
                  (LagrangeNewtonPoint n × LagrangeNewtonMultiplier m)) × ℝ ↦
              ((problem.constraintGradientMatrix (shiftedX q)).transpose).mulVec (WithLp.ofLp q.1.2.1)) :=
      (PiLp.continuous_toLp 2 (fun _ : Fin m ↦ ℝ)).comp hMulVec
    convert hLowerVelocity' using 1
    funext q
    simp [Function.comp, meritProfileResidualVelocity, shiftedX]
  have hVelocity :
      Continuous
        (fun q :
          ((LagrangeNewtonPoint n × LagrangeNewtonMultiplier m) ×
              (LagrangeNewtonPoint n × LagrangeNewtonMultiplier m)) × ℝ ↦
          meritProfileResidualVelocity problem q.1.1.1 q.1.1.2 q.1.2.1 q.1.2.2 q.2) := by
    -- Bundle the upper and lower velocity blocks into the residual-velocity pair.
    exact hUpperVelocity.prodMk hLowerVelocity
  have hVelocityLp :
      Continuous
        (fun q :
          ((LagrangeNewtonPoint n × LagrangeNewtonMultiplier m) ×
              (LagrangeNewtonPoint n × LagrangeNewtonMultiplier m)) × ℝ ↦
          WithLp.toLp 2
            (meritProfileResidualVelocity problem q.1.1.1 q.1.1.2 q.1.2.1 q.1.2.2 q.2)) := by
    -- Package the residual velocity through the same `WithLp` owner used by the merit function.
    exact
      (WithLp.prod_continuous_toLp 2 (LagrangeNewtonPoint n) (LagrangeNewtonMultiplier m)).comp
        hVelocity
  let slopeOwner :
      (((LagrangeNewtonPoint n × LagrangeNewtonMultiplier m) ×
          (LagrangeNewtonPoint n × LagrangeNewtonMultiplier m)) × ℝ) → ℝ :=
    fun q ↦
      2 *
        inner ℝ
          (WithLp.toLp 2 (lagrangeNewtonRootResidual problem (shiftedX q) (shiftedLam q)))
          (WithLp.toLp 2
            (meritProfileResidualVelocity problem q.1.1.1 q.1.1.2 q.1.2.1 q.1.2.2 q.2))
  -- Keep the continuity goal on the packaged `WithLp` owner to avoid expanding the pair inner
  -- product into component formulas.
  change Continuous slopeOwner
  exact continuous_const.mul (hResidualLp.inner hVelocityLp)

/-- Helper for Chapter12 Theorem 12.1.2: at the limiting direction that solves the Step-2
equation, the time-zero slope of the merit profile is exactly `-2 * P(xStar, lamStar)`. -/
lemma meritProfileSlope_atZero_eq_negTwoMerit
    (problem : EqualityConstrainedProblem n m)
    (hObjectiveC2 : ContDiff ℝ 2 problem.objective)
    (hConstraintC2 : ∀ i : Fin m, ContDiff ℝ 2 (problem.constraint i))
    {xStar : LagrangeNewtonPoint n}
    {lamStar : LagrangeNewtonMultiplier m}
    {δBar : LagrangeNewtonPoint n × LagrangeNewtonMultiplier m}
    (hLimitDirectionEq :
      lagrangeNewtonDirectionEquation problem
        (fun x lam ↦ hessianMatrixAt (fun y ↦ problem.lagrangian y lam) x)
        0
        xStar
        lamStar
        δBar.1
        δBar.2 = 0) :
    meritProfileSlope problem xStar lamStar δBar.1 δBar.2 0 =
      -2 * lagrangeNewtonMeritFunction problem xStar lamStar := by
  have hGeneric :
      HasDerivAt
        (fun s : ℝ ↦ lagrangeNewtonMeritFunction problem (xStar + s • δBar.1) (lamStar + s • δBar.2))
        (meritProfileSlope problem xStar lamStar δBar.1 δBar.2 0)
        0 :=
    meritProfile_hasDerivAt problem hObjectiveC2 hConstraintC2 0
  have hSource :
      HasDerivAt
        (fun s : ℝ ↦ lagrangeNewtonMeritFunction problem (xStar + s • δBar.1) (lamStar + s • δBar.2))
        (-2 * lagrangeNewtonMeritFunction problem xStar lamStar)
        0 :=
    meritProfile_hasDerivAt_negTwoMerit
      problem
      hObjectiveC2
      hConstraintC2
      hLimitDirectionEq
  -- Derivative uniqueness identifies the explicit slope with the already-closed source value.
  exact HasDerivAt.unique hGeneric hSource

/-- Helper for Chapter12 Theorem 12.1.2: on the actual extracted previous-quarter trial sequence,
the merit-difference quotient converges to the source derivative `-2 * P(xStar, lamStar)` once
the limiting direction equation has been identified. This is the exact `(12.1.19)`-`(12.1.20)`
transport package needed for the final contradiction. -/
lemma lagrangeNewtonMeritQuarterStepQuotient_tendsto_of_limitDirection
    (problem : EqualityConstrainedProblem n m)
    (method :
      _root_.LagrangeNewtonMethod (LagrangeNewtonPoint n) (LagrangeNewtonMultiplier m))
    (hObjectiveC2 : ContDiff ℝ 2 problem.objective)
    (hConstraintC2 : ∀ i : Fin m, ContDiff ℝ 2 (problem.constraint i))
    {φ χ : ℕ → ℕ}
    {xStar : LagrangeNewtonPoint n}
    {lamStar : LagrangeNewtonMultiplier m}
    {δBar : LagrangeNewtonPoint n × LagrangeNewtonMultiplier m}
    (hAccumulationAlongχ :
      Tendsto
        (fun k : ℕ ↦ method.primalDualIterate (φ (χ k) + 1))
        atTop
        (nhds (xStar, lamStar)))
    (hSelectedDirectionSubseq :
      Tendsto
        (fun k : ℕ ↦
          (method.pointDirection (φ (χ k) + 1),
            method.multiplierDirection (φ (χ k) + 1)))
        atTop
        (nhds δBar))
    (hPreviousQuarterStepAlongχ :
      Tendsto
        (fun k : ℕ ↦ 4 * method.stepSizeAt (φ (χ k) + 1))
        atTop
        (nhds 0))
    (hPreviousQuarterStepPos :
      ∀ k : ℕ, 0 < 4 * method.stepSizeAt (φ (χ k) + 1))
    (hLimitDirectionEq :
      lagrangeNewtonDirectionEquation problem
        (fun x lam ↦ hessianMatrixAt (fun y ↦ problem.lagrangian y lam) x)
        0
        xStar
        lamStar
        δBar.1
        δBar.2 = 0) :
    Tendsto
      (fun k : ℕ ↦
        (lagrangeNewtonMeritFunction problem
            (lagrangeNewtonTrialPoint
              (method.iterate (φ (χ k) + 1))
              (method.pointDirection (φ (χ k) + 1))
              (4 * method.stepSizeAt (φ (χ k) + 1)))
            (lagrangeNewtonTrialMultiplier
              (method.multiplier (φ (χ k) + 1))
              (method.multiplierDirection (φ (χ k) + 1))
              (4 * method.stepSizeAt (φ (χ k) + 1))) -
          lagrangeNewtonMeritFunction problem
            (method.iterate (φ (χ k) + 1))
            (method.multiplier (φ (χ k) + 1))) /
          (4 * method.stepSizeAt (φ (χ k) + 1)))
      atTop
      (nhds (-2 * lagrangeNewtonMeritFunction problem xStar lamStar)) := by
  classical
  let selectedX : ℕ → LagrangeNewtonPoint n :=
    fun k : ℕ ↦ method.iterate (φ (χ k) + 1)
  let selectedLam : ℕ → LagrangeNewtonMultiplier m :=
    fun k : ℕ ↦ method.multiplier (φ (χ k) + 1)
  let selectedDirX : ℕ → LagrangeNewtonPoint n :=
    fun k : ℕ ↦ method.pointDirection (φ (χ k) + 1)
  let selectedDirLam : ℕ → LagrangeNewtonMultiplier m :=
    fun k : ℕ ↦ method.multiplierDirection (φ (χ k) + 1)
  let selectedAlpha : ℕ → ℝ :=
    fun k : ℕ ↦ 4 * method.stepSizeAt (φ (χ k) + 1)
  let profile : ℕ → ℝ → ℝ :=
    fun k t ↦ lagrangeNewtonMeritFunction problem
      (selectedX k + t • selectedDirX k)
      (selectedLam k + t • selectedDirLam k)
  have hSelectedBase :
      Tendsto
        (fun k : ℕ ↦ (selectedX k, selectedLam k))
        atTop
        (nhds (xStar, lamStar)) := by
    -- The selected primal-dual base pair is exactly the refined accumulation subsequence.
    simpa [selectedX, selectedLam, LagrangeNewtonMethod.primalDualIterate_eq] using
      hAccumulationAlongχ
  have hSelectedAlpha :
      Tendsto selectedAlpha atTop (nhds 0) := by
    -- The selected quarter-step parameter is the previously rejected `4 α_k`.
    simpa [selectedAlpha] using hPreviousQuarterStepAlongχ
  have hMvt :
      ∀ k : ℕ,
        ∃ θ ∈ Set.Ioo (0 : ℝ) (selectedAlpha k),
          deriv (profile k) θ =
            (lagrangeNewtonMeritFunction problem
                (lagrangeNewtonTrialPoint (selectedX k) (selectedDirX k) (selectedAlpha k))
                (lagrangeNewtonTrialMultiplier
                  (selectedLam k)
                  (selectedDirLam k)
                  (selectedAlpha k)) -
              lagrangeNewtonMeritFunction problem (selectedX k) (selectedLam k)) /
              selectedAlpha k := by
    intro k
    have hAlphaPos : 0 < selectedAlpha k := by
      simpa [selectedAlpha] using hPreviousQuarterStepPos k
    have hProfileContinuous : Continuous (profile k) := by
      have hRayContinuous :
          Continuous
            (fun t : ℝ ↦
              (selectedX k + t • selectedDirX k, selectedLam k + t • selectedDirLam k)) := by
        continuity
      -- The scalar profile is the merit function composed with the selected affine ray.
      have hProfileContinuous' :
          Continuous
            ((fun p : LagrangeNewtonPoint n × LagrangeNewtonMultiplier m ↦
                lagrangeNewtonMeritFunction problem p.1 p.2) ∘
              fun t : ℝ ↦
                (selectedX k + t • selectedDirX k, selectedLam k + t • selectedDirLam k)) :=
        (lagrangeNewtonMeritFunction_continuous problem hObjectiveC2 hConstraintC2).comp
          hRayContinuous
      convert hProfileContinuous' using 1
      funext t
      simp [profile, Function.comp]
    have hProfileDifferentiable :
        DifferentiableOn ℝ (profile k) (Set.Ioo (0 : ℝ) (selectedAlpha k)) := by
      intro t ht
      -- Differentiate the profile at each interior point by rebasing the ray derivative formula.
      exact
        (meritProfile_hasDerivAt
          problem
          hObjectiveC2
          hConstraintC2
          (x := selectedX k)
          (lam := selectedLam k)
          (δx := selectedDirX k)
          (δlam := selectedDirLam k)
          t).differentiableAt.differentiableWithinAt
    obtain ⟨θ, hθ, hθeq⟩ :=
      exists_deriv_eq_slope (profile k) hAlphaPos hProfileContinuous.continuousOn
        hProfileDifferentiable
    refine ⟨θ, hθ, ?_⟩
    -- Rewrite the mean-value slope back into the selected trial-point quotient.
    simpa [profile, selectedAlpha, lagrangeNewtonTrialPoint_eq, lagrangeNewtonTrialMultiplier_eq]
      using hθeq
  choose θ hθmem hθeq using hMvt
  have hThetaTendsto : Tendsto θ atTop (nhds 0) := by
    -- The MVT witness stays in `(0, selectedAlpha k)`, so it is squeezed to `0`.
    refine squeeze_zero (fun k ↦ (hθmem k).1.le) (fun k ↦ (hθmem k).2.le) hSelectedAlpha
  have hTupleTendsto :
      Tendsto
        (fun k : ℕ ↦ (((selectedX k, selectedLam k), (selectedDirX k, selectedDirLam k)), θ k))
        atTop
        (nhds (((xStar, lamStar), (δBar.1, δBar.2)), 0)) := by
    -- Combine convergence of the base pair, direction pair, and MVT witness into one tuple.
    simpa [nhds_prod_eq] using
      (hSelectedBase.prodMk hSelectedDirectionSubseq).prodMk hThetaTendsto
  have hSlopeTendsto :
      Tendsto
        (fun k : ℕ ↦
          meritProfileSlope
            problem
            (selectedX k)
            (selectedLam k)
            (selectedDirX k)
            (selectedDirLam k)
            (θ k))
        atTop
        (nhds (meritProfileSlope problem xStar lamStar δBar.1 δBar.2 0)) := by
    let slopeOwner :
        (((LagrangeNewtonPoint n × LagrangeNewtonMultiplier m) ×
            (LagrangeNewtonPoint n × LagrangeNewtonMultiplier m)) × ℝ) → ℝ :=
      fun q ↦ meritProfileSlope problem q.1.1.1 q.1.1.2 q.1.2.1 q.1.2.2 q.2
    have hSlopeOwnerContinuous : Continuous slopeOwner := by
      simpa [slopeOwner] using meritProfileSlope_continuous problem hObjectiveC2 hConstraintC2
    have hSlopeOwnerTendsto :
        Tendsto
          (fun k : ℕ ↦ slopeOwner (((selectedX k, selectedLam k), (selectedDirX k, selectedDirLam k)), θ k))
          atTop
          (nhds (slopeOwner (((xStar, lamStar), (δBar.1, δBar.2)), 0))) := by
      exact hSlopeOwnerContinuous.continuousAt.tendsto.comp hTupleTendsto
    -- Continuity of the explicit slope owner transports the tuple limit to the limiting slope.
    simpa [slopeOwner] using hSlopeOwnerTendsto
  -- Route correction: identify each selected quotient with an actual derivative value via the
  -- one-variable MVT, then pass to the limit by continuity of the explicit slope formula.
  convert hSlopeTendsto using 1
  · funext k
    calc
      (lagrangeNewtonMeritFunction problem
          (lagrangeNewtonTrialPoint (selectedX k) (selectedDirX k) (selectedAlpha k))
          (lagrangeNewtonTrialMultiplier (selectedLam k) (selectedDirLam k) (selectedAlpha k)) -
        lagrangeNewtonMeritFunction problem (selectedX k) (selectedLam k)) /
          selectedAlpha k =
          deriv (profile k) (θ k) := by
            symm
            exact hθeq k
      _ =
          meritProfileSlope
            problem
            (selectedX k)
            (selectedLam k)
            (selectedDirX k)
            (selectedDirLam k)
            (θ k) := by
            exact
              (meritProfile_hasDerivAt
                problem
                hObjectiveC2
                hConstraintC2
                (x := selectedX k)
                (lam := selectedLam k)
                (δx := selectedDirX k)
                (δlam := selectedDirLam k)
                (t := θ k)).deriv
  · simpa using
      meritProfileSlope_atZero_eq_negTwoMerit
        problem
        hObjectiveC2
        hConstraintC2
        hLimitDirectionEq |>.symm

/-- Chapter12 Theorem 12.1.2:
assume `problem.objective` and each component of
`problem.constraint` are twice continuously differentiable. If the inverse of the source KKT
matrix `[[W(x_k, λ_k), -A(x_k)], [-A(x_k)ᵀ, 0]]` from `(12.1.12)`, with
`W(x, λ) = hessianMatrixAt (fun y ↦ problem.lagrangian y λ) x`, has uniformly bounded inverse
norm along the Algorithm 12.1.1 sequence generated by the canonical owner `method`, whose
Step 2 equation, recorded merit function `P`, and exact stopping threshold are connected to the
fixed problem `problem` by the Hessian specialization `method.IsFor`, then every
accumulation point of the primal-dual iterate sequence `{(x_k, λ_k)}` is a root of the
source equation
`IsLagrangeNewtonRoot problem xStar lamStar`; equivalently, under this specialized
`hMethod`, the recorded merit function also vanishes there. The subsequence encoding
`φ k + 1` matches the source indexing from stage `1`, while
`method.sourcePrimalDualIterate` is the genuine source-facing generated sequence: it agrees
with the recorded pair before the first terminated stage and freezes there afterward, so the
accumulation hypothesis is stated on the actual Algorithm 12.1.1 sequence rather than an
arbitrary post-termination tail of the totalized owner. -/
theorem lagrangeNewtonMethod_accumulationPoint_isRoot
    (problem : EqualityConstrainedProblem n m)
    (method :
      _root_.LagrangeNewtonMethod (LagrangeNewtonPoint n) (LagrangeNewtonMultiplier m))
    (hMethod :
      method.IsFor problem
        (fun x lam ↦ hessianMatrixAt (fun y ↦ problem.lagrangian y lam) x))
    (hObjectiveC2 : ContDiff ℝ 2 problem.objective)
    (hConstraintC2 : ∀ i : Fin m, ContDiff ℝ 2 (problem.constraint i))
    (hBoundedInverse :
      method.HasUniformlyBoundedSourceKKTInverse problem
        (fun x lam ↦ hessianMatrixAt (fun y ↦ problem.lagrangian y lam) x))
    {xStar : LagrangeNewtonPoint n}
    {lamStar : LagrangeNewtonMultiplier m}
    {φ : ℕ → ℕ}
    (hφ : StrictMono φ)
    (hAccumulation :
      Tendsto
        (fun k : ℕ ↦ method.sourcePrimalDualIterate (φ k + 1))
        atTop
        (nhds (xStar, lamStar))) :
    IsLagrangeNewtonRoot problem xStar lamStar := by
  classical
  by_cases hTerminated : ∃ j : ℕ, 1 ≤ j ∧ method.terminatedAt j
  · rcases sourcePrimalDualIterate_eventually_eq_terminalPair method hTerminated with
      ⟨j0, hj0_ge1, hj0_term, _, hTail⟩
    have hIndexTendsto :
        Tendsto (fun k : ℕ ↦ φ k + 1) atTop atTop := by
      have hSuccTendsto : Tendsto (fun k : ℕ ↦ k + 1) atTop atTop :=
        tendsto_atTop_mono (fun k ↦ Nat.le_add_right k 1) tendsto_id
      convert hSuccTendsto.comp hφ.tendsto_atTop using 1
      funext k
      rfl
    have hTailAlongSubsequence :
        ∀ᶠ k in atTop,
          method.sourcePrimalDualIterate (φ k + 1) = method.primalDualIterate j0 :=
      hIndexTendsto.eventually hTail
    have hTailAlongSubsequenceSymm :
        ∀ᶠ k in atTop,
          (fun _ : ℕ ↦ method.primalDualIterate j0) k =
            method.sourcePrimalDualIterate (φ k + 1) := by
      filter_upwards [hTailAlongSubsequence] with k hk
      simpa using hk.symm
    have hConstTendsto :
        Tendsto
          (fun k : ℕ ↦ method.sourcePrimalDualIterate (φ k + 1))
          atTop
          (nhds (method.primalDualIterate j0)) := by
      -- The accumulating source subsequence is eventually frozen at the first terminated pair.
      exact Tendsto.congr' hTailAlongSubsequenceSymm tendsto_const_nhds
    have hPairEq :
        (xStar, lamStar) = method.primalDualIterate j0 :=
      tendsto_nhds_unique hAccumulation hConstTendsto
    have hxStar : xStar = method.iterate j0 := by
      simpa [LagrangeNewtonMethod.primalDualIterate_eq] using congrArg Prod.fst hPairEq
    have hlamStar : lamStar = method.multiplier j0 := by
      simpa [LagrangeNewtonMethod.primalDualIterate_eq] using congrArg Prod.snd hPairEq
    -- The first terminated stage is a root, and the accumulation pair equals that frozen stage.
    simpa [hxStar, hlamStar] using
      (terminatedAt_iff_isLagrangeNewtonRoot problem method hMethod).1 hj0_term
  · -- TODO: on the no-termination branch, transport the selected Step-2 equation to a limit
    -- direction, compare the rejected previous-quarter sufficient decrease with the transported
    -- merit derivative, and close the contradiction.
    have hAllStagesNotTerminated :
        ∀ j : ℕ, 1 ≤ j → ¬ method.terminatedAt j := by
      intro j hj hTerminatedAtJ
      exact hTerminated ⟨j, hj, hTerminatedAtJ⟩
    have hAccumulationPrimalDual :
        Tendsto
          (fun k : ℕ ↦ method.primalDualIterate (φ k + 1))
          atTop
          (nhds (xStar, lamStar)) := by
      -- On the no-termination branch the source-facing and recorded primal-dual owners agree.
      convert hAccumulation using 1
      funext k
      symm
      exact
        LagrangeNewtonMethod.sourcePrimalDualIterate_eq_primalDualIterate_of_no_termination
          method
          hAllStagesNotTerminated
          (φ k + 1)
    have hMeritLimit :
        Tendsto
          (fun k : ℕ ↦ method.meritFunction (method.iterate (k + 1)) (method.multiplier (k + 1)))
          atTop
          (nhds (lagrangeNewtonMeritFunction problem xStar lamStar)) :=
      meritSequence_tendstoAccumulationMerit
        problem method hMethod hObjectiveC2 hConstraintC2 hφ hAllStagesNotTerminated
        hAccumulationPrimalDual
    by_contra hNotRoot
    have hPositiveMerit :
        0 < lagrangeNewtonMeritFunction problem xStar lamStar :=
      lagrangeNewtonMeritFunction_pos_of_not_root problem hNotRoot
    obtain ⟨hStepTendstoZero, hRejectedPreviousQuarter⟩ :=
      selectedStepSize_tendsto_zero_of_positiveAccumulationMerit
        problem
        method
        hMethod
        hφ
        hAllStagesNotTerminated
        hMeritLimit
        hPositiveMerit
    have hDirectionBounded :=
      selectedDirections_bounded
        problem
        method
        hMethod
        hObjectiveC2
        hConstraintC2
        hBoundedInverse
        hφ
        hAllStagesNotTerminated
        hAccumulationPrimalDual
    obtain ⟨χ, δBar, hχ, hSelectedDirectionSubseq⟩ :=
      selectedDirections_hasClusterPointAlong_of_bounded
        method
        hDirectionBounded
        (ψ := fun k : ℕ ↦ k)
        strictMono_id
    have hAccumulationAlongχ :
        Tendsto
          (fun k : ℕ ↦ method.primalDualIterate (φ (χ k) + 1))
          atTop
          (nhds (xStar, lamStar)) :=
      selectedPrimalDual_tendsto_along_refinement
        method
        hχ
        hAccumulationPrimalDual
    have hSelectedDirectionEqAlongχ :
        ∀ k : ℕ,
          lagrangeNewtonDirectionEquation problem
            (fun x lam ↦ hessianMatrixAt (fun y ↦ problem.lagrangian y lam) x)
            0
            (method.iterate (φ (χ k) + 1))
            (method.multiplier (φ (χ k) + 1))
            (method.pointDirection (φ (χ k) + 1))
            (method.multiplierDirection (φ (χ k) + 1)) = 0 := by
      intro k
      simpa using
        selectedDirectionEquation_eq_zero_along_refinement
          problem
          method
          hMethod
          (φ := φ)
          (ψ := χ)
          hAllStagesNotTerminated
          k
    have hLimitDirectionEq :
        lagrangeNewtonDirectionEquation problem
          (fun x lam ↦ hessianMatrixAt (fun y ↦ problem.lagrangian y lam) x)
          0
          xStar
          lamStar
          δBar.1
          δBar.2 = 0 :=
      selectedLimitDirectionEquation_eq_zero
        problem
        method
        hMethod
        hObjectiveC2
        hConstraintC2
        hAccumulationAlongχ
        hSelectedDirectionSubseq
        hSelectedDirectionEqAlongχ
    have hPreviousQuarterStepAlongχ :
        Tendsto
          (fun k : ℕ ↦ 4 * method.stepSizeAt (φ (χ k) + 1))
          atTop
          (nhds 0) :=
      selectedPreviousQuarterStep_tendsto_zero_along_refinement
        method
        hχ
        hStepTendstoZero
    have hPreviousQuarterStepPos :
        ∀ k : ℕ, 0 < 4 * method.stepSizeAt (φ (χ k) + 1) := by
      intro k
      rw [LagrangeNewtonMethod.stepSizeAt_eq, lagrangeNewtonStepSize_eq]
      positivity
    let currentMerit : ℕ → ℝ :=
      fun k : ℕ ↦
        lagrangeNewtonMeritFunction problem
          (method.iterate (φ (χ k) + 1))
          (method.multiplier (φ (χ k) + 1))
    let trialMerit : ℕ → ℝ :=
      fun k : ℕ ↦
        lagrangeNewtonMeritFunction problem
          (lagrangeNewtonTrialPoint
            (method.iterate (φ (χ k) + 1))
            (method.pointDirection (φ (χ k) + 1))
            (4 * method.stepSizeAt (φ (χ k) + 1)))
          (lagrangeNewtonTrialMultiplier
            (method.multiplier (φ (χ k) + 1))
            (method.multiplierDirection (φ (χ k) + 1))
            (4 * method.stepSizeAt (φ (χ k) + 1)))
    let previousQuarterStep : ℕ → ℝ :=
      fun k : ℕ ↦ 4 * method.stepSizeAt (φ (χ k) + 1)
    let quarterStepQuotient : ℕ → ℝ :=
      fun k : ℕ ↦ (trialMerit k - currentMerit k) / previousQuarterStep k
    have hCurrentMeritTendsto :
        Tendsto currentMerit atTop (nhds (lagrangeNewtonMeritFunction problem xStar lamStar)) := by
      convert hMeritLimit.comp (hφ.tendsto_atTop.comp hχ.tendsto_atTop) using 1
      funext k
      simp [currentMerit, Function.comp, hMethod.meritFunction_eq]
    have hQuarterStepQuotientTendsto :
        Tendsto
          quarterStepQuotient
          atTop
          (nhds (-2 * lagrangeNewtonMeritFunction problem xStar lamStar)) := by
      -- The remaining quarter-step transport lemma turns the source derivative into the actual
      -- rejected previous-quarter quotient limit.
      have hQuarterStepQuotientRaw :
          Tendsto
            (fun k : ℕ ↦
              (lagrangeNewtonMeritFunction problem
                  (lagrangeNewtonTrialPoint
                    (method.iterate (φ (χ k) + 1))
                    (method.pointDirection (φ (χ k) + 1))
                    (4 * method.stepSizeAt (φ (χ k) + 1)))
                  (lagrangeNewtonTrialMultiplier
                    (method.multiplier (φ (χ k) + 1))
                    (method.multiplierDirection (φ (χ k) + 1))
                    (4 * method.stepSizeAt (φ (χ k) + 1))) -
                lagrangeNewtonMeritFunction problem
                  (method.iterate (φ (χ k) + 1))
                  (method.multiplier (φ (χ k) + 1))) /
                (4 * method.stepSizeAt (φ (χ k) + 1)))
            atTop
            (nhds (-2 * lagrangeNewtonMeritFunction problem xStar lamStar)) :=
        lagrangeNewtonMeritQuarterStepQuotient_tendsto_of_limitDirection
          problem
          method
          hObjectiveC2
          hConstraintC2
          hAccumulationAlongχ
          hSelectedDirectionSubseq
          hPreviousQuarterStepAlongχ
          hPreviousQuarterStepPos
          hLimitDirectionEq
      simpa [quarterStepQuotient, trialMerit, currentMerit, previousQuarterStep] using
        hQuarterStepQuotientRaw
    have hRejectedPreviousQuarterAlongχ :
        ∀ᶠ k in atTop,
          ¬ lagrangeNewtonSufficientDecrease
            method.meritFunction
            method.beta
            (method.iterate (φ (χ k) + 1))
            (method.multiplier (φ (χ k) + 1))
            (method.pointDirection (φ (χ k) + 1))
            (method.multiplierDirection (φ (χ k) + 1))
            (4 * method.stepSizeAt (φ (χ k) + 1)) := by
      exact hχ.tendsto_atTop.eventually hRejectedPreviousQuarter
    have hRejectedQuotientLowerBound :
        ∀ᶠ k in atTop,
          -method.beta * currentMerit k < quarterStepQuotient k := by
      filter_upwards [hRejectedPreviousQuarterAlongχ] with k hkRejected
      let α : ℝ := previousQuarterStep k
      have hαPos : 0 < α := hPreviousQuarterStepPos k
      have hStrict :
          (1 - method.beta * α) * currentMerit k < trialMerit k := by
        have hNotLe :
            ¬ lagrangeNewtonSufficientDecrease
              method.meritFunction
              method.beta
              (method.iterate (φ (χ k) + 1))
              (method.multiplier (φ (χ k) + 1))
              (method.pointDirection (φ (χ k) + 1))
              (method.multiplierDirection (φ (χ k) + 1))
              α := by
          simpa [α, previousQuarterStep] using hkRejected
        rw [lagrangeNewtonSufficientDecrease_iff] at hNotLe
        have hNotLe' :
            ¬ trialMerit k ≤ (1 - method.beta * α) * currentMerit k := by
          simpa [trialMerit, currentMerit, α, previousQuarterStep, hMethod.meritFunction_eq]
            using hNotLe
        exact lt_of_not_ge hNotLe'
      have hSlope :
          -method.beta * currentMerit k < (trialMerit k - currentMerit k) / α := by
        have hMul :
            (-method.beta * currentMerit k) * α < trialMerit k - currentMerit k := by
          nlinarith [hStrict]
        exact (lt_div_iff₀ hαPos).2 <| by
          simpa [mul_assoc, mul_comm, mul_left_comm] using hMul
      simpa [quarterStepQuotient, previousQuarterStep, α] using hSlope
    let separatingSlope : ℝ :=
      -(1 + method.beta) * lagrangeNewtonMeritFunction problem xStar lamStar
    have hSeparatingAboveLimit :
        -2 * lagrangeNewtonMeritFunction problem xStar lamStar < separatingSlope := by
      dsimp [separatingSlope]
      nlinarith [hPositiveMerit, method.beta_mem.2]
    have hQuarterStepEventuallyBelow :
        ∀ᶠ k in atTop, quarterStepQuotient k < separatingSlope := by
      exact (tendsto_order.1 hQuarterStepQuotientTendsto).2 _ hSeparatingAboveLimit
    have hCurrentMeritBoundEventually :
        ∀ᶠ k in atTop,
          currentMerit k <
            ((1 + method.beta) / method.beta) * lagrangeNewtonMeritFunction problem xStar lamStar := by
      have hBoundAbove :
          lagrangeNewtonMeritFunction problem xStar lamStar <
            ((1 + method.beta) / method.beta) *
              lagrangeNewtonMeritFunction problem xStar lamStar := by
        have hBetaPos : 0 < method.beta := method.beta_mem.1
        have hRatioGtOne : 1 < (1 + method.beta) / method.beta := by
          have hBetaNe : method.beta ≠ 0 := ne_of_gt hBetaPos
          field_simp [hBetaNe]
          nlinarith [method.beta_mem.2]
        nlinarith [hPositiveMerit, hRatioGtOne]
      exact (tendsto_order.1 hCurrentMeritTendsto).2 _ hBoundAbove
    have hSeparatingBelowRejected :
        ∀ᶠ k in atTop, separatingSlope < -method.beta * currentMerit k := by
      filter_upwards [hCurrentMeritBoundEventually] with k hkBound
      dsimp [separatingSlope]
      have hBetaPos : 0 < method.beta := method.beta_mem.1
      have hkMul :
          method.beta * currentMerit k <
            (1 + method.beta) * lagrangeNewtonMeritFunction problem xStar lamStar := by
        have hScaled := mul_lt_mul_of_pos_left hkBound hBetaPos
        have hBetaNe : method.beta ≠ 0 := ne_of_gt hBetaPos
        have hRight :
            method.beta *
                (((1 + method.beta) / method.beta) *
                  lagrangeNewtonMeritFunction problem xStar lamStar) =
              (1 + method.beta) * lagrangeNewtonMeritFunction problem xStar lamStar := by
          field_simp [hBetaNe]
        exact hRight ▸ hScaled
      nlinarith [hkMul]
    have hEventuallyFalse : ∀ᶠ k : ℕ in (atTop : Filter ℕ), False := by
      filter_upwards
        [hRejectedQuotientLowerBound, hQuarterStepEventuallyBelow, hSeparatingBelowRejected]
        with k hkLower hkUpper hkMiddle
      linarith
    exact
      (inferInstance : NeBot (atTop : Filter ℕ)).ne
        ((Filter.eventually_false_iff_eq_bot).1 hEventuallyFalse)

#print axioms lagrangeNewtonStepSize
#print axioms lagrangeNewtonTrialPoint
#print axioms lagrangeNewtonTrialMultiplier
#print axioms EqualityConstrainedProblem.lagrangeNewtonKKTMatrix
#print axioms _root_.LagrangeNewtonMethod.sourcePrimalDualIterate
#print axioms _root_.LagrangeNewtonMethod.primalDualIterate

end
