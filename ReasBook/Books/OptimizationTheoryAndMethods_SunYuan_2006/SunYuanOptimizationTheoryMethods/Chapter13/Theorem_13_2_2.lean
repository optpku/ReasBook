/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter01.Definition_1_2_3
import SunYuanOptimizationTheoryMethods.Chapter08.Definition_8_1_extra_1
import SunYuanOptimizationTheoryMethods.Chapter08.Theorem_8_2_7
import SunYuanOptimizationTheoryMethods.Chapter13.Algorithm_13_2_1
import SunYuanOptimizationTheoryMethods.Chapter13.Theorem_13_2_2.Accumulation
import SunYuanOptimizationTheoryMethods.Chapter13.Theorem_13_2_2.ConstrainedProblemBridge
import SunYuanOptimizationTheoryMethods.Chapter13.Theorem_13_2_2.SourceAssumptions
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Order.Filter.AtTopBot.Basic

noncomputable section

open Filter
open scoped Matrix.Norms.Frobenius

section

variable {n me mi : ℕ}

local notation "Point" => EuclideanSpace ℝ (Fin n)
local notation "Multiplier" => EuclideanSpace ℝ (Fin (me + mi))

namespace LinearTrustRegionMethod

/-- Helper for Chapter13 Theorem 13.2.2: an inequality inactive at `xStar` keeps a uniform
positive margin along a short segment based at nearby iterates of the accumulation subsequence. -/
theorem eventuallyInactiveConstraint_nonneg_alongScaledWitness
    (method : LinearTrustRegionMethod n me mi)
    {xStar dHat : Point} {φ : ℕ → ℕ}
    (hxStarFeasible : xStar ∈ method.problem.feasibleSet)
    (hxφ : Tendsto (fun k : ℕ ↦ method.iterate (φ k)) atTop (nhds xStar))
    {j : Fin (me + mi)}
    (hj_ineq : j ∈ method.constrainedOptimizationProblem.ineqIndices)
    (hj_not_active :
      j ∉ method.constrainedOptimizationProblem.activeConstraintIndexSet xStar.ofLp) :
    ∃ τj : ℝ, 0 < τj ∧
      ∀ᶠ k : ℕ in atTop, ∀ t, 0 ≤ t → t ≤ τj →
        0 ≤ method.problem.standardConstraint j (method.iterate (φ k) + t • dHat) := by
  let problem8 := method.constrainedOptimizationProblem
  have hxStarBridge : xStar.ofLp ∈ problem8 := by
    exact (method.problem.mem_toConstrainedOptimizationProblem_iff xStar).2 hxStarFeasible
  have hslackBridge :
      j ∈ problem8.ineqIndices ∧ 0 < problem8.constraint j xStar.ofLp := by
    exact
      (problem8.not_mem_activeConstraintIndexSet_iff hxStarBridge j).1 hj_not_active
  have hslack :
      0 < method.problem.standardConstraint j xStar := by
    simpa [problem8, LinearTrustRegionMethod.constrainedOptimizationProblem,
      LinearTrustRegionProblem.toConstrainedOptimizationProblem_constraint_apply] using
      hslackBridge.2
  let slope : ℝ :=
    problem8.linearizedConstraintPairing xStar.ofLp dHat.ofLp j
  let τj : ℝ := method.problem.standardConstraint j xStar / (2 * (|slope| + 1))
  have hτj_pos : 0 < τj := by
    -- The inactive slack at `xStar` is positive, and the denominator is uniformly positive.
    dsimp [τj]
    refine div_pos hslack ?_
    positivity
  have hConstraintTendsto :
      Tendsto
        (fun k : ℕ ↦ method.problem.standardConstraint j (method.iterate (φ k)))
        atTop
        (nhds (method.problem.standardConstraint j xStar)) := by
    exact (method.problem.continuousAt_standardConstraint j xStar).tendsto.comp hxφ
  have hEventuallySlack :
      ∀ᶠ k : ℕ in atTop,
        method.problem.standardConstraint j (method.iterate (φ k)) >
          method.problem.standardConstraint j xStar / 2 := by
    have hNhds :
        Set.Ioi (method.problem.standardConstraint j xStar / 2) ∈
          nhds (method.problem.standardConstraint j xStar) := by
      exact Ioi_mem_nhds (by linarith [hslack])
    exact hConstraintTendsto hNhds
  refine ⟨τj, hτj_pos, ?_⟩
  filter_upwards [hEventuallySlack] with k hk t ht_nonneg ht_le
  have hAbsBound :
      |t * slope| ≤ method.problem.standardConstraint j xStar / 2 := by
    calc
      |t * slope| = t * |slope| := by
        rw [abs_mul, abs_of_nonneg ht_nonneg]
      _ ≤ t * (|slope| + 1) := by
        nlinarith [abs_nonneg slope]
      _ ≤ τj * (|slope| + 1) := by
        exact mul_le_mul_of_nonneg_right ht_le (by positivity)
      _ = method.problem.standardConstraint j xStar / 2 := by
        dsimp [τj]
        field_simp
  have hSlopeLower :
      -(method.problem.standardConstraint j xStar / 2) ≤ t * slope :=
    (abs_le.mp hAbsBound).1
  have hAffine :
      method.problem.standardConstraint j (method.iterate (φ k) + t • dHat) =
        method.problem.standardConstraint j (method.iterate (φ k)) + t * slope := by
    rw [method.problem.standardConstraint_add_smul_eq]
    rw [method.problem.linearizedConstraintPairing_eq_of_affineBasePoint
      j (method.iterate (φ k)) xStar dHat]
  -- Combine eventual positive slack at the iterate with the uniform lower bound for the affine
  -- correction term.
  rw [hAffine]
  linarith

/-- Helper for Chapter13 Theorem 13.2.2: the finitely many inequalities inactive at the
accumulation point `xStar` share one common positive segment length `τ` on which every sampled
iterate `method.iterate (φ k)` keeps those inequalities nonnegative along the ray `t • dHat`. -/
theorem eventuallyInactiveConstraint_nonneg_ofCommonMargin
    (method : LinearTrustRegionMethod n me mi)
    {xStar dHat : Point} {φ : ℕ → ℕ}
    (hxStarFeasible : xStar ∈ method.problem.feasibleSet)
    (hxφ : Tendsto (fun k : ℕ ↦ method.iterate (φ k)) atTop (nhds xStar)) :
    ∃ τ : ℝ, 0 < τ ∧
      ∀ᶠ k : ℕ in atTop,
        ∀ j : Fin (me + mi), ∀ t, 0 ≤ t → t ≤ τ →
          j ∈ method.constrainedOptimizationProblem.ineqIndices →
            j ∉ method.constrainedOptimizationProblem.activeConstraintIndexSet xStar.ofLp →
              0 ≤ method.problem.standardConstraint j (method.iterate (φ k) + t • dHat) := by
  classical
  let problem8 := method.constrainedOptimizationProblem
  have hInactiveData :
      ∀ j : Fin (me + mi),
        ∃ τj : ℝ, 0 < τj ∧
          ∀ᶠ k : ℕ in atTop,
            ∀ t, 0 ≤ t → t ≤ τj →
              j ∈ problem8.ineqIndices →
                j ∉ problem8.activeConstraintIndexSet xStar.ofLp →
                  0 ≤ method.problem.standardConstraint j (method.iterate (φ k) + t • dHat) := by
    intro j
    by_cases hInactive :
        j ∈ problem8.ineqIndices ∧ j ∉ problem8.activeConstraintIndexSet xStar.ofLp
    · rcases method.eventuallyInactiveConstraint_nonneg_alongScaledWitness
        hxStarFeasible
        hxφ
        hInactive.1
        hInactive.2 with ⟨τj, hτj_pos, hEventually⟩
      refine ⟨τj, hτj_pos, ?_⟩
      exact hEventually.mono fun k hk t ht_nonneg ht_le _ _ ↦ hk t ht_nonneg ht_le
    · refine ⟨1, zero_lt_one, ?_⟩
      exact
        Eventually.of_forall fun k t ht_nonneg ht_le hj_ineq hj_not_active ↦
          False.elim (hInactive ⟨hj_ineq, hj_not_active⟩)
  choose τInactive hτInactivePos hInactiveEventually using hInactiveData
  by_cases hCount : me + mi = 0
  · refine ⟨1, zero_lt_one, ?_⟩
    have hEmpty : IsEmpty (Fin (me + mi)) := by
      simpa [hCount] using (inferInstance : IsEmpty (Fin 0))
    exact Eventually.of_forall fun k j ↦ False.elim (hEmpty.false j)
  · have hPos : 0 < me + mi := Nat.pos_iff_ne_zero.mpr hCount
    let _ : Nonempty (Fin (me + mi)) := ⟨⟨0, hPos⟩⟩
    let τ : ℝ := Finset.univ.inf' Finset.univ_nonempty τInactive
    have hτ_pos : 0 < τ := by
      dsimp [τ]
      exact (Finset.lt_inf'_iff _).2 fun j _ ↦ hτInactivePos j
    have hτ_le : ∀ j : Fin (me + mi), τ ≤ τInactive j := by
      intro j
      dsimp [τ]
      exact Finset.inf'_le _ (Finset.mem_univ j)
    have hInactiveAll :
        ∀ᶠ k : ℕ in atTop,
          ∀ j : Fin (me + mi), ∀ t, 0 ≤ t → t ≤ τInactive j →
            j ∈ problem8.ineqIndices →
              j ∉ problem8.activeConstraintIndexSet xStar.ofLp →
                0 ≤ method.problem.standardConstraint j (method.iterate (φ k) + t • dHat) := by
      rw [Filter.eventually_all]
      intro j
      exact hInactiveEventually j
    refine ⟨τ, hτ_pos, ?_⟩
    filter_upwards [hInactiveAll] with k hk j t ht_nonneg ht_le hj_ineq hj_not_active
    exact hk j t ht_nonneg (le_trans ht_le (hτ_le j)) hj_ineq hj_not_active

/-- Helper for Chapter13 Theorem 13.2.2: a normalized linearized-feasible witness `dHat` at the
accumulation point `xStar` yields actual Stage-2 feasible competitors `t • dHat` for all
sufficiently small `t` along the sampled active subsequence. -/
theorem eventuallyStageFeasibleSmul_ofCommonInactiveMargin
    (method : LinearTrustRegionMethod n me mi)
    {xStar dHat : Point} {φ : ℕ → ℕ}
    (hxStarFeasible : xStar ∈ method.problem.feasibleSet)
    (hactive : ∀ k : ℕ, method.active (φ k))
    (hxφ : Tendsto (fun k : ℕ ↦ method.iterate (φ k)) atTop (nhds xStar))
    (hdHatNorm : linftyPointNorm dHat ≤ 1)
    (hdHatLinearized :
      dHat.ofLp ∈ method.constrainedOptimizationProblem.linearizedFeasibleDirectionSet xStar.ofLp) :
    ∃ τ : ℝ, 0 < τ ∧
      ∀ᶠ k : ℕ in atTop,
        ∀ t, 0 ≤ t → t ≤ min τ (method.radius (φ k)) →
          t • dHat ∈ LinearTrustRegion.feasibleSteps method.problem (method.stageState (φ k)) := by
  let problem := method.problem
  let problem8 := method.constrainedOptimizationProblem
  rcases
      (problem8.mem_linearizedFeasibleDirectionSet_iff_explicit xStar.ofLp dHat.ofLp).1
        hdHatLinearized with
    ⟨_, _, hEqLinearized, hIneqLinearized⟩
  rcases method.eventuallyInactiveConstraint_nonneg_ofCommonMargin
      hxStarFeasible
      hxφ with
    ⟨τ, hτ_pos, hInactiveEventually⟩
  refine ⟨τ, hτ_pos, ?_⟩
  filter_upwards [hInactiveEventually] with k hk t ht_nonneg ht_le
  refine ⟨?_, ?_⟩
  · -- Open the source feasible-set coordinates and handle the equality and inequality blocks
    -- separately.
    rw [LinearTrustRegionProblem.mem_feasibleSet_iff]
    constructor
    · ext i
      have hIterateFeasible :
          method.iterate (φ k) ∈ method.problem.feasibleSet :=
        method.iterate_mem_feasibleSet (φ k) (hactive k)
      have hiEq :
          Fin.castAdd mi i ∈ problem8.eqIndices := by
        -- The first `me` coordinates remain the equality block in the Chapter 8 owner.
        simpa [LinearTrustRegionProblem.toConstrainedOptimizationProblem,
          ConstrainedOptimizationProblem.eqIndices,
          LinearTrustRegionProblem.toStandardConstrainedOptimizationProblem,
          StandardConstrainedOptimizationProblem.eqIndices] using i.is_lt
      have hIterateResidual :
          method.problem.standardConstraint (Fin.castAdd mi i) (method.iterate (φ k)) = 0 := by
        have hcoordEq :
            method.problem.equalityValues (method.iterate (φ k)) =
              method.problem.equalityRhs :=
          (LinearTrustRegionProblem.mem_feasibleSet_iff _ _).1 hIterateFeasible |>.1
        have hcoord :
            Matrix.mulVec (Matrix.transpose problem.equalityMatrix)
                (method.iterate (φ k)).ofLp i =
              problem.equalityRhs i := by
          change
            (problem.equalityValues (method.iterate (φ k))) i = problem.equalityRhs i
          simpa [LinearTrustRegionProblem.equalityValues] using
            congrArg (fun y ↦ y.ofLp i) hcoordEq
        rw [method.problem.standardConstraint_castAdd_eq]
        exact sub_eq_zero.mpr hcoord
      have hTrialResidual :
          method.problem.standardConstraint
              (Fin.castAdd mi i)
              (method.iterate (φ k) + t • dHat) = 0 := by
        -- Equality residuals stay zero because the linearized equality pairing of `dHat`
        -- vanishes at `xStar`, hence also at the sampled iterate.
        calc
          method.problem.standardConstraint
              (Fin.castAdd mi i)
              (method.iterate (φ k) + t • dHat)
              =
                method.problem.standardConstraint (Fin.castAdd mi i) (method.iterate (φ k)) +
                  t * problem8.linearizedConstraintPairing
                    (method.iterate (φ k)).ofLp dHat.ofLp (Fin.castAdd mi i) := by
                        rw [method.problem.standardConstraint_add_smul_eq]
          _ =
                method.problem.standardConstraint (Fin.castAdd mi i) (method.iterate (φ k)) +
                  t * problem8.linearizedConstraintPairing xStar.ofLp dHat.ofLp
                    (Fin.castAdd mi i) := by
                        rw [method.problem.linearizedConstraintPairing_eq_of_affineBasePoint
                          (Fin.castAdd mi i)
                          (method.iterate (φ k))
                          xStar
                          dHat]
          _ = 0 := by
                rw [hIterateResidual, hEqLinearized _ hiEq]
                ring
      have hcoord :
          Matrix.mulVec (Matrix.transpose method.problem.equalityMatrix)
              (method.iterate (φ k) + t • dHat).ofLp i -
            method.problem.equalityRhs i = 0 := by
        simpa [LinearTrustRegionProblem.standardConstraint_castAdd_eq] using hTrialResidual
      exact sub_eq_zero.mp hcoord
    · intro i
      have hiIneq :
          Fin.natAdd me i ∈ problem8.ineqIndices := by
        -- The trailing block `Fin.natAdd me i` is always an inequality index.
        simpa [LinearTrustRegionProblem.toConstrainedOptimizationProblem,
          ConstrainedOptimizationProblem.ineqIndices] using
          ((StandardConstrainedOptimizationProblem.mem_ineqIndices_iff
            problem.toStandardConstrainedOptimizationProblem (Fin.natAdd me i)).2
            (Nat.le_add_right me i.1))
      by_cases hActive :
          Fin.natAdd me i ∈
            problem8.activeConstraintIndexSet xStar.ofLp
      · have hZero :
            method.problem.standardConstraint (Fin.natAdd me i) xStar = 0 :=
          (method.problem.natAdd_mem_activeConstraintIndexSet_iff xStar i).1 hActive
        have hActiveIneq :
            Fin.natAdd me i ∈
              problem8.activeIneqIndexSet xStar.ofLp := by
          -- On the inequality block, active-constraint membership is the same as active
          -- inequality membership once the residual vanishes.
          exact
            (problem8.mem_activeIneqIndexSet_iff xStar.ofLp (Fin.natAdd me i)).2
              ⟨hiIneq, by
                simpa [problem8, LinearTrustRegionMethod.constrainedOptimizationProblem,
                  LinearTrustRegionProblem.toConstrainedOptimizationProblem_constraint_apply]
                  using hZero⟩
        have hIterateFeasible :
            method.iterate (φ k) ∈ method.problem.feasibleSet :=
          method.iterate_mem_feasibleSet (φ k) (hactive k)
        have hIterateResidualNonneg :
            0 ≤ method.problem.standardConstraint (Fin.natAdd me i) (method.iterate (φ k)) := by
          rw [method.problem.standardConstraint_natAdd_nonneg_iff]
          exact (LinearTrustRegionProblem.mem_feasibleSet_iff _ _).1 hIterateFeasible |>.2 i
        have hPairNonneg :
            0 ≤ problem8.linearizedConstraintPairing xStar.ofLp dHat.ofLp (Fin.natAdd me i) :=
          hIneqLinearized _ hActiveIneq
        have hTrialResidualNonneg :
            0 ≤
              method.problem.standardConstraint
                (Fin.natAdd me i)
                (method.iterate (φ k) + t • dHat) := by
          -- Active inequalities start feasible at the iterate and the linearized pairing of
          -- `dHat` is nonnegative on the active set.
          rw [method.problem.standardConstraint_add_smul_eq]
          rw [method.problem.linearizedConstraintPairing_eq_of_affineBasePoint
            (Fin.natAdd me i)
            (method.iterate (φ k))
            xStar
            dHat]
          nlinarith
        exact
          (method.problem.standardConstraint_natAdd_nonneg_iff
            i
            (method.iterate (φ k) + t • dHat)).1 hTrialResidualNonneg
      · have hTrialResidualNonneg :
            0 ≤
              method.problem.standardConstraint
                (Fin.natAdd me i)
                (method.iterate (φ k) + t • dHat) :=
          hk
            (Fin.natAdd me i)
            t
            ht_nonneg
            (le_trans ht_le (min_le_left _ _))
            hiIneq
            hActive
        -- Inactive inequalities are handled by the common-margin segment bound.
        exact
          (method.problem.standardConstraint_natAdd_nonneg_iff
            i
            (method.iterate (φ k) + t • dHat)).1 hTrialResidualNonneg
  · have ht_radius : t ≤ method.radius (φ k) :=
      le_trans ht_le (min_le_right _ _)
    -- The normalization `‖dHat‖∞ ≤ 1` turns the scalar bound on `t` into the trust-region
    -- radius bound for the scaled competitor `t • dHat`.
    calc
      linftyPointNorm (t • dHat) = t * linftyPointNorm dHat := by
        change ‖t • dHat.ofLp‖ = t * ‖dHat.ofLp‖
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht_nonneg]
      _ ≤ t * 1 := by
        exact mul_le_mul_of_nonneg_left hdHatNorm ht_nonneg
      _ ≤ method.radius (φ k) := by
        simpa using ht_radius
      _ = (method.stageState (φ k)).radius := by
        rfl

/-- Helper for Chapter13 Theorem 13.2.2: an inequality inactive at the feasible base point
`xStar` keeps a positive slack margin along a short ray `xStar + t • dHat`. -/
theorem inactiveConstraint_nonneg_alongScaledWitnessAtBase
    (method : LinearTrustRegionMethod n me mi)
    {xStar dHat : Point}
    (hxStarFeasible : xStar ∈ method.problem.feasibleSet)
    {j : Fin (me + mi)}
    (hj_ineq : j ∈ method.constrainedOptimizationProblem.ineqIndices)
    (hj_not_active :
      j ∉ method.constrainedOptimizationProblem.activeConstraintIndexSet xStar.ofLp) :
    ∃ τj : ℝ, 0 < τj ∧
      ∀ t, 0 ≤ t → t ≤ τj →
        0 ≤ method.problem.standardConstraint j (xStar + t • dHat) := by
  let problem8 := method.constrainedOptimizationProblem
  have hxStarBridge : xStar.ofLp ∈ problem8 := by
    exact (method.problem.mem_toConstrainedOptimizationProblem_iff xStar).2 hxStarFeasible
  have hslackBridge :
      j ∈ problem8.ineqIndices ∧ 0 < problem8.constraint j xStar.ofLp := by
    exact
      (problem8.not_mem_activeConstraintIndexSet_iff hxStarBridge j).1 hj_not_active
  have hslack :
      0 < method.problem.standardConstraint j xStar := by
    simpa [problem8, LinearTrustRegionMethod.constrainedOptimizationProblem,
      LinearTrustRegionProblem.toConstrainedOptimizationProblem_constraint_apply] using
      hslackBridge.2
  let slope : ℝ :=
    problem8.linearizedConstraintPairing xStar.ofLp dHat.ofLp j
  let τj : ℝ := method.problem.standardConstraint j xStar / (2 * (|slope| + 1))
  have hτj_pos : 0 < τj := by
    -- The inactive slack at `xStar` is positive, and the denominator stays positive.
    dsimp [τj]
    refine div_pos hslack ?_
    positivity
  refine ⟨τj, hτj_pos, ?_⟩
  intro t ht_nonneg ht_le
  have hAbsBound :
      |t * slope| ≤ method.problem.standardConstraint j xStar / 2 := by
    calc
      |t * slope| = t * |slope| := by
        rw [abs_mul, abs_of_nonneg ht_nonneg]
      _ ≤ t * (|slope| + 1) := by
        nlinarith [abs_nonneg slope]
      _ ≤ τj * (|slope| + 1) := by
        exact mul_le_mul_of_nonneg_right ht_le (by positivity)
      _ = method.problem.standardConstraint j xStar / 2 := by
        dsimp [τj]
        field_simp
  have hSlopeLower :
      -(method.problem.standardConstraint j xStar / 2) ≤ t * slope :=
    (abs_le.mp hAbsBound).1
  have hAffine :
      method.problem.standardConstraint j (xStar + t • dHat) =
        method.problem.standardConstraint j xStar + t * slope := by
    rw [method.problem.standardConstraint_add_smul_eq]
  -- Combine the positive inactive slack with the affine correction term along the ray.
  rw [hAffine]
  linarith

/-- Helper for Chapter13 Theorem 13.2.2: the finitely many inequalities inactive at the feasible
base point `xStar` share one common positive ray length `τ` on which `xStar + t • dHat`
preserves all of those inactive inequalities. -/
theorem inactiveConstraint_nonneg_ofCommonMarginAtBase
    (method : LinearTrustRegionMethod n me mi)
    {xStar dHat : Point}
    (hxStarFeasible : xStar ∈ method.problem.feasibleSet) :
    ∃ τ : ℝ, 0 < τ ∧
      ∀ j : Fin (me + mi), ∀ t, 0 ≤ t → t ≤ τ →
        j ∈ method.constrainedOptimizationProblem.ineqIndices →
          j ∉ method.constrainedOptimizationProblem.activeConstraintIndexSet xStar.ofLp →
            0 ≤ method.problem.standardConstraint j (xStar + t • dHat) := by
  classical
  let problem8 := method.constrainedOptimizationProblem
  have hInactiveData :
      ∀ j : Fin (me + mi),
        ∃ τj : ℝ, 0 < τj ∧
          ∀ t, 0 ≤ t → t ≤ τj →
            j ∈ problem8.ineqIndices →
              j ∉ problem8.activeConstraintIndexSet xStar.ofLp →
                0 ≤ method.problem.standardConstraint j (xStar + t • dHat) := by
    intro j
    by_cases hInactive :
        j ∈ problem8.ineqIndices ∧
          j ∉ problem8.activeConstraintIndexSet xStar.ofLp
    · rcases method.inactiveConstraint_nonneg_alongScaledWitnessAtBase
        hxStarFeasible
        hInactive.1
        hInactive.2 with ⟨τj, hτj_pos, hTauj⟩
      refine ⟨τj, hτj_pos, ?_⟩
      intro t ht_nonneg ht_le _ _
      exact hTauj t ht_nonneg ht_le
    · refine ⟨1, zero_lt_one, ?_⟩
      intro t ht_nonneg ht_le hj_ineq hj_not_active
      exact False.elim (hInactive ⟨hj_ineq, hj_not_active⟩)
  choose τInactive hτInactivePos hInactiveAll using hInactiveData
  by_cases hCount : me + mi = 0
  · refine ⟨1, zero_lt_one, ?_⟩
    have hEmpty : IsEmpty (Fin (me + mi)) := by
      simpa [hCount] using (inferInstance : IsEmpty (Fin 0))
    intro j
    exact False.elim (hEmpty.false j)
  · have hPos : 0 < me + mi := Nat.pos_iff_ne_zero.mpr hCount
    let _ : Nonempty (Fin (me + mi)) := ⟨⟨0, hPos⟩⟩
    let τ : ℝ := Finset.univ.inf' Finset.univ_nonempty τInactive
    have hτ_pos : 0 < τ := by
      dsimp [τ]
      exact (Finset.lt_inf'_iff _).2 fun j _ ↦ hτInactivePos j
    have hτ_le : ∀ j : Fin (me + mi), τ ≤ τInactive j := by
      intro j
      dsimp [τ]
      exact Finset.inf'_le _ (Finset.mem_univ j)
    refine ⟨τ, hτ_pos, ?_⟩
    intro j t ht_nonneg ht_le hj_ineq hj_not_active
    exact hInactiveAll j t ht_nonneg (le_trans ht_le (hτ_le j)) hj_ineq hj_not_active

/-- Helper for Chapter13 Theorem 13.2.2: a nonzero linearized-feasible witness `dHat` at the
feasible accumulation point `xStar` is already a source feasible direction of
`method.problem.feasibleSet` at `xStar`. -/
theorem feasibleDirectionAt_of_linearizedFeasibleDirection
    (method : LinearTrustRegionMethod n me mi)
    {xStar dHat : Point}
    (hxStarFeasible : xStar ∈ method.problem.feasibleSet)
    (hdHatNonzero : dHat ≠ 0)
    (hdHatLinearized :
      dHat.ofLp ∈ method.constrainedOptimizationProblem.linearizedFeasibleDirectionSet xStar.ofLp) :
    IsFeasibleDirectionAt method.problem.feasibleSet xStar dHat := by
  let problem := method.problem
  let problem8 := method.constrainedOptimizationProblem
  rcases
      (problem8.mem_linearizedFeasibleDirectionSet_iff_explicit xStar.ofLp dHat.ofLp).1
        hdHatLinearized with
    ⟨_, _, hEqLinearized, hIneqLinearized⟩
  rcases method.inactiveConstraint_nonneg_ofCommonMarginAtBase
      hxStarFeasible with ⟨τ, hτ_pos, hInactive⟩
  refine ⟨hdHatNonzero, ⟨τ, hτ_pos, ?_⟩⟩
  intro t ht
  have ht_nonneg : 0 ≤ t := ht.1
  have ht_le : t ≤ τ := ht.2
  -- Open the defining equalities and inequalities and transport the linearized constraints to the
  -- short feasible ray at `xStar`.
  rw [LinearTrustRegionProblem.mem_feasibleSet_iff]
  constructor
  · ext i
    have hiEq :
        Fin.castAdd mi i ∈ problem8.eqIndices := by
      -- The leading `me` coordinates stay in the equality block of the Chapter 8 bridge.
      simpa [LinearTrustRegionProblem.toConstrainedOptimizationProblem,
        ConstrainedOptimizationProblem.eqIndices,
        LinearTrustRegionProblem.toStandardConstrainedOptimizationProblem,
        StandardConstrainedOptimizationProblem.eqIndices] using i.is_lt
    have hxResidual :
        problem.standardConstraint (Fin.castAdd mi i) xStar = 0 := by
      have hxEq :
          problem.equalityValues xStar = problem.equalityRhs :=
        (LinearTrustRegionProblem.mem_feasibleSet_iff _ _).1 hxStarFeasible |>.1
      have hcoord :
          Matrix.mulVec (Matrix.transpose problem.equalityMatrix) xStar.ofLp i =
            problem.equalityRhs i := by
        change (problem.equalityValues xStar) i = problem.equalityRhs i
        simpa [LinearTrustRegionProblem.equalityValues] using
          congrArg (fun y ↦ y.ofLp i) hxEq
      rw [problem.standardConstraint_castAdd_eq]
      exact sub_eq_zero.mpr hcoord
    have hPairZero :
        problem8.linearizedConstraintPairing
            xStar.ofLp dHat.ofLp (Fin.castAdd mi i) = 0 :=
      hEqLinearized (Fin.castAdd mi i) hiEq
    have hTrialResidual :
        problem.standardConstraint (Fin.castAdd mi i) (xStar + t • dHat) = 0 := by
      calc
        problem.standardConstraint (Fin.castAdd mi i) (xStar + t • dHat)
            = problem.standardConstraint (Fin.castAdd mi i) xStar +
                t * problem8.linearizedConstraintPairing
                  xStar.ofLp dHat.ofLp (Fin.castAdd mi i) := by
                    rw [problem.standardConstraint_add_smul_eq]
        _ = 0 := by rw [hxResidual, hPairZero]; ring
    change
      Matrix.mulVec (Matrix.transpose problem.equalityMatrix) (xStar + t • dHat).ofLp i =
        problem.equalityRhs i
    rw [problem.standardConstraint_castAdd_eq] at hTrialResidual
    exact sub_eq_zero.mp hTrialResidual
  · intro i
    by_cases hi_active :
        Fin.natAdd me i ∈ problem8.activeConstraintIndexSet xStar.ofLp
    · have hxResidualNonneg :
          0 ≤ problem.standardConstraint (Fin.natAdd me i) xStar := by
        rw [problem.standardConstraint_natAdd_nonneg_iff]
        exact (LinearTrustRegionProblem.mem_feasibleSet_iff _ _).1 hxStarFeasible |>.2 i
      have hActiveIneq :
          Fin.natAdd me i ∈ problem8.activeIneqIndexSet xStar.ofLp := by
        exact
          (problem8.mem_activeIneqIndexSet_iff xStar.ofLp (Fin.natAdd me i)).2
            ⟨by
              simpa [LinearTrustRegionProblem.toConstrainedOptimizationProblem,
                ConstrainedOptimizationProblem.ineqIndices] using
                ((StandardConstrainedOptimizationProblem.mem_ineqIndices_iff
                  problem.toStandardConstrainedOptimizationProblem (Fin.natAdd me i)).2
                  (Nat.le_add_right me i.1)),
              (problem.natAdd_mem_activeConstraintIndexSet_iff xStar i).1 hi_active⟩
      have hPairNonneg :
          0 ≤ problem8.linearizedConstraintPairing
            xStar.ofLp dHat.ofLp (Fin.natAdd me i) :=
        hIneqLinearized (Fin.natAdd me i) hActiveIneq
      have hAffine :
          problem.standardConstraint (Fin.natAdd me i) (xStar + t • dHat) =
            problem.standardConstraint (Fin.natAdd me i) xStar +
              t * problem8.linearizedConstraintPairing
                xStar.ofLp dHat.ofLp (Fin.natAdd me i) := by
        rw [problem.standardConstraint_add_smul_eq]
      have hTrialResidualNonneg :
          0 ≤ problem.standardConstraint (Fin.natAdd me i) (xStar + t • dHat) := by
        rw [hAffine]
        exact add_nonneg hxResidualNonneg (mul_nonneg ht_nonneg hPairNonneg)
      -- Active inequalities keep nonnegative residual because both the base residual and the
      -- linearized pairing are nonnegative.
      exact (problem.standardConstraint_natAdd_nonneg_iff i (xStar + t • dHat)).1
        hTrialResidualNonneg
    · have hTrialResidualNonneg :
          0 ≤ problem.standardConstraint (Fin.natAdd me i) (xStar + t • dHat) :=
        hInactive (Fin.natAdd me i) t ht_nonneg ht_le (by
          -- The trailing index `Fin.natAdd me i` is always an inequality index.
          simpa [LinearTrustRegionProblem.toConstrainedOptimizationProblem,
            ConstrainedOptimizationProblem.ineqIndices] using
            ((StandardConstrainedOptimizationProblem.mem_ineqIndices_iff
              problem.toStandardConstrainedOptimizationProblem (Fin.natAdd me i)).2
              (Nat.le_add_right me i.1))) hi_active
      exact (problem.standardConstraint_natAdd_nonneg_iff i (xStar + t • dHat)).1
        hTrialResidualNonneg

/-- Helper for Chapter13 Theorem 13.2.2: an eventual stage-feasibility package for all small
scaled copies `t • dHat` upgrades `dHat` to an eventual source feasible direction of the sampled
iterates. -/
theorem eventuallyPosTangentConeAt_of_eventuallyStageFeasibleSmul
    (method : LinearTrustRegionMethod n me mi)
    {dHat : Point} {φ : ℕ → ℕ} {τ : ℝ}
    (hdHatNonzero : dHat ≠ 0)
    (hτ : 0 < τ)
    (hStageFeasible :
      ∀ᶠ k : ℕ in atTop,
        ∀ t, 0 ≤ t → t ≤ min τ (method.radius (φ k)) →
          t • dHat ∈ LinearTrustRegion.feasibleSteps method.problem (method.stageState (φ k))) :
    ∀ᶠ k : ℕ in atTop,
      dHat ∈ tangentConeAt ℝ method.problem.feasibleSet (method.iterate (φ k)) := by
  filter_upwards [hStageFeasible] with k hk
  have hδ_pos : 0 < min τ (method.radius (φ k)) := by
    refine lt_min hτ ?_
    change 0 < (method.stageState (φ k)).radius
    exact (method.stageState (φ k)).radius_pos
  have hDir :
      IsFeasibleDirectionAt method.problem.feasibleSet (method.iterate (φ k)) dHat := by
    refine ⟨hdHatNonzero, ⟨min τ (method.radius (φ k)), hδ_pos, ?_⟩⟩
    intro t ht
    have ht_stage :
        t • dHat ∈ LinearTrustRegion.feasibleSteps method.problem (method.stageState (φ k)) :=
      hk t ht.1 ht.2
    have hTrial :
        (method.stageState (φ k)).iterate + t • dHat ∈ method.problem.feasibleSet :=
      (mem_linearTrustRegionStageFeasible_iff method.problem (method.stageState (φ k))
        (t • dHat)).1 ht_stage |>.1
    -- Forget the trust-region bound and keep only feasibility of the sampled trial segment.
    simpa [LinearTrustRegionMethod.iterate] using hTrial
  exact hDir.mem_tangentConeAt

end LinearTrustRegionMethod

open LinearTrustRegionProblem

/-- Helper for Chapter13 Theorem 13.2.2: the feasible set cut out by the source linear equality
and inequality constraints is convex. -/
theorem LinearTrustRegionProblem.convex_feasibleSet
    (problem : LinearTrustRegionProblem n me mi) :
    Convex ℝ problem.feasibleSet := by
  intro x hx y hy a b ha hb hab
  rw [LinearTrustRegionProblem.mem_feasibleSet_iff] at hx hy ⊢
  constructor
  · -- The equality block is affine in the iterate, so convex combinations preserve the fixed
    -- right-hand side exactly.
    calc
      problem.equalityValues (a • x + b • y)
          = a • problem.equalityValues x + b • problem.equalityValues y := by
              ext i
              simp [LinearTrustRegionProblem.equalityValues, Matrix.mulVec_add,
                Matrix.mulVec_smul]
      _ = a • problem.equalityRhs + b • problem.equalityRhs := by rw [hx.1, hy.1]
      _ = problem.equalityRhs := by
            ext i
            calc
              a * problem.equalityRhs i + b * problem.equalityRhs i
                  = (a + b) * problem.equalityRhs i := by ring
              _ = problem.equalityRhs i := by simp [hab]
  · intro i
    have hxI := hx.2 i
    have hyI := hy.2 i
    have hValues :
        problem.inequalityValues (a • x + b • y) i =
          a * problem.inequalityValues x i + b * problem.inequalityValues y i := by
      simp [LinearTrustRegionProblem.inequalityValues, Matrix.mulVec_add, Matrix.mulVec_smul]
    have hxScaled :
        a * problem.inequalityRhs i ≤ a * problem.inequalityValues x i := by
      exact mul_le_mul_of_nonneg_left hxI ha
    have hyScaled :
        b * problem.inequalityRhs i ≤ b * problem.inequalityValues y i := by
      exact mul_le_mul_of_nonneg_left hyI hb
    rw [hValues]
    calc
      problem.inequalityRhs i = (a + b) * problem.inequalityRhs i := by simp [hab]
      _ = a * problem.inequalityRhs i + b * problem.inequalityRhs i := by ring
      _ ≤ a * problem.inequalityValues x i + b * problem.inequalityValues y i := by
        exact add_le_add hxScaled hyScaled

/-- Helper for Chapter13 Theorem 13.2.2: the predicted reduction at stage `k` dominates the
model decrease of any other trust-region-feasible competitor because Step 2 chooses a minimizer. -/
theorem LinearTrustRegionMethod.predictedReduction_ge_modelDecrease_of_mem_stageFeasible
    (method : LinearTrustRegionMethod n me mi) (k : ℕ) (d : Point)
    (hd : d ∈ LinearTrustRegion.feasibleSteps method.problem (method.stageState k)) :
    LinearTrustRegion.model method.problem (method.stageState k)
        (method.stageSubproblem k).modelGradient 0 -
      LinearTrustRegion.model method.problem (method.stageState k)
        (method.stageSubproblem k).modelGradient d ≤
      LinearTrustRegion.predictedReduction method.problem
        (method.stageState k) (method.stageSubproblem k) := by
  -- Compare the chosen Step-2 direction against the feasible competitor `d` inside the same
  -- subproblem and then rewrite the predicted reduction definition.
  have hmin := (method.stageSubproblem k).direction_minimizes d hd
  dsimp [LinearTrustRegion.predictedReduction]
  linarith

/-- Helper for Chapter13 Theorem 13.2.2: on every active stage, comparing the Step-2 minimizer
against the zero step shows that the predicted reduction is nonnegative. -/
theorem LinearTrustRegionMethod.predictedReduction_nonneg
    (method : LinearTrustRegionMethod n me mi) (k : ℕ) (hk : method.active k) :
    0 ≤
      LinearTrustRegion.predictedReduction method.problem
        (method.stageState k) (method.stageSubproblem k) := by
  have hZeroFeasible :
      (0 : Point) ∈ LinearTrustRegion.feasibleSteps method.problem (method.stageState k) := by
    refine ⟨?_, ?_⟩
    · -- The zero step keeps the active iterate feasible.
      simpa [LinearTrustRegionMethod.iterate, add_comm, add_left_comm, add_assoc] using
        method.iterate_mem_feasibleSet k hk
    · -- The trust-region radius is positive, so it contains the zero step.
      simp [linftyPointNorm, (method.stageState k).radius_pos.le]
  have hCompare :=
    method.predictedReduction_ge_modelDecrease_of_mem_stageFeasible k 0 hZeroFeasible
  -- The model decrease at the zero step vanishes identically.
  simpa [LinearTrustRegion.model] using hCompare

/-- Helper for Chapter13 Theorem 13.2.2: on an accepted active stage with ratio at least
`1 / 4`, the objective drop is at least one quarter of the predicted reduction. -/
theorem LinearTrustRegionMethod.objectiveDrop_ge_quarter_predictedReduction_of_ratio_ge_quarter
    (method : LinearTrustRegionMethod n me mi)
    (k : ℕ) (hk : method.active k) (hcontinue : ¬ method.stageStops k)
    (hRatio : (1 / 4 : ℝ) ≤ method.acceptanceRatio k) :
    (1 / 4 : ℝ) *
        LinearTrustRegion.predictedReduction method.problem
          (method.stageState k) (method.stageSubproblem k) ≤
      method.problem.objective (method.iterate k) -
        method.problem.objective (method.iterate (k + 1)) := by
  have hPredNonneg := method.predictedReduction_nonneg k hk
  have hRatioPos : 0 < method.acceptanceRatio k := by
    linarith
  have hPredPos :
      0 <
        LinearTrustRegion.predictedReduction method.problem
          (method.stageState k) (method.stageSubproblem k) := by
    by_contra hPredNotPos
    have hPredZero :
        LinearTrustRegion.predictedReduction method.problem
            (method.stageState k) (method.stageSubproblem k) = 0 :=
      le_antisymm (le_of_not_gt hPredNotPos) hPredNonneg
    have hRatioZero : method.acceptanceRatio k = 0 := by
      simp [LinearTrustRegionMethod.acceptanceRatio, LinearTrustRegion.acceptanceRatio, hPredZero]
    exact hRatioPos.ne' hRatioZero
  have hActualEq :
      LinearTrustRegion.actualReduction method.problem
          (method.stageState k) (method.direction k) =
        method.acceptanceRatio k *
          LinearTrustRegion.predictedReduction method.problem
            (method.stageState k) (method.stageSubproblem k) := by
    -- Once the predicted reduction is positive, clear the source ratio formula back to actual
    -- reduction.
    unfold LinearTrustRegionMethod.acceptanceRatio LinearTrustRegion.acceptanceRatio
    field_simp [hPredPos.ne']
    simp [LinearTrustRegionMethod.direction]
  have hIterateSucc := method.iterate_succ_eq k hk hcontinue
  have hNextEq :
      method.iterate (k + 1) =
        (method.stageState k).iterate + (method.stageSubproblem k).direction := by
    -- A positive ratio accepts the Step-2 trial point.
    simpa [LinearTrustRegionMethod.iterate, LinearTrustRegionMethod.direction,
      LinearTrustRegion.nextIterate, hRatioPos] using hIterateSucc
  have hActualReductionEq :
      LinearTrustRegion.actualReduction method.problem
          (method.stageState k) (method.direction k) =
        method.problem.objective (method.iterate k) -
          method.problem.objective (method.iterate (k + 1)) := by
    -- Rewrite the actual reduction through the accepted iterate update.
    rw [hNextEq]
    simp [LinearTrustRegionMethod.iterate, LinearTrustRegionMethod.direction,
      LinearTrustRegion.actualReduction]
  calc
    (1 / 4 : ℝ) *
        LinearTrustRegion.predictedReduction method.problem
          (method.stageState k) (method.stageSubproblem k)
        ≤
          method.acceptanceRatio k *
            LinearTrustRegion.predictedReduction method.problem
              (method.stageState k) (method.stageSubproblem k) := by
                exact mul_le_mul_of_nonneg_right hRatio hPredNonneg
    _ = LinearTrustRegion.actualReduction method.problem
          (method.stageState k) (method.direction k) := hActualEq.symm
    _ = method.problem.objective (method.iterate k) -
          method.problem.objective (method.iterate (k + 1)) := hActualReductionEq

/-- Helper for Chapter13 Theorem 13.2.2: the source Frobenius bound `(13.2.10)` controls the
quadratic trust-region model term by `hessianBound * ‖d‖²` on every stage. -/
theorem LinearTrustRegionMethod.quadraticTerm_bound_of_hessianBound
    (method : LinearTrustRegionMethod n me mi)
    {hessianBound : ℝ}
    (hessianBound_nonneg : 0 ≤ hessianBound)
    (hessianBound_spec : ∀ k : ℕ, ‖method.hessianApproximation k‖ ≤ hessianBound)
    (k : ℕ) (d : Point) :
    |dotProduct d
        (WithLp.toLp 2 ((method.hessianApproximation k).mulVec d.ofLp))|
      ≤ hessianBound * ‖d‖ ^ (2 : ℕ) := by
  have hMulVec :
      ‖WithLp.toLp 2 ((method.hessianApproximation k).mulVec d.ofLp)‖ ≤
        ‖method.hessianApproximation k‖ * ‖d‖ := by
    have hMul :=
      Matrix.frobenius_norm_mul
        (method.hessianApproximation k)
        (Matrix.replicateCol (Fin 1) d.ofLp)
    -- Convert the single-column matrix estimate back to the vector `ℓ₂` norm of `mulVec`.
    rw [← Matrix.replicateCol_mulVec] at hMul
    have hVector :
        ‖WithLp.toLp 2 ((method.hessianApproximation k).mulVec d.ofLp)‖ ≤
          ‖method.hessianApproximation k‖ * ‖WithLp.toLp 2 d.ofLp‖ := by
      have hRepMul :
          ‖Matrix.replicateCol (Fin 1) ((method.hessianApproximation k).mulVec d.ofLp)‖ =
            ‖WithLp.toLp 2 ((method.hessianApproximation k).mulVec d.ofLp)‖ := by
        exact Matrix.frobenius_norm_replicateCol ((method.hessianApproximation k).mulVec d.ofLp)
      have hRepD :
          ‖Matrix.replicateCol (Fin 1) d.ofLp‖ = ‖WithLp.toLp 2 d.ofLp‖ := by
        exact Matrix.frobenius_norm_replicateCol d.ofLp
      rw [hRepMul, hRepD] at hMul
      exact hMul
    simpa using hVector
  have hMulVecBound :
      ‖WithLp.toLp 2 ((method.hessianApproximation k).mulVec d.ofLp)‖ ≤
        hessianBound * ‖d‖ := by
    exact
      le_trans hMulVec <|
        mul_le_mul_of_nonneg_right (hessianBound_spec k) (norm_nonneg d)
  have hInner :
      dotProduct d
          (WithLp.toLp 2 ((method.hessianApproximation k).mulVec d.ofLp)) =
        inner ℝ d (WithLp.toLp 2 ((method.hessianApproximation k).mulVec d.ofLp)) := by
    simpa [dotProduct_comm] using
      (EuclideanSpace.inner_eq_star_dotProduct
        d
        (WithLp.toLp 2 ((method.hessianApproximation k).mulVec d.ofLp))).symm
  calc
    |dotProduct d
        (WithLp.toLp 2 ((method.hessianApproximation k).mulVec d.ofLp))|
        = |inner ℝ d (WithLp.toLp 2 ((method.hessianApproximation k).mulVec d.ofLp))| := by
            rw [hInner]
    _ ≤ ‖d‖ * ‖WithLp.toLp 2 ((method.hessianApproximation k).mulVec d.ofLp)‖ := by
          exact abs_real_inner_le_norm d (WithLp.toLp 2 ((method.hessianApproximation k).mulVec d.ofLp))
    _ ≤ ‖d‖ * (hessianBound * ‖d‖) := by
          gcongr
    _ = hessianBound * ‖d‖ ^ (2 : ℕ) := by
          nlinarith [hessianBound_nonneg, sq_nonneg ‖d‖]

/-- Helper for Chapter13 Theorem 13.2.2: if the Euclidean objective gradient vanishes at a
feasible point, then the zero multiplier family is already a KKT witness. -/
theorem ConstrainedOptimizationProblem.isKKTPoint_zero_of_feasible_of_gradient_eq_zero
    {n m : ℕ} {E I : Set (Fin m)}
    (problem : ConstrainedOptimizationProblem n m E I)
    (xStar : Fin n → ℝ)
    (hxStar : xStar ∈ problem)
    (hGradientZero : gradient problem.euclideanObjective (WithLp.toLp 2 xStar) = 0) :
    problem.IsKKTPoint xStar 0 := by
  refine
    { feasible := hxStar
      dualFeasible := ?_
      stationarity := ?_
      complementarySlackness := ?_ }
  · -- The zero multiplier family is automatically dual feasible.
    intro i hi
    simp
  · -- With zero multipliers, the Euclidean Lagrangian is just the Euclidean objective.
    have hLagrangianZero :
        problem.euclideanLagrangian 0 = problem.euclideanObjective := by
      funext x
      rw [problem.euclideanLagrangian_apply, problem.lagrangian_eq]
      simp [ConstrainedOptimizationProblem.euclideanObjective_eq]
    rw [hLagrangianZero]
    exact hGradientZero
  · -- Complementary slackness is immediate because every multiplier component is zero.
    intro i hi
    simp

/-- Helper for Chapter13 Theorem 13.2.2: emptiness of the strict linearized-descent set can be
rewritten into the Euclidean gradient-system emptiness expected by the imported Farkas
multiplier theorem, without importing the unavailable Chapter 8 artifact that already packages
this bridge. -/
theorem ConstrainedOptimizationProblem.euclideanLinearizedDescentSystemEmpty_ofLinearizedDescentDirectionsEmpty
    {n m : ℕ} {E I : Set (Fin m)}
    (problem : ConstrainedOptimizationProblem n m E I) (xStar : Fin n → ℝ)
    (hxStar : xStar ∈ problem)
    (hConstraints : problem.HasConstraintGradientsAt xStar)
    (hEmptyLinearized :
      problem.linearizedFeasibleDirectionSet xStar ∩
          ((WithLp.toLp 2) ⁻¹'
            descentDirections problem.euclideanObjective (WithLp.toLp 2 xStar)) =
        (∅ : Set (Fin n → ℝ))) :
    descentDirections problem.euclideanObjective (WithLp.toLp 2 xStar) ∩
        {u |
          (∀ i ∈ problem.eqIndices,
            inner ℝ u (gradient (problem.euclideanConstraint i) (WithLp.toLp 2 xStar)) = 0) ∧
          ∀ i ∈ problem.activeIneqIndexSet xStar,
            0 ≤ inner ℝ u (gradient (problem.euclideanConstraint i) (WithLp.toLp 2 xStar))} =
      (∅ : Set (EuclideanSpace ℝ (Fin n))) := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro u hu
  let d : Fin n → ℝ := u.ofLp
  have hu_toLp : WithLp.toLp 2 d = u := by
    rfl
  have hdLinearized : d ∈ problem.linearizedFeasibleDirectionSet xStar := by
    -- Rewrite the Euclidean side conditions back into the source linearized-feasibility system.
    rw [problem.mem_linearizedFeasibleDirectionSet_iff_explicit]
    refine ⟨hxStar, hConstraints.hasActiveConstraintGradientsAt, ?_, ?_⟩
    · intro i hi
      rw [problem.linearizedConstraintPairing_eq_inner_euclideanConstraintGradient xStar d i,
        hu_toLp]
      exact hu.2.1 i hi
    · intro i hi
      rw [problem.linearizedConstraintPairing_eq_inner_euclideanConstraintGradient xStar d i,
        hu_toLp]
      exact hu.2.2 i hi
  have hdPreimage :
      d ∈ ((WithLp.toLp 2) ⁻¹'
        descentDirections problem.euclideanObjective (WithLp.toLp 2 xStar)) := by
    change WithLp.toLp 2 d ∈ descentDirections problem.euclideanObjective (WithLp.toLp 2 xStar)
    simpa [d] using hu.1
  -- The transported direction would lie in the forbidden linearized-descent intersection.
  have hdEmpty : d ∈ (∅ : Set (Fin n → ℝ)) := by
    rw [← hEmptyLinearized]
    exact ⟨hdLinearized, hdPreimage⟩
  simp at hdEmpty

/-- Helper for Chapter13 Theorem 13.2.2: once the strict linearized-descent system at `xStar` is
empty, the imported Farkas multiplier theorem and the existing Chapter 8 KKT packager already
produce a KKT multiplier at `xStar`. -/
theorem ConstrainedOptimizationProblem.existsIsKKTPoint_ofEmptyLinearizedDescentSystemViaFarkas
    {n m : ℕ} {E I : Set (Fin m)}
    (problem : ConstrainedOptimizationProblem n m E I) (xStar : Fin n → ℝ)
    (hxStar : xStar ∈ problem)
    (hObjective : DifferentiableAt ℝ problem.objective xStar)
    (hConstraints : problem.HasConstraintGradientsAt xStar)
    (hEmptyLinearized :
      problem.linearizedFeasibleDirectionSet xStar ∩
          ((WithLp.toLp 2) ⁻¹'
            descentDirections problem.euclideanObjective (WithLp.toLp 2 xStar)) =
        (∅ : Set (Fin n → ℝ))) :
    ∃ lamStar : Fin m → ℝ, problem.IsKKTPoint xStar lamStar := by
  classical
  let xStarE : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 xStar
  let gradC : Fin m → EuclideanSpace ℝ (Fin n) :=
    fun i ↦ gradient (problem.euclideanConstraint i) xStarE
  have hObjectiveE : DifferentiableAt ℝ problem.euclideanObjective xStarE := by
    -- Transport objective differentiability to the Euclidean owner used by the multiplier lemma.
    exact (problem.differentiableAt_euclideanObjective_iff xStar).2 hObjective
  have hDisjEqActive :
      Disjoint problem.eqIndices (problem.activeIneqIndexSet xStar) := by
    rw [Set.disjoint_left]
    intro i hiEq hiActive
    exact
      Set.disjoint_left.mp
          (by
            simpa [ConstrainedOptimizationProblem.eqIndices,
              ConstrainedOptimizationProblem.ineqIndices]
              using problem.eqIndices_disjoint_ineqIndices)
          hiEq ((problem.mem_activeIneqIndexSet_iff xStar i).1 hiActive).1
  have hDisjEqIneq :
      Disjoint problem.eqIndices problem.ineqIndices := by
    simpa [ConstrainedOptimizationProblem.eqIndices, ConstrainedOptimizationProblem.ineqIndices]
      using problem.eqIndices_disjoint_ineqIndices
  have hEmpty :
      descentDirections problem.euclideanObjective xStarE ∩
          {u |
            (∀ i ∈ problem.eqIndices, inner ℝ u (gradC i) = 0) ∧
              ∀ i ∈ problem.activeIneqIndexSet xStar, 0 ≤ inner ℝ u (gradC i)} =
        (∅ : Set (EuclideanSpace ℝ (Fin n))) := by
    -- Rewrite the source empty linearized-descent system into the Euclidean gradient system.
    simpa [xStarE, gradC] using
      problem.euclideanLinearizedDescentSystemEmpty_ofLinearizedDescentDirectionsEmpty
        xStar hxStar hConstraints hEmptyLinearized
  obtain ⟨lam, hLamNonneg, hGradRepr⟩ :=
    (descentDirections_inter_constraintGradientSystem_eq_empty_iff_exists_multiplier
      problem.eqIndices
      (problem.activeIneqIndexSet xStar)
      hDisjEqActive
      problem.euclideanObjective
      xStarE
      (gradient problem.euclideanObjective xStarE)
      gradC
      hObjectiveE.hasGradientAt).1 hEmpty
  let lamStar : Fin m → ℝ :=
    fun i ↦ if i ∈ problem.activeConstraintIndexSet xStar then lam i else 0
  have hGradReprFull :
      gradient problem.euclideanObjective xStarE = ∑ i : Fin m, lamStar i • gradC i := by
    -- Zero-extend the active-set multipliers returned by Farkas to the full `Fin m` owner.
    let _ : Fintype ↑problem.eqIndices := Fintype.ofFinite ↑problem.eqIndices
    let _ : Fintype ↑(problem.activeIneqIndexSet xStar) :=
      Fintype.ofFinite ↑(problem.activeIneqIndexSet xStar)
    have hEqSum :
        (∑ i : problem.eqIndices, lam i • gradC i) =
          Finset.sum (Finset.univ.filter fun i : Fin m ↦ i ∈ problem.eqIndices)
            (fun i ↦ lam i • gradC i) := by
      calc
        (∑ i : problem.eqIndices, lam i • gradC i)
            = Finset.sum
                ((Finset.univ : Finset problem.eqIndices).map
                  (Function.Embedding.subtype (fun i : Fin m ↦ i ∈ problem.eqIndices)))
                (fun i ↦ lam i • gradC i) := by
                  simp [Finset.sum_map]
        _ = Finset.sum (Finset.univ.filter fun i : Fin m ↦ i ∈ problem.eqIndices)
              (fun i ↦ lam i • gradC i) := by
                rw [Finset.univ_map_subtype]
    have hActiveSum :
        (∑ i : problem.activeIneqIndexSet xStar, lam i • gradC i) =
          Finset.sum (Finset.univ.filter fun i : Fin m ↦ i ∈ problem.activeIneqIndexSet xStar)
            (fun i ↦ lam i • gradC i) := by
      calc
        (∑ i : problem.activeIneqIndexSet xStar, lam i • gradC i)
            = Finset.sum
                ((Finset.univ : Finset (problem.activeIneqIndexSet xStar)).map
                  (Function.Embedding.subtype
                    (fun i : Fin m ↦ i ∈ problem.activeIneqIndexSet xStar)))
                (fun i ↦ lam i • gradC i) := by
                  simp [Finset.sum_map]
        _ = Finset.sum (Finset.univ.filter fun i : Fin m ↦ i ∈ problem.activeIneqIndexSet xStar)
              (fun i ↦ lam i • gradC i) := by
                rw [Finset.univ_map_subtype]
    have hZeroExtend :
        ∑ i : Fin m, (if i ∈ problem.activeConstraintIndexSet xStar then lam i else 0) • gradC i =
          (∑ i : Fin m, if i ∈ problem.eqIndices then lam i • gradC i else 0) +
            ∑ i : Fin m,
              if i ∈ problem.activeIneqIndexSet xStar then lam i • gradC i else 0 :=
      ConstrainedOptimizationProblem.zero_extended_active_constraint_multiplier_sum_eq_eq_add_active
        problem xStar lam gradC
    calc
      gradient problem.euclideanObjective xStarE
          = (∑ i : problem.eqIndices, lam i • gradC i) +
              ∑ i : problem.activeIneqIndexSet xStar, lam i • gradC i := hGradRepr
      _ = Finset.sum (Finset.univ.filter fun i : Fin m ↦ i ∈ problem.eqIndices)
            (fun i ↦ lam i • gradC i) +
          Finset.sum (Finset.univ.filter fun i : Fin m ↦ i ∈ problem.activeIneqIndexSet xStar)
            (fun i ↦ lam i • gradC i) := by
            rw [hEqSum, hActiveSum]
      _ = (∑ i : Fin m, if i ∈ problem.eqIndices then lam i • gradC i else 0) +
            ∑ i : Fin m,
              if i ∈ problem.activeIneqIndexSet xStar then lam i • gradC i else 0 := by
            simp [Finset.sum_filter]
      _ = ∑ i : Fin m, lamStar i • gradC i := by
            symm
            simpa [lamStar] using hZeroExtend
  have hNotActiveConstraint_ofNotActiveIneq :
      ∀ ⦃i : Fin m⦄, i ∈ problem.ineqIndices →
        i ∉ problem.activeIneqIndexSet xStar →
          i ∉ problem.activeConstraintIndexSet xStar := by
    intro i hiIneq hiNotActive hiConstraint
    rw [problem.activeConstraintIndexSet_def] at hiConstraint
    rcases hiConstraint with hiEq | hiActive
    · exact Set.disjoint_left.mp hDisjEqIneq hiEq hiIneq
    · exact hiNotActive hiActive
  refine ⟨lamStar, ?_⟩
  refine
    { feasible := hxStar
      dualFeasible := ?_
      stationarity := ?_
      complementarySlackness := ?_ }
  · intro i hiIneq
    by_cases hiActive : i ∈ problem.activeIneqIndexSet xStar
    · have hiConstraint : i ∈ problem.activeConstraintIndexSet xStar := by
        rw [problem.activeConstraintIndexSet_def]
        exact Or.inr hiActive
      -- Active inequalities inherit the nonnegativity returned by the Farkas multiplier lemma.
      simpa [lamStar, hiConstraint] using hLamNonneg i hiActive
    · have hiNotConstraint :
          i ∉ problem.activeConstraintIndexSet xStar :=
        hNotActiveConstraint_ofNotActiveIneq hiIneq hiActive
      -- Inactive inequalities receive the zero extension.
      simp [lamStar, hiNotConstraint]
  · -- The zero-extended multiplier exactly reproduces the objective gradient.
    rw [problem.gradient_euclideanLagrangian_eq_objective_sub_sum xStar lamStar
      hObjective hConstraints]
    rw [hGradReprFull]
    simp [gradC, xStarE]
  · intro i hiIneq
    by_cases hiActive : i ∈ problem.activeIneqIndexSet xStar
    · have hiConstraint : i ∈ problem.activeConstraintIndexSet xStar := by
        rw [problem.activeConstraintIndexSet_def]
        exact Or.inr hiActive
      have hiZero : problem.constraint i xStar = 0 :=
        (problem.mem_activeIneqIndexSet_iff xStar i).1 hiActive |>.2
      -- Active inequalities vanish at the feasible point, so complementary slackness is immediate.
      simp [lamStar, hiConstraint, hiZero]
    · have hiNotConstraint :
          i ∉ problem.activeConstraintIndexSet xStar :=
        hNotActiveConstraint_ofNotActiveIneq hiIneq hiActive
      -- Inactive inequalities again carry multiplier `0`.
      simp [lamStar, hiNotConstraint]

/-- Helper for Chapter13 Theorem 13.2.2: a pointwise `C¹` witness makes the ambient gradient
field continuous at that point. -/
private theorem continuousAt_gradient_of_contDiffAt
    {f : Point → ℝ} {x : Point}
    (hC1 : ContDiffAt ℝ 1 f x) :
    ContinuousAt (gradient f) x := by
  -- Reexpress the gradient through the continuous Riesz isomorphism applied to `fderiv`.
  have hfderivContDiffAt : ContDiffAt ℝ 0 (fderiv ℝ f) x :=
    hC1.fderiv_right (by norm_num)
  have hGradContDiffAt :
      ContDiffAt ℝ 0
        (((InnerProductSpace.toDual ℝ Point).symm) ∘
          (fderiv ℝ f)) x := by
    exact
      (LinearIsometryEquiv.contDiff
        ((InnerProductSpace.toDual ℝ Point).symm)).contDiffAt.comp x
          hfderivContDiffAt
  change ContinuousAt
    (((InnerProductSpace.toDual ℝ Point).symm) ∘
      (fderiv ℝ f)) x
  exact hGradContDiffAt.continuousAt

/-- Helper for Chapter13 Theorem 13.2.2: at an ambient differentiability point, the first-order
Taylor remainder is bounded by `ε ‖y - x‖` on a small neighborhood of `x`. -/
theorem firstOrderRemainder_le_mul_norm_of_differentiableAt
    (f : Point → ℝ)
    {x : Point}
    (hDiff : DifferentiableAt ℝ f x) :
    ∀ ε > 0, ∃ η > 0, ∀ {y : Point},
      ‖y - x‖ < η →
      ‖f y - f x - inner ℝ (y - x) (gradient f x)‖ ≤ ε * ‖y - x‖ := by
  intro ε hε
  have hTendsto :
      Tendsto
        (fun y : Point ↦
          ‖y - x‖⁻¹ * ‖f y - f x - inner ℝ (gradient f x) (y - x)‖)
        (nhds x)
        (nhds 0) := by
    have hGradientTendsto :
        HasGradientAt f (gradient f x) x ↔
          Tendsto
            (fun y : Point ↦
              ‖y - x‖⁻¹ * ‖f y - f x - inner ℝ (gradient f x) (y - x)‖)
            (nhds x)
            (nhds 0) :=
      hasGradientAt_iff_tendsto
    -- The differentiability of `f` at `x` gives the source-style little-o Taylor remainder.
    simpa [real_inner_comm] using
      hGradientTendsto.1 hDiff.hasGradientAt
  rw [Metric.tendsto_nhds] at hTendsto
  have hNear := hTendsto ε hε
  rcases Metric.mem_nhds_iff.1 hNear with ⟨η, hηPos, hη⟩
  refine ⟨η, hηPos, ?_⟩
  intro y hy
  have hyBall : y ∈ Metric.ball x η := by
    simpa [Metric.mem_ball, dist_eq_norm] using hy
  have hRatioLt :
      ‖y - x‖⁻¹ * ‖f y - f x - inner ℝ (gradient f x) (y - x)‖ < ε := by
    have hBall := hη hyBall
    have hRatioNonneg :
        0 ≤ ‖y - x‖⁻¹ * ‖f y - f x - inner ℝ (gradient f x) (y - x)‖ := by
      positivity
    simpa [dist_eq_norm, Real.norm_eq_abs, abs_of_nonneg hRatioNonneg] using hBall
  by_cases hdist : ‖y - x‖ = 0
  · have hyx : y = x := by
      exact sub_eq_zero.mp (norm_eq_zero.mp hdist)
    subst hyx
    simp
  · have hdistPos : 0 < ‖y - x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hdist)
    have hDivLt :
        ‖f y - f x - inner ℝ (gradient f x) (y - x)‖ / ‖y - x‖ < ε := by
      simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hRatioLt
    have hBoundLt :
        ‖f y - f x - inner ℝ (gradient f x) (y - x)‖ <
          ε * ‖y - x‖ := by
      exact (div_lt_iff₀ hdistPos).1 hDivLt
    simpa [real_inner_comm] using
      (le_of_lt hBoundLt :
        ‖f y - f x - inner ℝ (gradient f x) (y - x)‖ ≤ ε * ‖y - x‖)

/-- Helper for Chapter13 Theorem 13.2.2: on `ℝ^n`, the Euclidean norm of a step is controlled by
the source `ℓ∞` trust-region norm up to the standard `sqrt n` factor. -/
theorem norm_le_maxOneSqrtDim_mul_linftyPointNorm
    (d : Point) :
    ‖d‖ ≤ max 1 (Real.sqrt (n : ℝ)) * linftyPointNorm d := by
  have hTwoLe :
      ‖d‖ ≤ Real.sqrt (n : ℝ) * linftyPointNorm d := by
    simpa [l2Norm, linftyNorm, lpNorm, linftyPointNorm] using
      vectorTwoNorm_le_sqrt_mul_vectorInfNorm d.ofLp
  have hSqrtLe : Real.sqrt (n : ℝ) ≤ max 1 (Real.sqrt (n : ℝ)) := by
    exact le_max_right _ _
  exact le_trans hTwoLe <|
    mul_le_mul_of_nonneg_right hSqrtLe (show 0 ≤ linftyPointNorm d from norm_nonneg d.ofLp)

/-- Helper for Chapter13 Theorem 13.2.2: freezing the source gradient at `xStar` produces a
Chapter 8 owner with the same mixed linear constraints as `method`, but with linear objective
`x ↦ ∇f(xStar)ᵀ x`. -/
def LinearTrustRegionMethod.frozenGradientProblem
    (method : LinearTrustRegionMethod n me mi) (xStar : Point) :
    ConstrainedOptimizationProblem n (me + mi)
      method.constrainedOptimizationProblem.eqIndices
      method.constrainedOptimizationProblem.ineqIndices where
  objective := fun x ↦ inner ℝ (gradient method.problem.objective xStar) (WithLp.toLp 2 x)
  constraint := method.constrainedOptimizationProblem.constraint
  eqIndices_union_ineqIndices := method.constrainedOptimizationProblem.eqIndices_union_ineqIndices
  eqIndices_disjoint_ineqIndices :=
    method.constrainedOptimizationProblem.eqIndices_disjoint_ineqIndices

/-- Helper for Chapter13 Theorem 13.2.2: the Euclidean objective of the frozen-gradient owner is
exactly the fixed linear functional `x ↦ ∇f(xStar)ᵀ x`. -/
@[simp] theorem LinearTrustRegionMethod.frozenGradientProblem_euclideanObjective_eq
    (method : LinearTrustRegionMethod n me mi) (xStar : Point) :
    (method.frozenGradientProblem xStar).euclideanObjective =
      fun x : Point ↦ inner ℝ (gradient method.problem.objective xStar) x := by
  -- Collapse the point-to-Euclidean transport once so later gradient arguments stay in one world.
  funext x
  change
    inner ℝ (gradient method.problem.objective xStar)
        (WithLp.toLp 2 ((EuclideanSpace.equiv (Fin n) ℝ) x)) =
      inner ℝ (gradient method.problem.objective xStar) x
  rw [show (EuclideanSpace.equiv (Fin n) ℝ) x = x.ofLp by rfl]

/-- Helper for Chapter13 Theorem 13.2.2: the gradient of a fixed linear functional
`x ↦ ⟪a, x⟫` is the fixed vector `a`. -/
theorem gradient_inner_right_eq
    (a x : Point) :
    gradient (fun y : Point ↦ inner ℝ a y) x = a := by
  -- Identify the linear functional with its continuous linear map and use gradient uniqueness.
  have hDiff :
      DifferentiableAt ℝ (fun y : Point ↦ inner ℝ a y) x := by
    change DifferentiableAt ℝ (⇑((InnerProductSpace.toDual ℝ Point) a)) x
    exact ((InnerProductSpace.toDual ℝ Point) a).differentiableAt
  have hGrad :
      HasGradientAt (fun y : Point ↦ inner ℝ a y) a x := by
    change HasGradientAt (⇑((InnerProductSpace.toDual ℝ Point) a)) a x
    simpa using
      ((((InnerProductSpace.toDual ℝ Point) a).hasFDerivAt).hasGradientAt)
  exact hDiff.hasGradientAt.unique hGrad

/-- Helper for Chapter13 Theorem 13.2.2: the frozen-gradient owner has an everywhere
constant Euclidean objective gradient. -/
theorem LinearTrustRegionMethod.frozenGradientProblem_gradient_eq
    (method : LinearTrustRegionMethod n me mi) (xStar x : Point) :
    gradient (method.frozenGradientProblem xStar).euclideanObjective x =
      gradient method.problem.objective xStar := by
  -- Collapse the Euclidean objective to the explicit linear functional first.
  rw [method.frozenGradientProblem_euclideanObjective_eq]
  exact gradient_inner_right_eq (gradient method.problem.objective xStar) x

/-- Helper for Chapter13 Theorem 13.2.2: the frozen-gradient owner inherits the same affine
constraint-gradient API as `method.constrainedOptimizationProblem`. -/
theorem LinearTrustRegionMethod.frozenGradientProblem_hasConstraintGradientsAt
    (method : LinearTrustRegionMethod n me mi) (xStar : Point) :
    (method.frozenGradientProblem xStar).HasConstraintGradientsAt xStar.ofLp := by
  -- The frozen-gradient owner keeps the Chapter 13 affine constraints unchanged.
  intro i
  simpa [LinearTrustRegionMethod.frozenGradientProblem,
    LinearTrustRegionMethod.constrainedOptimizationProblem] using
    (method.problem.toConstrainedOptimizationProblem_hasConstraintGradientsAt xStar i)

/-- Helper for Chapter13 Theorem 13.2.2: a zero-extended multiplier family whose weighted
constraint gradients reproduce `∇f(xStar)` already packages into a KKT point for the frozen
linearized owner at `xStar`. -/
theorem LinearTrustRegionMethod.frozenGradientKKTPoint_of_multiplierRepresentation
    (method : LinearTrustRegionMethod n me mi) (xStar : Point) (lamStar : Multiplier)
    (hxStarFeasible : xStar ∈ method.problem.feasibleSet)
    (hDualFeasible :
      ∀ i ∈ method.constrainedOptimizationProblem.ineqIndices, 0 ≤ lamStar.ofLp i)
    (hInactiveZero :
      ∀ i,
        i ∉ method.constrainedOptimizationProblem.activeIneqIndexSet xStar.ofLp →
          lamStar.ofLp i = 0)
    (hStationarity :
      gradient method.problem.objective xStar =
        ∑ i : Fin (me + mi),
          lamStar.ofLp i •
            gradient (method.constrainedOptimizationProblem.euclideanConstraint i) xStar) :
    (method.frozenGradientProblem xStar).IsKKTPoint xStar.ofLp lamStar.ofLp := by
  have hFrozenObjectiveEuclidean :
      DifferentiableAt ℝ (method.frozenGradientProblem xStar).euclideanObjective xStar := by
    -- The frozen objective is the fixed linear functional `y ↦ ⟪∇f(xStar), y⟫`.
    rw [method.frozenGradientProblem_euclideanObjective_eq]
    change
      DifferentiableAt ℝ
        (⇑((InnerProductSpace.toDual ℝ Point) (gradient method.problem.objective xStar))) xStar
    exact
      ((InnerProductSpace.toDual ℝ Point)
        (gradient method.problem.objective xStar)).differentiableAt
  have hFrozenObjective :
      DifferentiableAt ℝ (method.frozenGradientProblem xStar).objective xStar.ofLp := by
    -- Transport the Euclidean differentiability statement back to the Chapter 8 point owner.
    exact
      ((method.frozenGradientProblem xStar).differentiableAt_euclideanObjective_iff xStar.ofLp).1
        (by simpa using hFrozenObjectiveEuclidean)
  have hFrozenConstraints :
      (method.frozenGradientProblem xStar).HasConstraintGradientsAt xStar.ofLp :=
    method.frozenGradientProblem_hasConstraintGradientsAt xStar
  refine
    { feasible := ?_
      dualFeasible := ?_
      stationarity := ?_
      complementarySlackness := ?_ }
  · -- The frozen owner keeps the same feasible set as the original Chapter 13 problem.
    change xStar.ofLp ∈ method.constrainedOptimizationProblem
    exact (method.problem.mem_toConstrainedOptimizationProblem_iff xStar).2 hxStarFeasible
  · -- Dual feasibility is one of the input multiplier conditions.
    intro i hi
    exact hDualFeasible i hi
  · -- Compute the frozen Euclidean Lagrangian gradient and rewrite it with the input
    -- stationarity representation.
    have hLagGradient :
        gradient ((method.frozenGradientProblem xStar).euclideanLagrangian lamStar.ofLp) xStar =
          gradient method.problem.objective xStar -
            ∑ i : Fin (me + mi),
              lamStar.ofLp i •
                gradient (method.constrainedOptimizationProblem.euclideanConstraint i) xStar := by
      calc
        gradient ((method.frozenGradientProblem xStar).euclideanLagrangian lamStar.ofLp) xStar
            = gradient (method.frozenGradientProblem xStar).euclideanObjective xStar -
                ∑ i : Fin (me + mi),
                  lamStar.ofLp i •
                    gradient ((method.frozenGradientProblem xStar).euclideanConstraint i) xStar := by
                simpa using
                  (ConstrainedOptimizationProblem.gradient_euclideanLagrangian_eq_objective_sub_sum
                    (method.frozenGradientProblem xStar)
                    xStar.ofLp
                    lamStar.ofLp
                    hFrozenObjective
                    hFrozenConstraints)
        _ = gradient method.problem.objective xStar -
              ∑ i : Fin (me + mi),
                lamStar.ofLp i •
                  gradient ((method.frozenGradientProblem xStar).euclideanConstraint i) xStar := by
              rw [method.frozenGradientProblem_gradient_eq xStar xStar]
        _ = gradient method.problem.objective xStar -
              ∑ i : Fin (me + mi),
                lamStar.ofLp i •
                  gradient (method.constrainedOptimizationProblem.euclideanConstraint i) xStar := by
              rfl
    rw [hLagGradient, hStationarity]
    simp
  · -- Active inequalities vanish by definition; inactive inequalities have zero multiplier by
    -- the zero-extension hypothesis.
    intro i hi
    by_cases hi_active : i ∈ method.constrainedOptimizationProblem.activeIneqIndexSet xStar.ofLp
    · have hi_zero :
        method.constrainedOptimizationProblem.constraint i xStar.ofLp = 0 :=
          (method.constrainedOptimizationProblem.mem_activeIneqIndexSet_iff xStar.ofLp i).1
            hi_active |>.2
      simpa [LinearTrustRegionMethod.frozenGradientProblem,
        LinearTrustRegionMethod.constrainedOptimizationProblem, hi_zero]
    · have hi_lam_zero : lamStar.ofLp i = 0 := hInactiveZero i hi_active
      simpa [hi_lam_zero]

/-- Helper for Chapter13 Theorem 13.2.2: once a multiplier representation of
`∇ f(xStar)` is available and the original objective is differentiable at `xStar`, the canonical
Chapter 8 owner packages it into a KKT witness for the original linearly constrained problem. -/
theorem LinearTrustRegionMethod.currentKKTPoint_of_multiplierRepresentation
    (method : LinearTrustRegionMethod n me mi) (xStar : Point) (lamStar : Multiplier)
    (hObjective : DifferentiableAt ℝ method.problem.objective xStar)
    (hxStarFeasible : xStar ∈ method.problem.feasibleSet)
    (hDualFeasible :
      ∀ i ∈ method.constrainedOptimizationProblem.ineqIndices, 0 ≤ lamStar.ofLp i)
    (hInactiveZero :
      ∀ i ∈ method.constrainedOptimizationProblem.ineqIndices,
        i ∉ method.constrainedOptimizationProblem.activeIneqIndexSet xStar.ofLp →
          lamStar.ofLp i = 0)
    (hStationarity :
      gradient method.problem.objective xStar =
        ∑ i : Fin (me + mi),
          lamStar.ofLp i •
            gradient (method.constrainedOptimizationProblem.euclideanConstraint i) xStar) :
    method.constrainedOptimizationProblem.IsKKTPoint xStar.ofLp lamStar.ofLp := by
  have hObjectiveEuclidean :
      DifferentiableAt ℝ method.constrainedOptimizationProblem.euclideanObjective xStar := by
    -- Rewrite the transported objective back to `method.problem.objective`.
    simpa [LinearTrustRegionProblem.toConstrainedOptimizationProblem_euclideanObjective_eq]
      using hObjective
  have hObjectivePoint :
      DifferentiableAt ℝ method.constrainedOptimizationProblem.objective xStar.ofLp := by
    -- Convert the Euclidean-space differentiability statement back to the Chapter 8 point owner.
    exact
      ((method.constrainedOptimizationProblem.differentiableAt_euclideanObjective_iff xStar.ofLp).1
        (by simpa using hObjectiveEuclidean))
  have hConstraints :
      method.constrainedOptimizationProblem.HasConstraintGradientsAt xStar.ofLp :=
    method.problem.toConstrainedOptimizationProblem_hasConstraintGradientsAt xStar
  refine
    { feasible := ?_
      dualFeasible := ?_
      stationarity := ?_
      complementarySlackness := ?_ }
  · -- The original and Chapter 8 feasible sets agree on Euclidean-space points.
    exact (method.problem.mem_toConstrainedOptimizationProblem_iff xStar).2 hxStarFeasible
  · -- Dual feasibility is part of the multiplier representation data.
    intro i hi
    exact hDualFeasible i hi
  · -- Rewrite the Chapter 8 Euclidean Lagrangian gradient through the source gradient
    -- representation `∇ f(xStar) = Σ λᵢ ∇ cᵢ(xStar)`.
    have hLagGradient :
        gradient (method.constrainedOptimizationProblem.euclideanLagrangian lamStar.ofLp) xStar =
          gradient method.problem.objective xStar -
            ∑ i : Fin (me + mi),
              lamStar.ofLp i •
                gradient (method.constrainedOptimizationProblem.euclideanConstraint i) xStar := by
      calc
        gradient (method.constrainedOptimizationProblem.euclideanLagrangian lamStar.ofLp) xStar
            = gradient method.constrainedOptimizationProblem.euclideanObjective xStar -
                ∑ i : Fin (me + mi),
                  lamStar.ofLp i •
                    gradient (method.constrainedOptimizationProblem.euclideanConstraint i) xStar := by
                simpa using
                  (ConstrainedOptimizationProblem.gradient_euclideanLagrangian_eq_objective_sub_sum
                    method.constrainedOptimizationProblem
                    xStar.ofLp
                    lamStar.ofLp
                    hObjectivePoint
                    hConstraints)
        _ = gradient method.problem.objective xStar -
              ∑ i : Fin (me + mi),
                lamStar.ofLp i •
                  gradient (method.constrainedOptimizationProblem.euclideanConstraint i) xStar := by
              simp [LinearTrustRegionProblem.toConstrainedOptimizationProblem_euclideanObjective_eq]
    rw [hLagGradient, hStationarity]
    simp
  · -- Active inequalities vanish by definition; inactive inequality multipliers were zeroed.
    intro i hi
    by_cases hi_active : i ∈ method.constrainedOptimizationProblem.activeIneqIndexSet xStar.ofLp
    · have hi_zero :
        method.constrainedOptimizationProblem.constraint i xStar.ofLp = 0 :=
          (method.constrainedOptimizationProblem.mem_activeIneqIndexSet_iff xStar.ofLp i).1
            hi_active |>.2
      simpa [hi_zero]
    · have hi_lam_zero : lamStar.ofLp i = 0 := hInactiveZero i hi hi_active
      simpa [hi_lam_zero]

/-- Helper for Chapter13 Theorem 13.2.2: under ambient differentiability at `xStar`, a
frozen-gradient KKT witness already determines a KKT multiplier for the original Chapter 13 owner
at the same feasible accumulation point. -/
theorem LinearTrustRegionMethod.frozenKktWitness_contradicts_noKkt
    (method : LinearTrustRegionMethod n me mi)
    (xStar : Point) (lamStar : Multiplier)
    (hObjective : DifferentiableAt ℝ method.problem.objective xStar)
    (hxStarFeasible : xStar ∈ method.problem.feasibleSet)
    (hNoKKT :
      ¬ ∃ lamStar : Multiplier,
        method.constrainedOptimizationProblem.IsKKTPoint xStar.ofLp lamStar.ofLp)
    (hFrozen :
      (method.frozenGradientProblem xStar).IsKKTPoint xStar.ofLp lamStar.ofLp) :
    False := by
  have hFrozenObjectiveEuclidean :
      DifferentiableAt ℝ (method.frozenGradientProblem xStar).euclideanObjective xStar := by
    -- The frozen objective is the fixed linear functional `y ↦ ⟪∇f(xStar), y⟫`.
    rw [method.frozenGradientProblem_euclideanObjective_eq]
    change
      DifferentiableAt ℝ
        (⇑((InnerProductSpace.toDual ℝ Point) (gradient method.problem.objective xStar))) xStar
    exact
      ((InnerProductSpace.toDual ℝ Point)
        (gradient method.problem.objective xStar)).differentiableAt
  have hFrozenObjective :
      DifferentiableAt ℝ (method.frozenGradientProblem xStar).objective xStar.ofLp := by
    -- Convert the Euclidean differentiability statement to the frozen Chapter 8 point owner.
    exact
      ((method.frozenGradientProblem xStar).differentiableAt_euclideanObjective_iff xStar.ofLp).1
        (by simpa using hFrozenObjectiveEuclidean)
  have hFrozenConstraints :
      (method.frozenGradientProblem xStar).HasConstraintGradientsAt xStar.ofLp :=
    method.frozenGradientProblem_hasConstraintGradientsAt xStar
  have hInactiveZero :
      ∀ i ∈ method.constrainedOptimizationProblem.ineqIndices,
        i ∉ method.constrainedOptimizationProblem.activeIneqIndexSet xStar.ofLp →
          lamStar.ofLp i = 0 := by
    intro i hi_ineq hi_not_active
    have hconstraint_nonneg :
        0 ≤ method.constrainedOptimizationProblem.constraint i xStar.ofLp :=
      hFrozen.ineq_constraints i hi_ineq
    have hconstraint_ne :
        method.constrainedOptimizationProblem.constraint i xStar.ofLp ≠ 0 := by
      intro hzero
      exact hi_not_active
        ((method.constrainedOptimizationProblem.mem_activeIneqIndexSet_iff xStar.ofLp i).2
          ⟨hi_ineq, hzero⟩)
    have hconstraint_pos :
        0 < method.constrainedOptimizationProblem.constraint i xStar.ofLp :=
      lt_of_le_of_ne hconstraint_nonneg (by simpa using hconstraint_ne.symm)
    exact
      (mul_eq_zero.mp (hFrozen.complementarySlackness i hi_ineq)).resolve_right
        hconstraint_pos.ne'
  have hStationarity :
      gradient method.problem.objective xStar =
        ∑ i : Fin (me + mi),
          lamStar.ofLp i •
            gradient (method.constrainedOptimizationProblem.euclideanConstraint i) xStar := by
    have hFrozenZero :
        gradient ((method.frozenGradientProblem xStar).euclideanLagrangian lamStar.ofLp) xStar = 0 :=
      by simpa using hFrozen.stationarity
    have hLagGradient :
        gradient ((method.frozenGradientProblem xStar).euclideanLagrangian lamStar.ofLp) xStar =
          gradient method.problem.objective xStar -
            ∑ i : Fin (me + mi),
              lamStar.ofLp i •
                gradient (method.constrainedOptimizationProblem.euclideanConstraint i) xStar := by
      calc
        gradient ((method.frozenGradientProblem xStar).euclideanLagrangian lamStar.ofLp) xStar
            = gradient (method.frozenGradientProblem xStar).euclideanObjective xStar -
                ∑ i : Fin (me + mi),
                  lamStar.ofLp i •
                    gradient ((method.frozenGradientProblem xStar).euclideanConstraint i) xStar := by
                simpa using
                  (ConstrainedOptimizationProblem.gradient_euclideanLagrangian_eq_objective_sub_sum
                    (method.frozenGradientProblem xStar)
                    xStar.ofLp
                    lamStar.ofLp
                    hFrozenObjective
                    hFrozenConstraints)
        _ = gradient method.problem.objective xStar -
              ∑ i : Fin (me + mi),
                lamStar.ofLp i •
                  gradient ((method.frozenGradientProblem xStar).euclideanConstraint i) xStar := by
              rw [method.frozenGradientProblem_gradient_eq xStar xStar]
        _ = gradient method.problem.objective xStar -
              ∑ i : Fin (me + mi),
                lamStar.ofLp i •
                  gradient (method.constrainedOptimizationProblem.euclideanConstraint i) xStar := by
              rfl
    have hsub_zero :
        gradient method.problem.objective xStar -
          ∑ i : Fin (me + mi),
            lamStar.ofLp i •
              gradient (method.constrainedOptimizationProblem.euclideanConstraint i) xStar = 0 := by
      rw [← hLagGradient]
      exact hFrozenZero
    exact sub_eq_zero.mp hsub_zero
  have hCurrent :
      method.constrainedOptimizationProblem.IsKKTPoint xStar.ofLp lamStar.ofLp :=
    method.currentKKTPoint_of_multiplierRepresentation
      xStar lamStar hObjective hxStarFeasible hFrozen.dualFeasible hInactiveZero hStationarity
  exact hNoKKT ⟨lamStar, hCurrent⟩

/-- Helper for Chapter13 Theorem 13.2.2: if `xStar` is feasible and has no KKT multiplier,
then the frozen linearized system at `xStar` contains a strict descent direction. Rescaling by
`max 1 ‖d‖∞` produces the normalized witness needed later for stage transport. -/
theorem LinearTrustRegionMethod.existsNormalizedStrictDescentDirection_of_noKkt
    (method : LinearTrustRegionMethod n me mi)
    (xStar : Point)
    (hObjective : DifferentiableAt ℝ method.problem.objective xStar)
    (hxStarFeasible : xStar ∈ method.problem.feasibleSet)
    (hNoKKT :
      ¬ ∃ lamStar : Multiplier,
        method.constrainedOptimizationProblem.IsKKTPoint xStar.ofLp lamStar.ofLp) :
    ∃ dHat : Point,
      linftyPointNorm dHat ≤ 1 ∧
        dHat.ofLp ∈ method.constrainedOptimizationProblem.linearizedFeasibleDirectionSet xStar.ofLp ∧
          inner ℝ dHat (gradient method.problem.objective xStar) < 0 := by
  have hxStarBridge : xStar.ofLp ∈ method.constrainedOptimizationProblem := by
    exact (method.problem.mem_toConstrainedOptimizationProblem_iff xStar).2 hxStarFeasible
  have hObjectivePoint :
      DifferentiableAt ℝ method.constrainedOptimizationProblem.objective xStar.ofLp := by
    have hObjectiveEuclidean :
        DifferentiableAt ℝ method.constrainedOptimizationProblem.euclideanObjective xStar := by
      -- Rewrite the transported objective back to the original Chapter 13 objective.
      simpa [LinearTrustRegionProblem.toConstrainedOptimizationProblem_euclideanObjective_eq] using
        hObjective
    exact
      ((method.constrainedOptimizationProblem.differentiableAt_euclideanObjective_iff xStar.ofLp).1
        (by simpa using hObjectiveEuclidean))
  have hConstraints :
      method.constrainedOptimizationProblem.HasConstraintGradientsAt xStar.ofLp :=
    method.problem.toConstrainedOptimizationProblem_hasConstraintGradientsAt xStar
  have hNonempty :
      Set.Nonempty
        (method.constrainedOptimizationProblem.linearizedFeasibleDirectionSet xStar.ofLp ∩
          ((WithLp.toLp 2) ⁻¹'
            descentDirections method.constrainedOptimizationProblem.euclideanObjective xStar)) := by
    by_contra hEmptyNonempty
    have hEmpty :
        method.constrainedOptimizationProblem.linearizedFeasibleDirectionSet xStar.ofLp ∩
            ((WithLp.toLp 2) ⁻¹'
              descentDirections method.constrainedOptimizationProblem.euclideanObjective xStar) =
          (∅ : Set (Fin n → ℝ)) :=
      Set.not_nonempty_iff_eq_empty.mp hEmptyNonempty
    rcases
        method.constrainedOptimizationProblem.existsIsKKTPoint_ofEmptyLinearizedDescentSystemViaFarkas
          xStar.ofLp hxStarBridge hObjectivePoint hConstraints hEmpty with
      ⟨lamStar, hKKT⟩
    exact hNoKKT ⟨WithLp.toLp 2 lamStar, by simpa using hKKT⟩
  rcases hNonempty with ⟨d, hdLinearized, hdDescent⟩
  let dE : Point := WithLp.toLp 2 d
  have hdInner :
      inner ℝ dE (gradient method.problem.objective xStar) < 0 := by
    have hdDescE :
        dE ∈ descentDirections method.constrainedOptimizationProblem.euclideanObjective xStar := by
      simpa [dE] using hdDescent
    have hdInnerEuclidean :
        inner ℝ dE (gradient method.constrainedOptimizationProblem.euclideanObjective xStar) < 0 :=
      (mem_descentDirections_iff method.constrainedOptimizationProblem.euclideanObjective xStar dE).1
        hdDescE
    simpa [LinearTrustRegionProblem.toConstrainedOptimizationProblem_euclideanObjective_eq] using
      hdInnerEuclidean
  let scale : ℝ := max 1 (linftyPointNorm dE)
  let dHat : Point := (1 / scale) • dE
  have hScalePos : 0 < scale := by
    -- The normalizing scale is at least `1`, so the rescaling factor is positive.
    dsimp [scale]
    have hOneLe : (1 : ℝ) ≤ max 1 (linftyPointNorm dE) := le_max_left _ _
    exact lt_of_lt_of_le zero_lt_one hOneLe
  have hDhatNorm : linftyPointNorm dHat ≤ 1 := by
    -- The `max 1 ‖d‖∞` normalization keeps the witness inside the unit `ℓ∞` ball.
    calc
      linftyPointNorm dHat
          = |1 / scale| * linftyPointNorm dE := by
              simp [dHat, scale, linftyPointNorm, norm_smul]
      _ = (1 / scale) * linftyPointNorm dE := by
            rw [abs_of_nonneg (by positivity)]
      _ ≤ (1 / scale) * scale := by
            have hNormLe : linftyPointNorm dE ≤ scale := by
              dsimp [scale]
              exact le_max_right _ _
            exact mul_le_mul_of_nonneg_left hNormLe (by positivity)
      _ = 1 := by
            field_simp [hScalePos.ne']
  have hScalePairing (i : Fin (me + mi)) :
      method.constrainedOptimizationProblem.linearizedConstraintPairing xStar.ofLp dHat.ofLp i =
        (1 / scale) *
          method.constrainedOptimizationProblem.linearizedConstraintPairing xStar.ofLp d i := by
    -- Move the rescaling to the derivative evaluation, where it is just `map_smul`.
    rw [method.constrainedOptimizationProblem.linearizedConstraintPairing_eq_euclideanConstraint
        xStar.ofLp dHat.ofLp i]
    rw [method.constrainedOptimizationProblem.linearizedConstraintPairing_eq_euclideanConstraint
        xStar.ofLp d i]
    simpa [dHat, dE, scale, smul_eq_mul] using
      (ContinuousLinearMap.map_smul
        (fderiv ℝ (method.constrainedOptimizationProblem.euclideanConstraint i) xStar)
        (1 / scale) (WithLp.toLp 2 d))
  have hDhatLinearized :
      dHat.ofLp ∈ method.constrainedOptimizationProblem.linearizedFeasibleDirectionSet xStar.ofLp := by
    rcases
        (method.constrainedOptimizationProblem.mem_linearizedFeasibleDirectionSet_iff_explicit
          xStar.ofLp d).1 hdLinearized with
      ⟨hx, hActiveGradients, hEq, hIneq⟩
    -- Rescale the strict descent direction by a positive factor so the linearized feasibility
    -- equalities and inequalities remain valid.
    rw [method.constrainedOptimizationProblem.mem_linearizedFeasibleDirectionSet_iff_explicit]
    refine ⟨hx, hActiveGradients, ?_, ?_⟩
    · intro i hi
      rw [hScalePairing i, hEq i hi]
      ring
    · intro i hi
      rw [hScalePairing i]
      exact mul_nonneg (by positivity) (hIneq i hi)
  have hDhatInner :
      inner ℝ dHat (gradient method.problem.objective xStar) < 0 := by
    -- Positive rescaling preserves the strict negativity of the directional derivative.
    rw [show inner ℝ dHat (gradient method.problem.objective xStar) =
          (1 / scale) * inner ℝ dE (gradient method.problem.objective xStar) by
          simp [dHat, real_inner_smul_left]]
    have hInvPos : 0 < 1 / scale := by positivity
    nlinarith
  exact ⟨dHat, hDhatNorm, hDhatLinearized, hDhatInner⟩

/-- Helper for Chapter13 Theorem 13.2.2: if the objective is not ambiently differentiable at the
feasible accumulation point `xStar`, then mathlib's total gradient is zero there, so the zero
multiplier already makes `xStar` a Chapter 8 KKT point. -/
theorem LinearTrustRegionMethod.kktPoint_of_not_differentiableAt
    (method : LinearTrustRegionMethod n me mi)
    (xStar : Point)
    (hxStarFeasible : xStar ∈ method.problem.feasibleSet)
    (hNotDiff : ¬ DifferentiableAt ℝ method.problem.objective xStar) :
    method.constrainedOptimizationProblem.IsKKTPoint xStar.ofLp 0 := by
  have hGradientZero :
      gradient method.constrainedOptimizationProblem.euclideanObjective xStar = 0 := by
    -- Rewrite the transported objective back to the source objective before using the total
    -- gradient convention at nondifferentiable points.
    simpa [LinearTrustRegionProblem.toConstrainedOptimizationProblem_euclideanObjective_eq] using
      (gradient_eq_zero_of_not_differentiableAt hNotDiff)
  have hxStarBridge : xStar.ofLp ∈ method.constrainedOptimizationProblem := by
    exact (method.problem.mem_toConstrainedOptimizationProblem_iff xStar).2 hxStarFeasible
  -- Package the zero-gradient case with the generic zero-multiplier KKT helper.
  simpa using
    ConstrainedOptimizationProblem.isKKTPoint_zero_of_feasible_of_gradient_eq_zero
      method.constrainedOptimizationProblem xStar.ofLp hxStarBridge hGradientZero

/-- Helper for Chapter13 Theorem 13.2.2: once an accumulation subsequence exists, every positive
stage remains active, so each recorded update can only decrease the objective or leave it fixed.
Hence the objective values along the active tail form an antitone sequence. -/
theorem LinearTrustRegionMethod.objectiveValues_antitone_of_hasAccumulationPointAt
    (method : LinearTrustRegionMethod n me mi) {xStar : Point}
    (hacc : method.HasAccumulationPointAt xStar) :
    Antitone (fun k : ℕ ↦ method.problem.objective (method.iterate (k + 1))) := by
  refine antitone_nat_of_succ_le fun k ↦ ?_
  have hkActive : method.active (k + 1) :=
    method.active_of_hasAccumulationPointAt hacc
      (k + 1) (Nat.succ_le_succ (Nat.zero_le k))
  have hkContinue : ¬ method.stageStops (k + 1) :=
    method.not_stageStops_of_hasAccumulationPointAt hacc (k + 1) hkActive
  have hZeroFeasible :
      (0 : Point) ∈ LinearTrustRegion.feasibleSteps method.problem (method.stageState (k + 1)) := by
    refine ⟨?_, ?_⟩
    · -- The zero step keeps the current active iterate feasible.
      simpa [LinearTrustRegionMethod.iterate, add_comm, add_left_comm, add_assoc] using
        method.iterate_mem_feasibleSet (k + 1) hkActive
    · -- The current trust-region radius is positive, so it certainly contains the zero step.
      simp [linftyPointNorm, (method.stageState (k + 1)).radius_pos.le]
  have hPredNonneg :
      0 ≤ LinearTrustRegion.predictedReduction method.problem
        (method.stageState (k + 1)) (method.stageSubproblem (k + 1)) := by
    have hCompare :=
      method.predictedReduction_ge_modelDecrease_of_mem_stageFeasible (k + 1) 0 hZeroFeasible
    -- Comparing the chosen direction against the zero competitor shows the predicted reduction is
    -- nonnegative.
    simpa [LinearTrustRegion.model] using hCompare
  have hIterateSucc := method.iterate_succ_eq (k + 1) hkActive hkContinue
  by_cases hRatioPos : 0 < method.acceptanceRatio (k + 1)
  · have hPredPos :
        0 < LinearTrustRegion.predictedReduction method.problem
          (method.stageState (k + 1)) (method.stageSubproblem (k + 1)) := by
      by_contra hPredNotPos
      have hPredZero :
          LinearTrustRegion.predictedReduction method.problem
            (method.stageState (k + 1)) (method.stageSubproblem (k + 1)) = 0 :=
        le_antisymm (le_of_not_gt hPredNotPos) hPredNonneg
      have hRatioZero : method.acceptanceRatio (k + 1) = 0 := by
        simp [LinearTrustRegionMethod.acceptanceRatio, LinearTrustRegion.acceptanceRatio, hPredZero]
      exact hRatioPos.ne' hRatioZero
    have hActualNonneg :
        0 ≤ LinearTrustRegion.actualReduction method.problem
          (method.stageState (k + 1)) ((method.stageSubproblem (k + 1)).direction) := by
      have hActualEq :
          LinearTrustRegion.actualReduction method.problem
              (method.stageState (k + 1)) ((method.stageSubproblem (k + 1)).direction) =
            method.acceptanceRatio (k + 1) *
              LinearTrustRegion.predictedReduction method.problem
                (method.stageState (k + 1)) (method.stageSubproblem (k + 1)) := by
        -- On the positive-ratio branch the denominator is positive, so the ratio identity can be
        -- cleared back to actual reduction.
        unfold LinearTrustRegionMethod.acceptanceRatio LinearTrustRegion.acceptanceRatio
        field_simp [hPredPos.ne']
      rw [hActualEq]
      positivity
    have hNextEq :
        method.iterate (k + 2) =
          (method.stageState (k + 1)).iterate + (method.stageSubproblem (k + 1)).direction := by
      -- A positive ratio triggers the accepted trust-region step.
      simpa [LinearTrustRegionMethod.iterate, LinearTrustRegionMethod.direction,
        LinearTrustRegion.nextIterate, hRatioPos] using hIterateSucc
    rw [hNextEq]
    simpa [LinearTrustRegionMethod.iterate, LinearTrustRegion.actualReduction, sub_nonneg] using
      hActualNonneg
  · have hNextEq : method.iterate (k + 2) = method.iterate (k + 1) := by
      -- A nonpositive ratio rejects the trial point, so the iterate stays fixed.
      simpa [LinearTrustRegionMethod.iterate, LinearTrustRegion.nextIterate, hRatioPos] using
        hIterateSucc
    rw [hNextEq]

/-- Helper for Chapter13 Theorem 13.2.2: continuity of the objective on the feasible set and
antitonicity of the accepted objective values force the objective drops along any active
accumulation subsequence to converge to `0`. -/
theorem LinearTrustRegionMethod.objectiveDrop_tendsto_zero_of_accumulationSubsequence
    (method : LinearTrustRegionMethod n me mi)
    (hObjectiveC1 : ContDiffOn ℝ 1 method.problem.objective method.problem.feasibleSet)
    {xStar : Point} {φ : ℕ → ℕ}
    (hφ : StrictMono φ)
    (hactive : ∀ k : ℕ, method.active (φ k))
    (hxφ : Tendsto (fun k : ℕ ↦ method.iterate (φ k)) atTop (nhds xStar)) :
    Tendsto
      (fun k : ℕ ↦
        method.problem.objective (method.iterate (φ k)) -
          method.problem.objective (method.iterate (φ k + 1)))
      atTop
      (nhds 0) := by
  let hacc : method.HasAccumulationPointAt xStar := ⟨φ, hφ, hactive, hxφ⟩
  have hxStarFeasible : xStar ∈ method.problem.feasibleSet :=
    method.hasAccumulationPointAt_mem_feasibleSet hacc
  have hObjectiveWithin :
      ContinuousWithinAt method.problem.objective method.problem.feasibleSet xStar := by
    exact (hObjectiveC1.continuousOn xStar hxStarFeasible)
  have hObjectiveAlongSubseq :
      Tendsto
        (fun k : ℕ ↦ method.problem.objective (method.iterate (φ k)))
        atTop
        (nhds (method.problem.objective xStar)) := by
    -- Restrict the accumulation subsequence to the feasible set before applying continuity.
    exact hObjectiveWithin.tendsto.comp <|
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
        (fun k : ℕ ↦ method.iterate (φ k))
        hxφ
        (Eventually.of_forall fun k ↦ method.iterate_mem_feasibleSet (φ k) (hactive k))
  have hObjectiveAlongShiftedSubseq :
      Tendsto
        (fun k : ℕ ↦ method.problem.objective (method.iterate (φ (k + 1))))
        atTop
        (nhds (method.problem.objective xStar)) := by
    -- Shifting the convergent subsequence preserves its objective limit.
    simpa using (Filter.tendsto_add_atTop_iff_nat 1).2 hObjectiveAlongSubseq
  have hObjectiveAntitone :
      Antitone (fun k : ℕ ↦ method.problem.objective (method.iterate (k + 1))) :=
    method.objectiveValues_antitone_of_hasAccumulationPointAt hacc
  have hLower :
      ∀ k : ℕ,
        method.problem.objective (method.iterate (φ (k + 1))) ≤
          method.problem.objective (method.iterate (φ k + 1)) := by
    intro k
    have hIndex :
        φ k ≤ φ (k + 1) - 1 := Nat.le_pred_of_lt (hφ (Nat.lt_succ_self k))
    -- The objective sequence is antitone on the active tail, so later sampled iterates cannot
    -- have larger objective value than the earlier step `φ k + 1`.
    have hLower' := hObjectiveAntitone hIndex
    simpa [Nat.sub_add_cancel (method.active_pos _ (hactive (k + 1)))] using hLower'
  have hUpper :
      ∀ k : ℕ,
        method.problem.objective (method.iterate (φ k + 1)) ≤
          method.problem.objective (method.iterate (φ k)) := by
    intro k
    have hφPos : 1 ≤ φ k := method.active_pos _ (hactive k)
    -- One more active-stage update can only decrease the objective or keep it fixed.
    have hUpper' := hObjectiveAntitone (Nat.pred_le (φ k))
    simpa [Nat.sub_add_cancel hφPos] using hUpper'
  have hObjectiveAlongSuccessor :
      Tendsto
        (fun k : ℕ ↦ method.problem.objective (method.iterate (φ k + 1)))
        atTop
        (nhds (method.problem.objective xStar)) := by
    -- Squeeze the sampled successor values between two subsequences already converging to the
    -- same objective limit.
    exact
      tendsto_of_tendsto_of_tendsto_of_le_of_le
        hObjectiveAlongShiftedSubseq
        hObjectiveAlongSubseq
        hLower
        hUpper
  -- Subtract the convergent successor-value sequence from the base sampled objective sequence.
  simpa [sub_eq_add_neg] using hObjectiveAlongSubseq.sub hObjectiveAlongSuccessor

/-- Helper for Chapter13 Theorem 13.2.2: the positive-stage objective values converge to the
objective value at any accumulation point witness, because the full positive-stage objective tail
is antitone and one sampled successor subsequence already converges to that same limit. -/
theorem LinearTrustRegionMethod.objectiveValues_tendsto_of_hasAccumulationPointAt
    (method : LinearTrustRegionMethod n me mi)
    (hObjectiveC1 : ContDiffOn ℝ 1 method.problem.objective method.problem.feasibleSet)
    {xStar : Point}
    (hacc : method.HasAccumulationPointAt xStar) :
    Tendsto
      (fun k : ℕ ↦ method.problem.objective (method.iterate (k + 1)))
      atTop
      (nhds (method.problem.objective xStar)) := by
  rcases hacc with ⟨φ, hφ, hactive, hxφ⟩
  have hxStarFeasible : xStar ∈ method.problem.feasibleSet :=
    method.hasAccumulationPointAt_mem_feasibleSet ⟨φ, hφ, hactive, hxφ⟩
  have hObjectiveWithin :
      ContinuousWithinAt method.problem.objective method.problem.feasibleSet xStar := by
    exact (hObjectiveC1.continuousOn xStar hxStarFeasible)
  have hObjectiveAlongSubseq :
      Tendsto
        (fun k : ℕ ↦ method.problem.objective (method.iterate (φ k)))
        atTop
        (nhds (method.problem.objective xStar)) := by
    -- Restrict the sampled accumulation subsequence to the feasible set before applying
    -- continuity of the source objective.
    exact hObjectiveWithin.tendsto.comp <|
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
        (fun k : ℕ ↦ method.iterate (φ k))
        hxφ
        (Eventually.of_forall fun k ↦ method.iterate_mem_feasibleSet (φ k) (hactive k))
  have hObjectiveAlongShiftedSubseq :
      Tendsto
        (fun k : ℕ ↦ method.problem.objective (method.iterate (φ (k + 1))))
        atTop
        (nhds (method.problem.objective xStar)) := by
    -- Shifting the sampled subsequence preserves its objective limit.
    simpa using (Filter.tendsto_add_atTop_iff_nat 1).2 hObjectiveAlongSubseq
  have hObjectiveAntitone :
      Antitone (fun k : ℕ ↦ method.problem.objective (method.iterate (k + 1))) :=
    method.objectiveValues_antitone_of_hasAccumulationPointAt ⟨φ, hφ, hactive, hxφ⟩
  have hLower :
      ∀ k : ℕ,
        method.problem.objective (method.iterate (φ (k + 1))) ≤
          method.problem.objective (method.iterate (φ k + 1)) := by
    intro k
    have hIndex :
        φ k ≤ φ (k + 1) - 1 := Nat.le_pred_of_lt (hφ (Nat.lt_succ_self k))
    -- The antitone full tail keeps later sampled values below the earlier successor value.
    have hLower' := hObjectiveAntitone hIndex
    simpa [Nat.sub_add_cancel (method.active_pos _ (hactive (k + 1)))] using hLower'
  have hUpper :
      ∀ k : ℕ,
        method.problem.objective (method.iterate (φ k + 1)) ≤
          method.problem.objective (method.iterate (φ k)) := by
    intro k
    have hφPos : 1 ≤ φ k := method.active_pos _ (hactive k)
    -- One additional positive-stage update cannot increase the objective.
    have hUpper' := hObjectiveAntitone (Nat.pred_le (φ k))
    simpa [Nat.sub_add_cancel hφPos] using hUpper'
  have hObjectiveAlongSuccessor :
      Tendsto
        (fun k : ℕ ↦ method.problem.objective (method.iterate (φ k + 1)))
        atTop
        (nhds (method.problem.objective xStar)) := by
    -- Squeeze the successor-sampled objective values between two subsequences with the same limit.
    exact
      tendsto_of_tendsto_of_tendsto_of_le_of_le
        hObjectiveAlongShiftedSubseq
        hObjectiveAlongSubseq
        hLower
        hUpper
  -- Antitone real tails are determined by any cofinal convergent subsequence.
  exact
    (tendsto_iff_tendsto_subseq_of_antitone hObjectiveAntitone hφ.tendsto_atTop).2
      hObjectiveAlongSuccessor

/-- Helper for Chapter13 Theorem 13.2.2: once the full positive-stage objective tail converges,
the consecutive objective drops on that tail must converge to `0`. This gives a full-tail version
of the sampled drop limit needed later in the contradiction argument. -/
theorem LinearTrustRegionMethod.objectiveDrop_tendsto_zero_of_hasAccumulationPointAt
    (method : LinearTrustRegionMethod n me mi)
    (hObjectiveC1 : ContDiffOn ℝ 1 method.problem.objective method.problem.feasibleSet)
    {xStar : Point}
    (hacc : method.HasAccumulationPointAt xStar) :
    Tendsto
      (fun k : ℕ ↦
        method.problem.objective (method.iterate (k + 1)) -
          method.problem.objective (method.iterate (k + 2)))
      atTop
      (nhds 0) := by
  have hObjectiveTail :
      Tendsto
        (fun k : ℕ ↦ method.problem.objective (method.iterate (k + 1)))
        atTop
        (nhds (method.problem.objective xStar)) :=
    method.objectiveValues_tendsto_of_hasAccumulationPointAt hObjectiveC1 hacc
  have hObjectiveTailShift :
      Tendsto
        (fun k : ℕ ↦ method.problem.objective (method.iterate (k + 2)))
        atTop
        (nhds (method.problem.objective xStar)) := by
    -- Shift the convergent positive-stage tail once more.
    simpa [Nat.add_assoc] using (Filter.tendsto_add_atTop_iff_nat 1).2 hObjectiveTail
  -- Subtract the shifted tail from the original convergent tail.
  simpa [sub_eq_add_neg, Nat.add_assoc] using hObjectiveTail.sub hObjectiveTailShift

/-- Helper for Chapter13 Theorem 13.2.2: if a shifted iterate tail already lies in a compact set,
then compactness extracts a convergent subsubsequence on that same shifted surface. -/
theorem LinearTrustRegionMethod.existsConvergentShiftedIterateSubsequence_inCompact
    (method : LinearTrustRegionMethod n me mi)
    {ψ : ℕ → ℕ} {S : Set Point}
    (hCompact : IsCompact S)
    (hMem : ∀ k : ℕ, method.iterate (ψ k + 1) ∈ S) :
    ∃ xStar : Point,
      xStar ∈ S ∧
        ∃ χ : ℕ → ℕ,
          StrictMono χ ∧
            Tendsto (fun k : ℕ ↦ method.iterate (ψ (χ k) + 1)) atTop (nhds xStar) := by
  rcases hCompact.tendsto_subseq hMem with ⟨xStar, hxStar, χ, hχ, hTendsto⟩
  refine ⟨xStar, hxStar, χ, hχ, ?_⟩
  -- Keep the shifted iterate spelling `ψ (χ k) + 1` that the branch arguments use later.
  convert hTendsto using 1
  funext k
  rfl

/-- Helper for Chapter13 Theorem 13.2.2: at one active stage, the predicted reduction dominates
the model decrease of the scaled competitor `t • dHat`, and that decrease rewrites to the exact
linear-minus-quadratic expression used in the source contradiction argument. -/
theorem LinearTrustRegionMethod.predictedReduction_ge_scaledWitnessModelDrop
    (method : LinearTrustRegionMethod n me mi)
    (k : ℕ) (t : ℝ) (dHat : Point)
    (htfeas : t • dHat ∈ LinearTrustRegion.feasibleSteps method.problem (method.stageState k)) :
    -t * inner ℝ dHat ((method.stageSubproblem k).modelGradient) -
        (1 / 2 : ℝ) * t ^ (2 : ℕ) *
          dotProduct dHat
            (WithLp.toLp 2 ((method.hessianApproximation k).mulVec dHat.ofLp)) ≤
      LinearTrustRegion.predictedReduction method.problem
        (method.stageState k) (method.stageSubproblem k) := by
  have hModel :=
    method.predictedReduction_ge_modelDecrease_of_mem_stageFeasible k (t • dHat) htfeas
  have hInner :
      dotProduct ((method.stageSubproblem k).modelGradient) dHat =
        inner ℝ dHat ((method.stageSubproblem k).modelGradient) := by
    calc
      dotProduct ((method.stageSubproblem k).modelGradient) dHat
          = dotProduct dHat ((method.stageSubproblem k).modelGradient) := by
              rw [dotProduct_comm]
      _ = inner ℝ dHat ((method.stageSubproblem k).modelGradient) := by
            simpa [dotProduct_comm] using
              (EuclideanSpace.inner_eq_star_dotProduct
                dHat ((method.stageSubproblem k).modelGradient)).symm
  -- Rewrite the model difference at `t • dHat` into the exact source linear and quadratic terms.
  simpa [LinearTrustRegionMethod.hessianApproximation, LinearTrustRegion.model,
    hInner, pow_two, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, sub_eq_add_neg,
    add_assoc, add_left_comm, add_comm, mul_assoc, mul_left_comm, mul_comm] using hModel

/-- Helper for Chapter13 Theorem 13.2.2: if the sampled trust-region radii
`method.radius (φ k)` do not converge to `0`, then a strict-mono refinement of that sampled tail
still carries one fixed positive lower radius bound. -/
theorem LinearTrustRegionMethod.existsRadiusLowerSubsubsequence_of_notTendstoRadiusZero
    (method : LinearTrustRegionMethod n me mi) {φ : ℕ → ℕ}
    (hNot :
      ¬ Tendsto (fun k : ℕ ↦ method.radius (φ k)) atTop (nhds 0)) :
    ∃ δ : ℝ, 0 < δ ∧
      ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
        ∀ j : ℕ, δ ≤ method.radius (φ (ψ j)) := by
  rw [Metric.tendsto_atTop] at hNot
  push Not at hNot
  rcases hNot with ⟨δ, hδ, hbad⟩
  have hFreq :
      ∃ᶠ n : ℕ in atTop, δ ≤ dist (method.radius (φ n)) 0 :=
    (Filter.frequently_atTop).2 hbad
  obtain ⟨ψ, hψmono, hψbad⟩ := Filter.extraction_of_frequently_atTop hFreq
  refine ⟨δ, hδ, ψ, hψmono, ?_⟩
  intro j
  have hRadiusNonneg : 0 ≤ method.radius (φ (ψ j)) := by
    -- Every recorded trust-region radius is strictly positive by the stage-state owner.
    change 0 ≤ (method.stageState (φ (ψ j))).radius
    exact (method.stageState (φ (ψ j))).radius_pos.le
  -- Turn the extracted distance lower bound back into an ordinary lower bound on the radius.
  simpa [dist_eq_norm, Real.norm_eq_abs, abs_of_nonneg hRadiusNonneg] using hψbad j

/-- Helper for Chapter13 Theorem 13.2.2: on the large-radius branch, the radius-lower-bound
extraction can be paired immediately with the already-known objective-drop convergence to `0`
along the same strict-mono refinement. -/
theorem LinearTrustRegionMethod.existsRadiusLowerSubsubsequence_withObjectiveDropTendstoZero
    (method : LinearTrustRegionMethod n me mi) {φ : ℕ → ℕ}
    (hDropZero :
      Tendsto
        (fun k : ℕ ↦
          method.problem.objective (method.iterate (φ k)) -
            method.problem.objective (method.iterate (φ k + 1)))
        atTop
        (nhds 0))
    (hNot :
      ¬ Tendsto (fun k : ℕ ↦ method.radius (φ k)) atTop (nhds 0)) :
    ∃ δ : ℝ, 0 < δ ∧
      ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
        (∀ j : ℕ, δ ≤ method.radius (φ (ψ j))) ∧
          Tendsto
            (fun j : ℕ ↦
              method.problem.objective (method.iterate (φ (ψ j))) -
                method.problem.objective (method.iterate (φ (ψ j) + 1)))
            atTop
            (nhds 0) := by
  rcases
      method.existsRadiusLowerSubsubsequence_of_notTendstoRadiusZero
        hNot with
    ⟨δ, hδ, ψ, hψ, hRadiusLower⟩
  refine ⟨δ, hδ, ψ, hψ, hRadiusLower, ?_⟩
  -- Reindex the sampled objective-drop limit along the extracted strict-mono refinement.
  exact hDropZero.comp hψ.tendsto_atTop

/-- Helper for Chapter13 Theorem 13.2.2: once the sampled radii tend to `0`, the common-margin
stage-feasibility package can be instantiated at the concrete half-radius witness
`(method.radius (φ k) / 2) • dHat` on a tail. -/
theorem LinearTrustRegionMethod.eventuallyStageFeasible_halfRadiusWitness_of_tendstoRadiusZero
    (method : LinearTrustRegionMethod n me mi) {φ : ℕ → ℕ} {dHat : Point} {τ : ℝ}
    (hτ : 0 < τ)
    (hRadiusZero :
      Tendsto (fun k : ℕ ↦ method.radius (φ k)) atTop (nhds 0))
    (hStageFeasible :
      ∀ᶠ k : ℕ in atTop,
        ∀ t, 0 ≤ t → t ≤ min τ (method.radius (φ k)) →
          t • dHat ∈
            LinearTrustRegion.feasibleSteps method.problem (method.stageState (φ k))) :
    ∀ᶠ k : ℕ in atTop,
      (method.radius (φ k) / 2) • dHat ∈
        LinearTrustRegion.feasibleSteps method.problem (method.stageState (φ k)) := by
  have hEventuallyRadiusLt :
      ∀ᶠ k : ℕ in atTop, method.radius (φ k) < 2 * τ := by
    have hTwoTauPos : 0 < 2 * τ := by positivity
    exact hRadiusZero.eventually (Iio_mem_nhds hTwoTauPos)
  filter_upwards [hStageFeasible, hEventuallyRadiusLt] with k hkFeasible hkRadiusLt
  have hRadiusNonneg : 0 ≤ method.radius (φ k) := by
    -- Every recorded trust-region radius is strictly positive.
    change 0 ≤ (method.stageState (φ k)).radius
    exact (method.stageState (φ k)).radius_pos.le
  have hHalfNonneg : 0 ≤ method.radius (φ k) / 2 := by positivity
  have hHalfLeTau : method.radius (φ k) / 2 ≤ τ := by
    linarith
  have hHalfLeMin :
      method.radius (φ k) / 2 ≤ min τ (method.radius (φ k)) := by
    -- The half-radius witness is bounded both by the common inactive-margin scale and by the
    -- current trust-region radius itself.
    refine le_min hHalfLeTau ?_
    linarith
  exact hkFeasible (method.radius (φ k) / 2) hHalfNonneg hHalfLeMin

/-- Helper for Chapter13 Theorem 13.2.2: if the shifted full-step acceptance ratios
`method.acceptanceRatio (k + 1)` are eventually below `1 / 4`, then the shifted trust-region
radii `method.radius (k + 1)` converge to `0` because Step 4 halves the radius on that tail. -/
theorem LinearTrustRegionMethod.tendstoShiftedRadiusZero_of_eventuallyAcceptanceRatio_lt_quarter
    (method : LinearTrustRegionMethod n me mi)
    (hAllActive : ∀ k : ℕ, 1 ≤ k → method.active k)
    (hNoStageStops : ∀ k : ℕ, method.active k → ¬ method.stageStops k)
    (hRatio :
      ∀ᶠ k : ℕ in atTop, method.acceptanceRatio (k + 1) < (1 / 4 : ℝ)) :
    Tendsto (fun k : ℕ ↦ method.radius (k + 1)) atTop (nhds 0) := by
  rcases Filter.eventually_atTop.1 hRatio with ⟨N, hNRatio⟩
  let u : ℕ → ℝ := fun k ↦ method.radius (k + 1)
  let v : ℕ → ℝ := fun t ↦ u (t + N)
  have hvStep : ∀ t : ℕ, v (t + 1) = v t / 2 := by
    intro t
    have hkActive : method.active (N + t + 1) := by
      exact hAllActive (N + t + 1) (Nat.succ_le_succ (Nat.zero_le (N + t)))
    have hkContinue : ¬ method.stageStops (N + t + 1) := hNoStageStops _ hkActive
    have hkRatio : method.acceptanceRatio (N + t + 1) < (1 / 4 : ℝ) :=
      hNRatio (N + t) (Nat.le_add_right N t)
    -- On this tail the Step-4 update always takes the halving branch.
    calc
      v (t + 1) = method.radius (N + t + 2) := by
        simp [u, v, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]
      _ = LinearTrustRegion.nextRadius (method.stageState (N + t + 1))
            (method.direction (N + t + 1))
            (method.acceptanceRatio (N + t + 1)) := by
              rw [← method.radius_succ_eq (N + t + 1) hkActive hkContinue]
      _ = (method.stageState (N + t + 1)).radius / 2 := by
            rw [LinearTrustRegion.nextRadius, if_pos hkRatio]
      _ = method.radius (N + t + 1) / 2 := by
            rfl
      _ = v t / 2 := by
            simp [u, v, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]
  have hvFormula :
      ∀ t : ℕ, v t = method.radius (N + 1) * (1 / 2 : ℝ) ^ t := by
    intro t
    induction t with
    | zero =>
        simp [u, v]
    | succ t iht =>
        -- Solve the scalar recurrence `v (t + 1) = v t / 2` explicitly.
        calc
          v (t + 1) = v t / 2 := hvStep t
          _ = v t * (1 / 2 : ℝ) := by ring
          _ = (method.radius (N + 1) * (1 / 2 : ℝ) ^ t) * (1 / 2 : ℝ) := by
                rw [iht]
          _ = method.radius (N + 1) * (1 / 2 : ℝ) ^ (t + 1) := by
                rw [pow_succ]
                ring
  have hPowZero :
      Tendsto (fun t : ℕ ↦ (1 / 2 : ℝ) ^ t) atTop (nhds 0) := by
    exact tendsto_pow_atTop_nhds_zero_of_abs_lt_one (by norm_num)
  have hvZero : Tendsto v atTop (nhds 0) := by
    have hGeom :
        Tendsto
          (fun t : ℕ ↦ method.radius (N + 1) * (1 / 2 : ℝ) ^ t)
          atTop
          (nhds 0) := by
      simpa using hPowZero.const_mul (method.radius (N + 1))
    exact Tendsto.congr' (Eventually.of_forall fun t ↦ (hvFormula t).symm) hGeom
  -- Remove the finite shift from the explicit tail formula.
  exact (Filter.tendsto_add_atTop_iff_nat N).1 (by simpa [u, v] using hvZero)

/-- Helper for Chapter13 Theorem 13.2.2: if the shifted radii `method.radius (k + 1)` do not
converge to `0`, then there is a strict-mono shifted subsequence on which the corresponding
full-step acceptance ratios stay above the source threshold `1 / 4`. -/
theorem LinearTrustRegionMethod.existsShiftedQuarterRatioSubsubsequence_of_notTendstoRadiusZero
    (method : LinearTrustRegionMethod n me mi)
    (hAllActive : ∀ k : ℕ, 1 ≤ k → method.active k)
    (hNoStageStops : ∀ k : ℕ, method.active k → ¬ method.stageStops k)
    (hNot :
      ¬ Tendsto (fun k : ℕ ↦ method.radius (k + 1)) atTop (nhds 0)) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      ∀ j : ℕ, (1 / 4 : ℝ) ≤ method.acceptanceRatio (ψ j + 1) := by
  have hFreq :
      ∃ᶠ k : ℕ in atTop, (1 / 4 : ℝ) ≤ method.acceptanceRatio (k + 1) := by
    by_contra hNoFreq
    have hEventuallyLt :
        ∀ᶠ k : ℕ in atTop, method.acceptanceRatio (k + 1) < (1 / 4 : ℝ) := by
      simpa [not_le] using (not_frequently.mp hNoFreq)
    exact
      hNot
        (method.tendstoShiftedRadiusZero_of_eventuallyAcceptanceRatio_lt_quarter
          hAllActive
          hNoStageStops
          hEventuallyLt)
  -- Extract a strict-mono enumeration of the infinitely many shifted indices with ratio
  -- at least `1 / 4`.
  exact Filter.extraction_of_frequently_atTop hFreq

/-- Helper for Chapter13 Theorem 13.2.2: if the shifted full sequence
`method.radius (k + 1)` tends to `0`, then every sampled active subsequence of radii
`method.radius (φ k)` also tends to `0`. -/
theorem LinearTrustRegionMethod.tendstoSampledRadiusZero_of_tendstoShiftedRadiusZero
    (method : LinearTrustRegionMethod n me mi)
    {φ : ℕ → ℕ}
    (hφ : StrictMono φ)
    (hactive : ∀ k : ℕ, method.active (φ k))
    (hRadiusZero :
      Tendsto (fun k : ℕ ↦ method.radius (k + 1)) atTop (nhds 0)) :
    Tendsto (fun k : ℕ ↦ method.radius (φ k)) atTop (nhds 0) := by
  let ψ : ℕ → ℕ := fun k ↦ φ k - 1
  have hψmono : StrictMono ψ := by
    intro a b hab
    have hφab : φ a < φ b := hφ hab
    have hEqA : ψ a + 1 = φ a := by
      dsimp [ψ]
      simpa [Nat.sub_add_cancel (method.active_pos _ (hactive a))]
    have hEqB : ψ b + 1 = φ b := by
      dsimp [ψ]
      simpa [Nat.sub_add_cancel (method.active_pos _ (hactive b))]
    by_contra hNot
    have hLe : ψ b ≤ ψ a := Nat.not_lt.mp hNot
    have hLe' : ψ b + 1 ≤ ψ a + 1 := Nat.succ_le_succ hLe
    have : φ b ≤ φ a := by
      simpa [hEqA, hEqB] using hLe'
    exact (not_le_of_gt hφab) this
  have hRadiusEq :
      ∀ k : ℕ, method.radius (φ k) = method.radius (ψ k + 1) := by
    intro k
    have hφkPos : 1 ≤ φ k := method.active_pos _ (hactive k)
    dsimp [ψ]
    simpa [Nat.sub_add_cancel hφkPos]
  have hShiftComp :
      Tendsto (fun k : ℕ ↦ method.radius (ψ k + 1)) atTop (nhds 0) :=
    hRadiusZero.comp hψmono.tendsto_atTop
  exact Tendsto.congr' (Eventually.of_forall fun k ↦ (hRadiusEq k).symm) hShiftComp

/-- Helper for Chapter13 Theorem 13.2.2: if the sampled radius tail `method.radius (φ k)` does
not converge to `0`, then the shifted full tail `method.radius (k + 1)` cannot converge to `0`
either, because such a shifted limit would force the sampled limit by reindexing. -/
theorem LinearTrustRegionMethod.notTendstoShiftedRadiusZero_of_notTendstoSampledRadiusZero
    (method : LinearTrustRegionMethod n me mi)
    {φ : ℕ → ℕ}
    (hφ : StrictMono φ)
    (hactive : ∀ k : ℕ, method.active (φ k))
    (hNot :
      ¬ Tendsto (fun k : ℕ ↦ method.radius (φ k)) atTop (nhds 0)) :
    ¬ Tendsto (fun k : ℕ ↦ method.radius (k + 1)) atTop (nhds 0) := by
  -- Route correction: first move the sampled nonconvergence back to the full shifted tail, then
  -- reuse the existing Step-4 quarter-ratio extraction on that canonical sequence.
  intro hShifted
  exact hNot
    (method.tendstoSampledRadiusZero_of_tendstoShiftedRadiusZero
      hφ
      hactive
      hShifted)

/-- Helper for Chapter13 Theorem 13.2.2: if the sampled radii `method.radius (φ k)` do not
converge to `0`, then the Step-4 quarter-threshold branch already occurs infinitely often on the
shifted full tail `method.acceptanceRatio (k + 1)`. -/
theorem LinearTrustRegionMethod.existsShiftedQuarterRatioSubsubsequence_of_notTendstoSampledRadiusZero
    (method : LinearTrustRegionMethod n me mi)
    {φ : ℕ → ℕ}
    (hφ : StrictMono φ)
    (hactive : ∀ k : ℕ, method.active (φ k))
    (hAllActive : ∀ k : ℕ, 1 ≤ k → method.active k)
    (hNoStageStops : ∀ k : ℕ, method.active k → ¬ method.stageStops k)
    (hNot :
      ¬ Tendsto (fun k : ℕ ↦ method.radius (φ k)) atTop (nhds 0)) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      ∀ j : ℕ, (1 / 4 : ℝ) ≤ method.acceptanceRatio (ψ j + 1) := by
  have hShiftedNot :
      ¬ Tendsto (fun k : ℕ ↦ method.radius (k + 1)) atTop (nhds 0) :=
    method.notTendstoShiftedRadiusZero_of_notTendstoSampledRadiusZero
      hφ
      hactive
      hNot
  -- Reuse the full-tail Step-4 extraction once the sampled tail has been moved back to the
  -- shifted sequence where the radius update theorems already live.
  exact
    method.existsShiftedQuarterRatioSubsubsequence_of_notTendstoRadiusZero
      hAllActive
      hNoStageStops
      hShiftedNot

/-- Helper for Chapter13 Theorem 13.2.2: any acceptance-ratio tail converging to `1` eventually
lies above the fixed source threshold `1 / 4`. -/
theorem LinearTrustRegionMethod.eventuallyQuarterLe_acceptanceRatio_of_tendsto_one
    (method : LinearTrustRegionMethod n me mi) {φ : ℕ → ℕ}
    (hRatio :
      Tendsto (fun k : ℕ ↦ method.acceptanceRatio (φ k)) atTop (nhds 1)) :
    ∀ᶠ k : ℕ in atTop, (1 / 4 : ℝ) ≤ method.acceptanceRatio (φ k) := by
  have hMid : (5 / 8 : ℝ) < 1 := by
    norm_num
  have hEventually :
      ∀ᶠ k : ℕ in atTop, (5 / 8 : ℝ) < method.acceptanceRatio (φ k) := by
    -- Any neighborhood of the ratio limit `1` eventually captures the sampled tail.
    exact hRatio.eventually (Ioi_mem_nhds hMid)
  -- The midpoint `5 / 8` sits strictly above `1 / 4`, so the open eventual bound implies the
  -- closed source threshold.
  filter_upwards [hEventually] with k hk
  linarith

/-- Helper for Chapter13 Theorem 13.2.2: if the sampled acceptance-ratio tail
`method.acceptanceRatio (φ k)` falls below `1 / 4` infinitely often, then extracting those
indices yields a strict-mono sampled refinement carrying the low-ratio property pointwise. -/
theorem LinearTrustRegionMethod.existsLowRatioSubsubsequence_of_frequentlyAcceptanceRatio_lt_quarter
    (method : LinearTrustRegionMethod n me mi) {φ : ℕ → ℕ}
    (hLowFreq :
      ∃ᶠ k : ℕ in atTop, method.acceptanceRatio (φ k) < (1 / 4 : ℝ)) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      ∀ j : ℕ, method.acceptanceRatio (φ (ψ j)) < (1 / 4 : ℝ) := by
  -- This is the direct source-style `K₁` extraction on the sampled tail.
  exact Filter.extraction_of_frequently_atTop hLowFreq

/-- Helper for Chapter13 Theorem 13.2.2: if the shifted trust-region radii
`method.radius (k + 1)` converge to `0`, then the shifted full-step acceptance ratios must still
fall below the source threshold `1 / 4` infinitely often. Otherwise an eventual quarter-ratio
tail would force the shifted radii not to converge to `0`. -/
theorem LinearTrustRegionMethod.existsShiftedLowRatioSubsubsequence_of_tendstoRadiusZero
    (method : LinearTrustRegionMethod n me mi)
    (hAllActive : ∀ k : ℕ, 1 ≤ k → method.active k)
    (hNoStageStops : ∀ k : ℕ, method.active k → ¬ method.stageStops k)
    (hRadiusZero :
      Tendsto (fun k : ℕ ↦ method.radius (k + 1)) atTop (nhds 0)) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      ∀ j : ℕ, method.acceptanceRatio (ψ j + 1) < (1 / 4 : ℝ) := by
  have hLowFreq :
      ∃ᶠ k : ℕ in atTop, method.acceptanceRatio (k + 1) < (1 / 4 : ℝ) := by
    by_contra hNoLowFreq
    have hQuarterEventually :
        ∀ᶠ k : ℕ in atTop, (1 / 4 : ℝ) ≤ method.acceptanceRatio (k + 1) := by
      -- If low-ratio stages were only finite, the complementary quarter-ratio branch would
      -- eventually hold on the shifted full tail.
      simpa [not_lt] using (not_frequently.mp hNoLowFreq)
    have hNotRadiusZero :
        ¬ Tendsto (fun k : ℕ ↦ method.radius (k + 1)) atTop (nhds 0) := by
      have hRadiusMono :
          ∀ᶠ k : ℕ in atTop, method.radius (k + 1) ≤ method.radius (k + 2) := by
        filter_upwards [hQuarterEventually] with k hkRatio
        have hkActive : method.active (k + 1) :=
          hAllActive (k + 1) (Nat.succ_le_succ (Nat.zero_le k))
        have hkContinue : ¬ method.stageStops (k + 1) :=
          hNoStageStops (k + 1) hkActive
        -- Once the ratio is at least `1 / 4`, Step 4 cannot shrink the next radius.
        rw [method.radius_succ_eq (k + 1) hkActive hkContinue]
        rw [LinearTrustRegion.nextRadius]
        split_ifs with hQuarter hMid
        · have hRadNonneg : 0 ≤ method.radius (k + 1) := by
            change 0 ≤ (method.stageState (k + 1)).radius
            exact (method.stageState (k + 1)).radius_pos.le
          nlinarith
        · change method.radius (k + 1) ≤ method.radius (k + 1)
          exact le_rfl
        · change method.radius (k + 1) ≤ 2 * method.radius (k + 1)
          have hRadNonneg : 0 ≤ method.radius (k + 1) := by
            change 0 ≤ (method.stageState (k + 1)).radius
            exact (method.stageState (k + 1)).radius_pos.le
          nlinarith
      intro hTendsto
      rcases Filter.eventually_atTop.1 hRadiusMono with ⟨N, hNmono⟩
      have hBasePos : 0 < method.radius (N + 1) := by
        change 0 < (method.stageState (N + 1)).radius
        exact (method.stageState (N + 1)).radius_pos
      have hSmall :
          ∀ᶠ k : ℕ in atTop, method.radius (k + 1) < method.radius (N + 1) / 2 := by
        exact hTendsto.eventually (Iio_mem_nhds (by linarith))
      rcases Filter.eventually_atTop.1 hSmall with ⟨M, hM⟩
      let v : ℕ → ℝ := fun t ↦ method.radius (N + t + 1)
      have hvStep : ∀ t : ℕ, v t ≤ v (t + 1) := by
        intro t
        have hNt : N ≤ N + t := Nat.le_add_right N t
        specialize hNmono (N + t) hNt
        simpa [v, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hNmono
      have hvMono : Monotone v := monotone_nat_of_le_succ hvStep
      let K := max N M
      have hKM : M ≤ K := le_max_right N M
      have hLower : method.radius (N + 1) ≤ method.radius (K + 1) := by
        have hmono0 : v 0 ≤ v (K - N) := hvMono (Nat.zero_le (K - N))
        calc
          method.radius (N + 1) = v 0 := by simp [v]
          _ ≤ v (K - N) := hmono0
          _ = method.radius (K + 1) := by
            have hIndex : N + (K - N) + 1 = K + 1 := by omega
            dsimp [v]
            simp [hIndex]
      have hUpper : method.radius (K + 1) < method.radius (N + 1) / 2 := hM K hKM
      linarith
    exact hNotRadiusZero hRadiusZero
  -- Extract the source-style low-ratio index set on the shifted full tail.
  exact Filter.extraction_of_frequently_atTop hLowFreq

/-- Helper for Chapter13 Theorem 13.2.2: on a tail where the full-step acceptance ratios stay
above the source threshold `1 / 4`, the Step-4 radius update can no longer shrink the next
trust-region radius. -/
theorem LinearTrustRegionMethod.eventuallyRadiusMono_of_eventuallyQuarterLeAcceptanceRatio
    (method : LinearTrustRegionMethod n me mi)
    (hAllActive : ∀ k : ℕ, 1 ≤ k → method.active k)
    (hNoStageStops : ∀ k : ℕ, method.active k → ¬ method.stageStops k)
    (hRatio :
      ∀ᶠ k : ℕ in atTop, (1 / 4 : ℝ) ≤ method.acceptanceRatio (k + 1)) :
    ∀ᶠ k : ℕ in atTop, method.radius (k + 1) ≤ method.radius (k + 2) := by
  filter_upwards [hRatio] with k hkRatio
  have hkActive : method.active (k + 1) :=
    hAllActive (k + 1) (Nat.succ_le_succ (Nat.zero_le k))
  have hkContinue : ¬ method.stageStops (k + 1) :=
    hNoStageStops (k + 1) hkActive
  have hRadiusNonneg : 0 ≤ method.radius (k + 1) := by
    -- Every recorded radius is strictly positive by the stage-state owner.
    change 0 ≤ (method.stageState (k + 1)).radius
    exact (method.stageState (k + 1)).radius_pos.le
  -- Normalize the Step-4 update at stage `k + 1` and inspect the threshold branches once.
  rw [method.radius_succ_eq (k + 1) hkActive hkContinue]
  rw [LinearTrustRegion.nextRadius]
  split_ifs with hQuarter hMid
  · linarith
  · change method.radius (k + 1) ≤ method.radius (k + 1)
    exact le_rfl
  · change method.radius (k + 1) ≤ 2 * method.radius (k + 1)
    linarith

/-- Helper for Chapter13 Theorem 13.2.2: an eventually nondecreasing shifted radius tail cannot
converge to `0`, because the first radius on that tail becomes a permanent positive lower bound. -/
theorem LinearTrustRegionMethod.notTendstoRadiusZero_of_eventuallyRadiusMono
    (method : LinearTrustRegionMethod n me mi)
    (hMono : ∀ᶠ k : ℕ in atTop, method.radius (k + 1) ≤ method.radius (k + 2)) :
    ¬ Tendsto (fun k : ℕ ↦ method.radius (k + 1)) atTop (nhds 0) := by
  intro hTendsto
  rcases Filter.eventually_atTop.1 hMono with ⟨N, hNmono⟩
  have hBasePos : 0 < method.radius (N + 1) := by
    -- The first shifted radius on the monotone tail is strictly positive by construction.
    change 0 < (method.stageState (N + 1)).radius
    exact (method.stageState (N + 1)).radius_pos
  have hSmall :
      ∀ᶠ k : ℕ in atTop, method.radius (k + 1) < method.radius (N + 1) / 2 := by
    -- Convergence to `0` eventually puts the shifted radii below half that fixed positive value.
    exact hTendsto.eventually (Iio_mem_nhds (by linarith))
  rcases Filter.eventually_atTop.1 hSmall with ⟨M, hM⟩
  let v : ℕ → ℝ := fun t ↦ method.radius (N + t + 1)
  have hvStep : ∀ t : ℕ, v t ≤ v (t + 1) := by
    intro t
    have hNt : N ≤ N + t := Nat.le_add_right N t
    specialize hNmono (N + t) hNt
    simpa [v, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hNmono
  have hvMono : Monotone v := monotone_nat_of_le_succ hvStep
  let K := max N M
  have hKN : N ≤ K := le_max_left N M
  have hKM : M ≤ K := le_max_right N M
  have hLower : method.radius (N + 1) ≤ method.radius (K + 1) := by
    -- The reindexed monotone tail keeps every later shifted radius above the base value.
    have hmono0 : v 0 ≤ v (K - N) := hvMono (Nat.zero_le (K - N))
    calc
      method.radius (N + 1) = v 0 := by simp [v]
      _ ≤ v (K - N) := hmono0
      _ = method.radius (K + 1) := by
        have hIndex : N + (K - N) + 1 = K + 1 := by omega
        dsimp [v]
        simp [hIndex]
  have hUpper : method.radius (K + 1) < method.radius (N + 1) / 2 := hM K hKM
  linarith

/-- Helper for Chapter13 Theorem 13.2.2: once the full-step acceptance ratios are eventually
above `1 / 4`, the shifted radius tail cannot converge to `0`. -/
theorem LinearTrustRegionMethod.notTendstoRadiusZero_of_eventuallyQuarterLeAcceptanceRatio
    (method : LinearTrustRegionMethod n me mi)
    (hAllActive : ∀ k : ℕ, 1 ≤ k → method.active k)
    (hNoStageStops : ∀ k : ℕ, method.active k → ¬ method.stageStops k)
    (hRatio :
      ∀ᶠ k : ℕ in atTop, (1 / 4 : ℝ) ≤ method.acceptanceRatio (k + 1)) :
    ¬ Tendsto (fun k : ℕ ↦ method.radius (k + 1)) atTop (nhds 0) := by
  -- Route correction: isolate the Step-4 bookkeeping from the analytic ratio estimate so the
  -- final theorem only needs to supply the eventual quarter-threshold tail.
  exact
    method.notTendstoRadiusZero_of_eventuallyRadiusMono <|
      method.eventuallyRadiusMono_of_eventuallyQuarterLeAcceptanceRatio
        hAllActive
        hNoStageStops
        hRatio

/-- Helper for Chapter13 Theorem 13.2.2: if the sampled predicted reductions dominate the radius
linearly and the actual-versus-predicted gap is quadratic in that same radius, then the sampled
acceptance ratios eventually clear the source threshold `1 / 4`. -/
theorem LinearTrustRegionMethod.eventuallyQuarterLeAcceptanceRatio_of_predictedLowerQuadraticError
    (method : LinearTrustRegionMethod n me mi) {φ : ℕ → ℕ} {c C : ℝ}
    (hc : 0 < c)
    (hC : 0 ≤ C)
    (hRadiusZero :
      Tendsto (fun k : ℕ ↦ method.radius (φ k)) atTop (nhds 0))
    (hPredLower :
      ∀ᶠ k : ℕ in atTop,
        c * method.radius (φ k) ≤
          LinearTrustRegion.predictedReduction method.problem
            (method.stageState (φ k)) (method.stageSubproblem (φ k)))
    (hError :
      ∀ᶠ k : ℕ in atTop,
        |LinearTrustRegion.actualReduction method.problem
            (method.stageState (φ k)) (method.direction (φ k)) -
            LinearTrustRegion.predictedReduction method.problem
              (method.stageState (φ k)) (method.stageSubproblem (φ k))| ≤
          C * (method.radius (φ k)) ^ (2 : ℕ)) :
    ∀ᶠ k : ℕ in atTop, (1 / 4 : ℝ) ≤ method.acceptanceRatio (φ k) := by
  have hSmallRadius :
      ∀ᶠ k : ℕ in atTop,
        method.radius (φ k) < min 1 (c / (4 * max 1 C)) := by
    have hBoundPos : 0 < min 1 (c / (4 * max 1 C)) := by
      have hDenPos : 0 < 4 * max 1 C := by
        positivity
      have hFracPos : 0 < c / (4 * max 1 C) := by
        exact div_pos hc hDenPos
      exact lt_min (by norm_num) hFracPos
    -- A sufficiently small sampled radius makes the quadratic error term negligible compared to
    -- the linear predicted-reduction lower bound.
    exact hRadiusZero.eventually (Iio_mem_nhds hBoundPos)
  filter_upwards [hPredLower, hError, hSmallRadius] with k hPred hGap hkSmall
  let rk : ℝ := method.radius (φ k)
  let predk : ℝ :=
    LinearTrustRegion.predictedReduction method.problem
      (method.stageState (φ k)) (method.stageSubproblem (φ k))
  let aredk : ℝ :=
    LinearTrustRegion.actualReduction method.problem
      (method.stageState (φ k)) (method.direction (φ k))
  have hPred' : c * rk ≤ predk := by
    simpa [rk, predk] using hPred
  have hGap' : |aredk - predk| ≤ C * rk ^ (2 : ℕ) := by
    simpa [rk, predk, aredk] using hGap
  have hkSmallOne : rk < 1 := by
    exact lt_of_lt_of_le hkSmall (min_le_left _ _)
  have hkSmallCoeff : rk < c / (4 * max 1 C) := by
    exact lt_of_lt_of_le hkSmall (min_le_right _ _)
  have hrkPos : 0 < rk := by
    dsimp [rk]
    change 0 < (method.stageState (φ k)).radius
    exact (method.stageState (φ k)).radius_pos
  have hrkNonneg : 0 ≤ rk := hrkPos.le
  have hPredPos : 0 < predk := by
    nlinarith [hPred', hc, hrkPos]
  let M : ℝ := max 1 C
  have hMPos : 0 < M := by
    dsimp [M]
    exact lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hMMulLt : M * rk < c / 4 := by
    have hMulLt : M * rk < M * (c / (4 * M)) := by
      exact mul_lt_mul_of_pos_left hkSmallCoeff hMPos
    have hEq : M * (c / (4 * M)) = c / 4 := by
      field_simp [hMPos.ne']
    simpa [hEq] using hMulLt
  have hCrLe : C * rk ≤ c / 4 := by
    have hCLeM : C ≤ M := by
      dsimp [M]
      exact le_max_right _ _
    have hCompare : C * rk ≤ M * rk := by
      exact mul_le_mul_of_nonneg_right hCLeM hrkNonneg
    exact le_trans hCompare (le_of_lt hMMulLt)
  have hErrorLeLinear : C * rk ^ (2 : ℕ) ≤ (c / 4) * rk := by
    have hkSmallOneLe : rk ≤ 1 := le_of_lt hkSmallOne
    nlinarith [hC, hrkNonneg, hkSmallOneLe, hCrLe]
  have hErrorLePredQuarter : C * rk ^ (2 : ℕ) ≤ predk / 4 := by
    nlinarith [hPred', hErrorLeLinear]
  rcases abs_le.mp hGap' with ⟨hGapLower, _hGapUpper⟩
  have hQuarterMul : (1 / 4 : ℝ) * predk ≤ aredk := by
    -- The quadratic gap is eventually small enough that the actual reduction still keeps at
    -- least one quarter of the predicted reduction.
    nlinarith [hGapLower, hErrorLePredQuarter]
  -- Rewrite the acceptance ratio only once, after the denominator has been shown positive.
  simpa [aredk, predk, LinearTrustRegionMethod.acceptanceRatio,
    LinearTrustRegionMethod.direction, LinearTrustRegion.acceptanceRatio] using
    (le_div_iff₀ hPredPos).2 hQuarterMul

/-- Helper for Chapter13 Theorem 13.2.2: if the sampled predicted reductions dominate the radius
linearly and the actual-versus-predicted gap is little-o of that same radius, then the sampled
acceptance ratios eventually clear the source threshold `1 / 4`. -/
theorem LinearTrustRegionMethod.eventuallyQuarterLeAcceptanceRatio_of_predictedLowerLittleOError
    (method : LinearTrustRegionMethod n me mi) {φ : ℕ → ℕ} {c : ℝ}
    (hc : 0 < c)
    (hPredLower :
      ∀ᶠ k : ℕ in atTop,
        c * method.radius (φ k) ≤
          LinearTrustRegion.predictedReduction method.problem
            (method.stageState (φ k)) (method.stageSubproblem (φ k)))
    (hError :
      ∀ ε > 0, ∀ᶠ k : ℕ in atTop,
        |LinearTrustRegion.actualReduction method.problem
            (method.stageState (φ k)) (method.direction (φ k)) -
            LinearTrustRegion.predictedReduction method.problem
              (method.stageState (φ k)) (method.stageSubproblem (φ k))| ≤
          ε * method.radius (φ k)) :
    ∀ᶠ k : ℕ in atTop, (1 / 4 : ℝ) ≤ method.acceptanceRatio (φ k) := by
  have hErrorQuarter :
      ∀ᶠ k : ℕ in atTop,
        |LinearTrustRegion.actualReduction method.problem
            (method.stageState (φ k)) (method.direction (φ k)) -
            LinearTrustRegion.predictedReduction method.problem
              (method.stageState (φ k)) (method.stageSubproblem (φ k))| ≤
          (c / 4) * method.radius (φ k) :=
    hError (c / 4) (by positivity)
  filter_upwards [hPredLower, hErrorQuarter] with k hPred hGap
  let rk : ℝ := method.radius (φ k)
  let predk : ℝ :=
    LinearTrustRegion.predictedReduction method.problem
      (method.stageState (φ k)) (method.stageSubproblem (φ k))
  let aredk : ℝ :=
    LinearTrustRegion.actualReduction method.problem
      (method.stageState (φ k)) (method.direction (φ k))
  have hrkPos : 0 < rk := by
    dsimp [rk]
    change 0 < (method.stageState (φ k)).radius
    exact (method.stageState (φ k)).radius_pos
  have hPred' : c * rk ≤ predk := by
    simpa [rk, predk] using hPred
  have hPredPos : 0 < predk := by
    nlinarith [hPred', hc, hrkPos]
  have hGap' : |aredk - predk| ≤ (c / 4) * rk := by
    simpa [rk, predk, aredk] using hGap
  have hGapQuarter : (c / 4) * rk ≤ predk / 4 := by
    nlinarith [hPred']
  rcases abs_le.mp hGap' with ⟨hGapLower, _hGapUpper⟩
  have hQuarterMul : (1 / 4 : ℝ) * predk ≤ aredk := by
    -- The little-o error is eventually at most one quarter of the predicted reduction.
    nlinarith [hGapLower, hGapQuarter]
  -- Rewrite the acceptance ratio only after the predicted denominator is known to be positive.
  simpa [aredk, predk, LinearTrustRegionMethod.acceptanceRatio,
    LinearTrustRegionMethod.direction, LinearTrustRegion.acceptanceRatio] using
    (le_div_iff₀ hPredPos).2 hQuarterMul

/-- Helper for Chapter13 Theorem 13.2.2: on a low-ratio sampled refinement `φ ∘ ψ`, a positive
linear lower bound for predicted reduction together with a little-o actual-versus-predicted error
forces an eventual quarter-ratio tail, contradicting the defining low-ratio property of that
refinement. -/
theorem LinearTrustRegionMethod.lowRatioRefinement_contradicts_predictedLowerLittleOError
    (method : LinearTrustRegionMethod n me mi) {φ ψ : ℕ → ℕ} {c : ℝ}
    (hc : 0 < c)
    (hψ : StrictMono ψ)
    (hLowRatio : ∀ j : ℕ, method.acceptanceRatio (φ (ψ j)) < (1 / 4 : ℝ))
    (hPredLower :
      ∀ᶠ k : ℕ in atTop,
        c * method.radius (φ k) ≤
          LinearTrustRegion.predictedReduction method.problem
            (method.stageState (φ k)) (method.stageSubproblem (φ k)))
    (hError :
      ∀ ε > 0, ∀ᶠ j : ℕ in atTop,
        |LinearTrustRegion.actualReduction method.problem
            (method.stageState (φ (ψ j))) (method.direction (φ (ψ j))) -
            LinearTrustRegion.predictedReduction method.problem
              (method.stageState (φ (ψ j))) (method.stageSubproblem (φ (ψ j)))| ≤
          ε * method.radius (φ (ψ j))) :
    False := by
  have hPredLowerRefined :
      ∀ᶠ j : ℕ in atTop,
        c * method.radius (φ (ψ j)) ≤
          LinearTrustRegion.predictedReduction method.problem
            (method.stageState (φ (ψ j))) (method.stageSubproblem (φ (ψ j))) := by
    -- Reindex the predicted-reduction lower bound along the strict-mono low-ratio refinement.
    exact hψ.tendsto_atTop.eventually hPredLower
  have hQuarterEventually :
      ∀ᶠ j : ℕ in atTop, (1 / 4 : ℝ) ≤ method.acceptanceRatio (φ (ψ j)) := by
    -- On the refined tail, the little-o model-agreement estimate upgrades the same predicted
    -- lower bound into eventual quarter-ratio acceptance.
    exact
      method.eventuallyQuarterLeAcceptanceRatio_of_predictedLowerLittleOError
        hc
        hPredLowerRefined
        hError
  have hLowRatioEventually :
      ∀ᶠ j : ℕ in atTop, method.acceptanceRatio (φ (ψ j)) < (1 / 4 : ℝ) :=
    Eventually.of_forall hLowRatio
  rcases Filter.eventually_atTop.1 hQuarterEventually with ⟨Nq, hNq⟩
  rcases Filter.eventually_atTop.1 hLowRatioEventually with ⟨Nl, hNl⟩
  let N : ℕ := max Nq Nl
  have hQuarterAtN : (1 / 4 : ℝ) ≤ method.acceptanceRatio (φ (ψ N)) :=
    hNq N (le_max_left _ _)
  have hLowAtN : method.acceptanceRatio (φ (ψ N)) < (1 / 4 : ℝ) :=
    hNl N (le_max_right _ _)
  linarith

/-- Helper for Chapter13 Theorem 13.2.2: once the sampled tail has an eventual positive lower
bound for predicted reduction and quarter-ratio stages still occur infinitely often on that same
tail, extracting their intersection yields a fixed positive sampled objective-drop subsequence. -/
theorem LinearTrustRegionMethod.existsPositiveObjectiveDropSubsubsequence_of_predictedLowerQuarterRatio
    (method : LinearTrustRegionMethod n me mi) {φ : ℕ → ℕ} {c : ℝ}
    (hactive : ∀ k : ℕ, method.active (φ k))
    (hcontinue : ∀ k : ℕ, ¬ method.stageStops (φ k))
    (hc : 0 < c)
    (hPredLower :
      ∀ᶠ k : ℕ in atTop,
        c ≤
          LinearTrustRegion.predictedReduction method.problem
            (method.stageState (φ k)) (method.stageSubproblem (φ k)))
    (hRatioFreq :
      ∃ᶠ k : ℕ in atTop, (1 / 4 : ℝ) ≤ method.acceptanceRatio (φ k)) :
    ∃ c' : ℝ, 0 < c' ∧
      ∃ χ : ℕ → ℕ, StrictMono χ ∧
        ∀ j : ℕ,
          c' ≤
            method.problem.objective (method.iterate (φ (χ j))) -
              method.problem.objective (method.iterate (φ (χ j) + 1)) := by
  rcases Filter.extraction_of_frequently_atTop hRatioFreq with ⟨ψ, hψ, hRatio⟩
  have hPredLowerRefined :
      ∀ᶠ j : ℕ in atTop,
        c ≤
          LinearTrustRegion.predictedReduction method.problem
            (method.stageState (φ (ψ j))) (method.stageSubproblem (φ (ψ j))) := by
    exact hψ.tendsto_atTop.eventually hPredLower
  rcases Filter.eventually_atTop.1 hPredLowerRefined with ⟨N, hN⟩
  let χ : ℕ → ℕ := fun j ↦ ψ (j + N)
  have hχ : StrictMono χ := by
    intro a b hab
    dsimp [χ]
    exact hψ (Nat.add_lt_add_right hab N)
  refine ⟨c / 4, by linarith, χ, hχ, ?_⟩
  intro j
  have hkActive : method.active (φ (χ j)) := hactive (χ j)
  have hkContinue : ¬ method.stageStops (φ (χ j)) := hcontinue (χ j)
  have hRatioHere : (1 / 4 : ℝ) ≤ method.acceptanceRatio (φ (χ j)) := by
    dsimp [χ]
    exact hRatio (j + N)
  have hPredHere :
      c ≤
        LinearTrustRegion.predictedReduction method.problem
          (method.stageState (φ (χ j))) (method.stageSubproblem (φ (χ j))) := by
    dsimp [χ]
    exact hN (j + N) (Nat.le_add_left N j)
  have hDropQuarter :=
    method.objectiveDrop_ge_quarter_predictedReduction_of_ratio_ge_quarter
      (φ (χ j))
      hkActive
      hkContinue
      hRatioHere
  -- The fixed lower bound on predicted reduction converts directly into one fixed lower bound on
  -- the sampled objective drop after intersecting with the quarter-ratio tail.
  nlinarith

/-- Helper for Chapter13 Theorem 13.2.2: once the sampled large-radius branch already provides
quarter-ratio stages infinitely often on the same refined tail, the generic predicted-lower-plus-
quarter-ratio intersection immediately yields a fixed positive sampled objective-drop
subsubsequence. -/
theorem LinearTrustRegionMethod.existsPositiveObjectiveDropSubsubsequence_of_largeRadiusQuarterTail
    (method : LinearTrustRegionMethod n me mi) {φ : ℕ → ℕ} {c : ℝ}
    (hactive : ∀ k : ℕ, method.active (φ k))
    (hcontinue : ∀ k : ℕ, ¬ method.stageStops (φ k))
    (hc : 0 < c)
    (hPredLower :
      ∀ᶠ k : ℕ in atTop,
        c ≤
          LinearTrustRegion.predictedReduction method.problem
            (method.stageState (φ k)) (method.stageSubproblem (φ k)))
    (hQuarterFreq :
      ∃ᶠ k : ℕ in atTop, (1 / 4 : ℝ) ≤ method.acceptanceRatio (φ k)) :
    ∃ c' : ℝ, 0 < c' ∧
      ∃ χ : ℕ → ℕ, StrictMono χ ∧
        ∀ j : ℕ,
          c' ≤
            method.problem.objective (method.iterate (φ (χ j))) -
              method.problem.objective (method.iterate (φ (χ j) + 1)) := by
  -- This closes the large-radius branch once the quarter-ratio information has been moved onto
  -- the same sampled tail as the fixed-witness predicted lower bound.
  exact
    method.existsPositiveObjectiveDropSubsubsequence_of_predictedLowerQuarterRatio
      hactive
      hcontinue
      hc
      hPredLower
      hQuarterFreq

/-- Helper for Chapter13 Theorem 13.2.2: continuity of the ambient gradient along the feasible
set transports a strict negative gradient pairing at the accumulation point `xStar` to one
uniform positive lower bound on the sampled tail. -/
theorem LinearTrustRegionMethod.sampledPairingLower_of_gradientContinuousOnFeasible
    (method : LinearTrustRegionMethod n me mi)
    (hObjectiveGradientContinuousOnFeasible :
      ContinuousOn (gradient method.problem.objective) method.problem.feasibleSet)
    {xStar dHat : Point} {φ : ℕ → ℕ}
    (hxStarFeasible : xStar ∈ method.problem.feasibleSet)
    (hIterateFeasible : ∀ k : ℕ, method.iterate (φ k) ∈ method.problem.feasibleSet)
    (hxφ : Tendsto (fun k : ℕ ↦ method.iterate (φ k)) atTop (nhds xStar))
    (hdHatInner : inner ℝ dHat (gradient method.problem.objective xStar) < 0) :
    ∃ a : ℝ, 0 < a ∧
      ∀ᶠ k : ℕ in atTop,
        a ≤ -inner ℝ dHat (gradient method.problem.objective (method.iterate (φ k))) := by
  let pairing : Point → ℝ :=
    fun x ↦ -inner ℝ dHat (gradient method.problem.objective x)
  have hInner : Continuous fun v : Point ↦ inner ℝ dHat v :=
    continuous_const.inner continuous_id
  have hPairingWithin :
      ContinuousWithinAt pairing method.problem.feasibleSet xStar := by
    have hPairingRaw :
        ContinuousWithinAt
          (fun x : Point ↦ inner ℝ dHat (gradient method.problem.objective x))
          method.problem.feasibleSet xStar :=
      hInner.continuousAt.comp_continuousWithinAt
        (hObjectiveGradientContinuousOnFeasible xStar hxStarFeasible)
    simpa [pairing] using! hPairingRaw.neg
  have hPairingTendsto :
      Tendsto
        (fun k : ℕ ↦ pairing (method.iterate (φ k)))
        atTop
        (nhds (pairing xStar)) := by
    -- Keep the sampled iterates inside the feasible set before using the feasible-set continuity
    -- of the ambient gradient field.
    exact hPairingWithin.tendsto.comp <|
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
        (fun k : ℕ ↦ method.iterate (φ k))
        hxφ
        (Eventually.of_forall hIterateFeasible)
  have hPairingPos : 0 < pairing xStar := by
    dsimp [pairing]
    linarith
  have hEventually :
      ∀ᶠ k : ℕ in atTop,
        pairing xStar / 2 < pairing (method.iterate (φ k)) := by
    exact hPairingTendsto.eventually (Ioi_mem_nhds (by linarith [hPairingPos]))
  refine ⟨pairing xStar / 2, by linarith [hPairingPos], ?_⟩
  filter_upwards [hEventually] with k hk
  exact le_of_lt hk

/-- Helper for Chapter13 Theorem 13.2.2: once a fixed witness `dHat` has an eventually uniform
negative gradient pairing on the sampled tail, the half-radius feasible competitor
`(method.radius (φ k) / 2) • dHat` forces the sampled predicted reductions to dominate the
sampled radii linearly. This isolates the algebraic Step-2/Hessian part from the separate
gradient-continuity transport needed to produce the pairing bound. -/
theorem LinearTrustRegionMethod.sampledPredictedReduction_ge_const_of_fixedWitness
    (method : LinearTrustRegionMethod n me mi)
    (hStep2 : LinearTrustRegionMethod.HasSourceStepTwoSubproblems method)
    {dHat : Point} {φ : ℕ → ℕ} {t0 a M : ℝ}
    (hactive : ∀ k : ℕ, method.active (φ k))
    (ht0 : 0 < t0)
    (ha : 0 < a)
    (hQuadBound :
      ∀ k : ℕ,
        |dotProduct dHat
          (WithLp.toLp 2 ((method.hessianApproximation (φ k)).mulVec dHat.ofLp))| ≤ M)
    (hAbsorb : t0 * M ≤ a)
    (hPairing :
      ∀ᶠ k : ℕ in atTop,
        a ≤ -inner ℝ dHat (gradient method.problem.objective (method.iterate (φ k))))
    (hFixedFeasible :
      ∀ᶠ k : ℕ in atTop,
        t0 • dHat ∈ LinearTrustRegion.feasibleSteps method.problem (method.stageState (φ k))) :
    ∃ c : ℝ, 0 < c ∧
      ∀ᶠ k : ℕ in atTop,
        c ≤
          LinearTrustRegion.predictedReduction method.problem
            (method.stageState (φ k)) (method.stageSubproblem (φ k)) := by
  have hStep2' := (LinearTrustRegionMethod.hasSourceStepTwoSubproblems_iff method).1 hStep2
  refine ⟨a * t0 / 2, by positivity, ?_⟩
  filter_upwards [hPairing, hFixedFeasible] with k hkPair hkFeasible
  let qk : ℝ :=
    dotProduct dHat
      (WithLp.toLp 2 ((method.hessianApproximation (φ k)).mulVec dHat.ofLp))
  have hPredBase :=
    method.predictedReduction_ge_scaledWitnessModelDrop
      (φ k)
      t0
      dHat
      hkFeasible
  have hModelGradient :
      (method.stageSubproblem (φ k)).modelGradient =
        gradient method.problem.objective (method.iterate (φ k)) :=
    hStep2' (φ k) (hactive k)
  have hPredBase' :
      -t0 * inner ℝ dHat (gradient method.problem.objective (method.iterate (φ k))) -
          (1 / 2 : ℝ) * t0 ^ (2 : ℕ) * qk
        ≤
          LinearTrustRegion.predictedReduction method.problem
            (method.stageState (φ k)) (method.stageSubproblem (φ k)) := by
    simpa [qk, hModelGradient] using hPredBase
  have hAbsReplace :
      -(1 / 2 : ℝ) * t0 ^ (2 : ℕ) * |qk| ≤
        -(1 / 2 : ℝ) * t0 ^ (2 : ℕ) * qk := by
    have hqk : qk ≤ |qk| := le_abs_self qk
    nlinarith
  have hLinearAndAbs :
      a * t0 - (1 / 2 : ℝ) * t0 ^ (2 : ℕ) * |qk| ≤
        -t0 * inner ℝ dHat (gradient method.problem.objective (method.iterate (φ k))) -
          (1 / 2 : ℝ) * t0 ^ (2 : ℕ) * qk := by
    nlinarith
  have hQuadAbsorb' :
      (1 / 2 : ℝ) * t0 ^ (2 : ℕ) * |qk| ≤ (a * t0) / 2 := by
    have hQuadToM :
        (1 / 2 : ℝ) * t0 ^ (2 : ℕ) * |qk| ≤
          (1 / 2 : ℝ) * t0 ^ (2 : ℕ) * M := by
      exact mul_le_mul_of_nonneg_left (hQuadBound k) (by positivity)
    have hQuadMLe :
        (1 / 2 : ℝ) * t0 ^ (2 : ℕ) * M ≤ (a * t0) / 2 := by
      nlinarith
    exact le_trans hQuadToM hQuadMLe
  have hPredLower' :
      a * t0 - (1 / 2 : ℝ) * t0 ^ (2 : ℕ) * |qk| ≤
        LinearTrustRegion.predictedReduction method.problem
          (method.stageState (φ k)) (method.stageSubproblem (φ k)) := by
    exact le_trans hLinearAndAbs hPredBase'
  have hPredLower :
      a * t0 / 2 ≤
        LinearTrustRegion.predictedReduction method.problem
          (method.stageState (φ k)) (method.stageSubproblem (φ k)) := by
    nlinarith
  simpa [mul_comm, mul_left_comm, mul_assoc] using hPredLower

/-- Helper for Chapter13 Theorem 13.2.2: once a fixed witness `dHat` has an eventually uniform
negative gradient pairing on the sampled tail, the half-radius feasible competitor
`(method.radius (φ k) / 2) • dHat` forces the sampled predicted reductions to dominate the
sampled radii linearly. This isolates the algebraic Step-2/Hessian part from the separate
gradient-continuity transport needed to produce the pairing bound. -/
theorem LinearTrustRegionMethod.sampledPredictedReduction_ge_c_mulRadius_of_halfRadiusWitness
    (method : LinearTrustRegionMethod n me mi)
    (hStep2 : LinearTrustRegionMethod.HasSourceStepTwoSubproblems method)
    (h13210 : LinearTrustRegionMethod.HasSourceAssumption13210 method)
    {dHat : Point} {φ : ℕ → ℕ} {a : ℝ}
    (hactive : ∀ k : ℕ, method.active (φ k))
    (ha : 0 < a)
    (hRadiusZero :
      Tendsto (fun k : ℕ ↦ method.radius (φ k)) atTop (nhds 0))
    (hPairing :
      ∀ᶠ k : ℕ in atTop,
        a ≤ -inner ℝ dHat (gradient method.problem.objective (method.iterate (φ k))))
    (hHalfFeasible :
      ∀ᶠ k : ℕ in atTop,
        (method.radius (φ k) / 2) • dHat ∈
          LinearTrustRegion.feasibleSteps method.problem (method.stageState (φ k))) :
    ∃ c : ℝ, 0 < c ∧
      ∀ᶠ k : ℕ in atTop,
        c * method.radius (φ k) ≤
          LinearTrustRegion.predictedReduction method.problem
            (method.stageState (φ k)) (method.stageSubproblem (φ k)) := by
  rcases (LinearTrustRegionMethod.hasSourceAssumption13210_iff method).1 h13210 with
    ⟨B, hBnonneg, hBbound⟩
  have hStep2' := (LinearTrustRegionMethod.hasSourceStepTwoSubproblems_iff method).1 hStep2
  let M : ℝ := max 1 (B * ‖dHat‖ ^ (2 : ℕ))
  have hMPos : 0 < M := by
    dsimp [M]
    exact lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hSmallRadius :
      ∀ᶠ k : ℕ in atTop, method.radius (φ k) < a / M := by
    have hBoundPos : 0 < a / M := by
      exact div_pos ha hMPos
    -- Shrinking sampled radii will eventually make the quadratic model term absorbable into the
    -- linear witness decrease.
    exact hRadiusZero.eventually (Iio_mem_nhds hBoundPos)
  refine ⟨a / 4, by linarith, ?_⟩
  filter_upwards [hPairing, hHalfFeasible, hSmallRadius] with k hkPair hkFeasible hkSmall
  let rk : ℝ := method.radius (φ k)
  have hrkPos : 0 < rk := by
    dsimp [rk]
    change 0 < (method.stageState (φ k)).radius
    exact (method.stageState (φ k)).radius_pos
  have hrkNonneg : 0 ≤ rk := hrkPos.le
  have hPredBase :=
    method.predictedReduction_ge_scaledWitnessModelDrop
      (φ k)
      (method.radius (φ k) / 2)
      dHat
      hkFeasible
  have hModelGradient :
      (method.stageSubproblem (φ k)).modelGradient =
        gradient method.problem.objective (method.iterate (φ k)) :=
    hStep2' (φ k) (hactive k)
  have hQuadAbs :
      |dotProduct dHat
          (WithLp.toLp 2 ((method.hessianApproximation (φ k)).mulVec dHat.ofLp))|
        ≤ M := by
    have hRaw :=
      method.quadraticTerm_bound_of_hessianBound
        hBnonneg
        hBbound
        (φ k)
        dHat
    have hRaw' :
        |dotProduct dHat
            (WithLp.toLp 2 ((method.hessianApproximation (φ k)).mulVec dHat.ofLp))|
          ≤ B * ‖dHat‖ ^ (2 : ℕ) := by
      simpa using hRaw
    exact le_trans hRaw' (by
      dsimp [M]
      exact le_max_right _ _)
  have hQuadTermLe :
      (1 / 2 : ℝ) * (rk / 2) ^ (2 : ℕ) *
          |dotProduct dHat
            (WithLp.toLp 2 ((method.hessianApproximation (φ k)).mulVec dHat.ofLp))|
        ≤ (a / 8) * rk := by
    have hMkLt : M * rk < a := by
      have hMulLt : M * rk < M * (a / M) := by
        exact mul_lt_mul_of_pos_left hkSmall hMPos
      have hEq : M * (a / M) = a := by
        field_simp [hMPos.ne']
      simpa [hEq] using hMulLt
    have hQuadAbs' :
        (1 / 2 : ℝ) * (rk / 2) ^ (2 : ℕ) *
            |dotProduct dHat
              (WithLp.toLp 2 ((method.hessianApproximation (φ k)).mulVec dHat.ofLp))|
          ≤ (1 / 2 : ℝ) * (rk / 2) ^ (2 : ℕ) * M := by
      exact mul_le_mul_of_nonneg_left hQuadAbs (by positivity)
    have hQuadMLe :
        (1 / 2 : ℝ) * (rk / 2) ^ (2 : ℕ) * M ≤ (a / 8) * rk := by
      nlinarith [hrkNonneg, hMkLt]
    exact le_trans hQuadAbs' hQuadMLe
  have hLinearLower :
      (a / 2) * rk ≤
        -(method.radius (φ k) / 2) *
            inner ℝ dHat (gradient method.problem.objective (method.iterate (φ k))) := by
    have hHalfEq : method.radius (φ k) / 2 = rk / 2 := by rfl
    nlinarith [hkPair, hrkNonneg]
  -- Rewrite the Step-2 model gradient once, bound the quadratic term by the Hessian envelope,
  -- and absorb that bound into the linear witness decrease.
  have hPredBase' :
      -(rk / 2) *
          inner ℝ dHat (gradient method.problem.objective (method.iterate (φ k))) -
          (1 / 2 : ℝ) * (rk / 2) ^ (2 : ℕ) *
            dotProduct dHat
              (WithLp.toLp 2 ((method.hessianApproximation (φ k)).mulVec dHat.ofLp))
        ≤
          LinearTrustRegion.predictedReduction method.problem
            (method.stageState (φ k)) (method.stageSubproblem (φ k)) := by
    simpa [rk, hModelGradient] using hPredBase
  have hPredLower :
      (a / 4) * rk ≤
        LinearTrustRegion.predictedReduction method.problem
          (method.stageState (φ k)) (method.stageSubproblem (φ k)) := by
    have hPredLower' :
        (a / 2) * rk -
            (1 / 2 : ℝ) * (rk / 2) ^ (2 : ℕ) *
              |dotProduct dHat
                (WithLp.toLp 2 ((method.hessianApproximation (φ k)).mulVec dHat.ofLp))|
          ≤
            LinearTrustRegion.predictedReduction method.problem
              (method.stageState (φ k)) (method.stageSubproblem (φ k)) := by
      have hAbsReplace :
          -(1 / 2 : ℝ) * (rk / 2) ^ (2 : ℕ) *
              |dotProduct dHat
                (WithLp.toLp 2 ((method.hessianApproximation (φ k)).mulVec dHat.ofLp))|
            ≤
          -(1 / 2 : ℝ) * (rk / 2) ^ (2 : ℕ) *
              dotProduct dHat
                (WithLp.toLp 2 ((method.hessianApproximation (φ k)).mulVec dHat.ofLp)) := by
        have hAbsTerm :
            dotProduct dHat
              (WithLp.toLp 2 ((method.hessianApproximation (φ k)).mulVec dHat.ofLp)) ≤
              |dotProduct dHat
                (WithLp.toLp 2 ((method.hessianApproximation (φ k)).mulVec dHat.ofLp))| := by
          exact le_abs_self _
        nlinarith [hAbsTerm, hrkNonneg]
      have hLinearAndAbs :
          (a / 2) * rk -
              (1 / 2 : ℝ) * (rk / 2) ^ (2 : ℕ) *
                |dotProduct dHat
                  (WithLp.toLp 2 ((method.hessianApproximation (φ k)).mulVec dHat.ofLp))|
            ≤
          -(rk / 2) * inner ℝ dHat (gradient method.problem.objective (method.iterate (φ k))) -
              (1 / 2 : ℝ) * (rk / 2) ^ (2 : ℕ) *
                dotProduct dHat
                  (WithLp.toLp 2 ((method.hessianApproximation (φ k)).mulVec dHat.ofLp)) := by
        nlinarith [hLinearLower, hAbsReplace]
      exact le_trans hLinearAndAbs hPredBase'
    nlinarith [hPredLower', hQuadTermLe]
  simpa [rk, mul_comm, mul_left_comm, mul_assoc] using hPredLower

/-- Helper for Chapter13 Theorem 13.2.2: once the large-radius branch has already been refined
to one sampled tail `φ ∘ ψ` carrying both a uniform radius lower bound and quarter-ratio stages
frequently, the fixed strict descent witness yields a fixed positive sampled objective-drop
subsubsequence on that same tail. -/
theorem LinearTrustRegionMethod.existsPositiveObjectiveDropSubsubsequence_of_largeRadiusWitness
    (method : LinearTrustRegionMethod n me mi)
    (hObjectiveGradientContinuousOnFeasible :
      ContinuousOn (gradient method.problem.objective) method.problem.feasibleSet)
    (hStep2 : LinearTrustRegionMethod.HasSourceStepTwoSubproblems method)
    (h13210 : LinearTrustRegionMethod.HasSourceAssumption13210 method)
    {xStar dHat : Point} {φ ψ : ℕ → ℕ} {δ : ℝ}
    (hφ : StrictMono φ)
    (hψ : StrictMono ψ)
    (hactive : ∀ k : ℕ, method.active (φ k))
    (hxφ : Tendsto (fun k : ℕ ↦ method.iterate (φ k)) atTop (nhds xStar))
    (hdHatLinearized :
      dHat.ofLp ∈ method.constrainedOptimizationProblem.linearizedFeasibleDirectionSet xStar.ofLp)
    (hdHatInner : inner ℝ dHat (gradient method.problem.objective xStar) < 0)
    (hWitnessFeasible :
      ∃ τ : ℝ, 0 < τ ∧
        ∀ᶠ k : ℕ in atTop,
          ∀ t, 0 ≤ t → t ≤ min τ (method.radius (φ k)) →
            t • dHat ∈ LinearTrustRegion.feasibleSteps method.problem (method.stageState (φ k)))
    (hδ : 0 < δ)
    (hRadiusLower : ∀ j : ℕ, δ ≤ method.radius (φ (ψ j)))
    (hQuarterFreq :
      ∃ᶠ j : ℕ in atTop, (1 / 4 : ℝ) ≤ method.acceptanceRatio (φ (ψ j))) :
    ∃ c : ℝ, 0 < c ∧
      ∃ χ : ℕ → ℕ, StrictMono χ ∧
        ∀ j : ℕ,
          c ≤
            method.problem.objective (method.iterate (φ (χ j))) -
              method.problem.objective (method.iterate (φ (χ j) + 1)) := by
  let hacc : method.HasAccumulationPointAt xStar := ⟨φ, hφ, hactive, hxφ⟩
  have hcontinue : ∀ k : ℕ, ¬ method.stageStops (φ k) := by
    intro k
    exact method.not_stageStops_of_hasAccumulationPointAt hacc (φ k) (hactive k)
  have hxStarFeasible : xStar ∈ method.problem.feasibleSet :=
    method.hasAccumulationPointAt_mem_feasibleSet hacc
  have hIterateFeasible : ∀ k : ℕ, method.iterate (φ k) ∈ method.problem.feasibleSet := by
    intro k
    exact method.iterate_mem_feasibleSet (φ k) (hactive k)
  rcases
      method.sampledPairingLower_of_gradientContinuousOnFeasible
        hObjectiveGradientContinuousOnFeasible
        hxStarFeasible
        hIterateFeasible
        hxφ
        hdHatInner with
    ⟨a, ha, hPairing⟩
  rcases hWitnessFeasible with ⟨τ, hτ, hStageFeasible⟩
  let φRef : ℕ → ℕ := fun j ↦ φ (ψ j)
  have hactiveRef : ∀ j : ℕ, method.active (φRef j) := by
    intro j
    exact hactive (ψ j)
  have hPairingRef :
      ∀ᶠ j : ℕ in atTop,
        a ≤ -inner ℝ dHat (gradient method.problem.objective (method.iterate (φRef j))) := by
    exact hψ.tendsto_atTop.eventually hPairing
  rcases (LinearTrustRegionMethod.hasSourceAssumption13210_iff method).1 h13210 with
    ⟨B, hBnonneg, hBbound⟩
  let M : ℝ := max 1 (B * ‖dHat‖ ^ (2 : ℕ))
  have hMPos : 0 < M := by
    dsimp [M]
    exact lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  let t0 : ℝ := min τ (min (δ / 2) (a / M))
  have ht0Pos : 0 < t0 := by
    dsimp [t0]
    refine lt_min hτ ?_
    refine lt_min (by linarith [hδ]) ?_
    exact div_pos ha hMPos
  have hStageFeasibleRefined :
      ∀ᶠ j : ℕ in atTop,
        ∀ t, 0 ≤ t → t ≤ min τ (method.radius (φRef j)) →
          t • dHat ∈ LinearTrustRegion.feasibleSteps method.problem (method.stageState (φRef j)) := by
    exact hψ.tendsto_atTop.eventually hStageFeasible
  have ht0LeMin :
      ∀ j : ℕ, t0 ≤ min τ (method.radius (φRef j)) := by
    intro j
    refine le_min ?_ ?_
    · dsimp [t0]
      exact min_le_left _ _
    · have ht0LeHalfDelta : t0 ≤ δ / 2 := by
        dsimp [t0]
        exact le_trans (min_le_right _ _) (min_le_left _ _)
      linarith [hRadiusLower j]
  have hFixedFeasible :
      ∀ᶠ j : ℕ in atTop,
        t0 • dHat ∈ LinearTrustRegion.feasibleSteps method.problem (method.stageState (φRef j)) := by
    -- Instantiate the common sampled stage-feasibility package at the one fixed witness scale
    -- chosen from the radius-lower refinement.
    filter_upwards [hStageFeasibleRefined] with j hj
    exact hj t0 (le_of_lt ht0Pos) (ht0LeMin j)
  have hQuadBound :
      ∀ j : ℕ,
        |dotProduct dHat
          (WithLp.toLp 2 ((method.hessianApproximation (φRef j)).mulVec dHat.ofLp))| ≤ M := by
    intro j
    have hRaw :=
      method.quadraticTerm_bound_of_hessianBound
        hBnonneg
        hBbound
        (φRef j)
        dHat
    have hRaw' :
        |dotProduct dHat
            (WithLp.toLp 2 ((method.hessianApproximation (φRef j)).mulVec dHat.ofLp))|
          ≤ B * ‖dHat‖ ^ (2 : ℕ) := by
      simpa using hRaw
    exact le_trans hRaw' (by
      dsimp [M]
      exact le_max_right _ _)
  have hAbsorb : t0 * M ≤ a := by
    have ht0Le : t0 ≤ a / M := by
      dsimp [t0]
      exact le_trans (min_le_right _ _) (min_le_right _ _)
    have hMul :
        t0 * M ≤ (a / M) * M := by
      exact mul_le_mul_of_nonneg_right ht0Le hMPos.le
    have hEq : (a / M) * M = a := by
      field_simp [hMPos.ne']
    simpa [hEq] using hMul
  rcases
      method.sampledPredictedReduction_ge_const_of_fixedWitness
        hStep2
        hactiveRef
        ht0Pos
        ha
        hQuadBound
        hAbsorb
        hPairingRef
        hFixedFeasible with
    ⟨c, hc, hPredLower⟩
  -- After isolating the same-tail quarter-ratio premise, finish the large-radius branch by
  -- intersecting it with the fixed positive predicted-reduction lower bound already proved above.
  rcases
      method.existsPositiveObjectiveDropSubsubsequence_of_largeRadiusQuarterTail
        hactiveRef
        (fun j ↦ hcontinue (ψ j))
        hc
        hPredLower
        hQuarterFreq with
    ⟨c', hc', χRef, hχRef, hDrop⟩
  refine ⟨c', hc', fun j ↦ ψ (χRef j), ?_, ?_⟩
  · intro a b hab
    exact hψ (hχRef hab)
  · intro j
    simpa [φRef] using hDrop j

/-- Helper for Chapter13 Theorem 13.2.2: a strict-mono subsubsequence carrying one fixed positive
lower bound cannot converge to `0`. -/
theorem positiveLowerBoundSubsubsequence_contradicts_tendsto_zero
    {u : ℕ → ℝ}
    (huZero : Tendsto u atTop (nhds 0))
    {c : ℝ} (hc : 0 < c)
    {χ : ℕ → ℕ} (hχ : StrictMono χ)
    (hLower : ∀ j : ℕ, c ≤ u (χ j)) :
    False := by
  have huZeroRefined : Tendsto (fun j : ℕ ↦ u (χ j)) atTop (nhds 0) :=
    huZero.comp hχ.tendsto_atTop
  have hEventuallySmall : ∀ᶠ j : ℕ in atTop, u (χ j) < c := by
    -- A tail tending to `0` eventually lies below the fixed positive lower bound `c`.
    exact huZeroRefined.eventually (Iio_mem_nhds hc)
  rcases Filter.eventually_atTop.1 hEventuallySmall with ⟨N, hN⟩
  have hLowerAtN : c ≤ u (χ N) := hLower N
  have hUpperAtN : u (χ N) < c := hN N le_rfl
  linarith

/-- Helper for Chapter13 Theorem 13.2.2: under the negation of the public existential
conclusion, no accumulation point of the iterate sequence has a KKT multiplier. -/
theorem noKktAccumulationPoint_of_not_existsKKTAccumulationPoint
    (method : LinearTrustRegionMethod n me mi)
    (hNoExist :
      ¬ ∃ xStar : Point,
        method.HasAccumulationPointAt xStar ∧
          ∃ lamStar : Multiplier,
            method.constrainedOptimizationProblem.IsKKTPoint xStar.ofLp lamStar.ofLp) :
    ∀ xStar : Point,
      method.HasAccumulationPointAt xStar →
        ¬ ∃ lamStar : Multiplier,
          method.constrainedOptimizationProblem.IsKKTPoint xStar.ofLp lamStar.ofLp := by
  intro xStar hacc hLam
  exact hNoExist ⟨xStar, hacc, hLam⟩

/-- Helper for Chapter13 Theorem 13.2.2: a convergent strict-mono shifted iterate subsequence
packages directly into the canonical accumulation-point owner. -/
theorem LinearTrustRegionMethod.hasAccumulationPointAt_of_shiftedSubsequence
    (method : LinearTrustRegionMethod n me mi)
    {xStar : Point} {ψ : ℕ → ℕ}
    (hψ : StrictMono ψ)
    (hAllActive : ∀ k : ℕ, 1 ≤ k → method.active k)
    (hx :
      Tendsto (fun k : ℕ ↦ method.iterate (ψ k + 1)) atTop (nhds xStar)) :
    method.HasAccumulationPointAt xStar := by
  refine ⟨fun k : ℕ ↦ ψ k + 1, ?_, ?_, hx⟩
  · -- The shifted sampled tail stays strictly monotone because `ψ` is.
    intro a b hab
    exact Nat.succ_lt_succ (hψ hab)
  · -- Every positive shifted index is active along a run with an accumulation point.
    intro k
    exact hAllActive (ψ k + 1) (Nat.succ_le_succ (Nat.zero_le _))

/-- Helper for Chapter13 Theorem 13.2.2: one Step-4 update can at most double the current
trust-region radius. -/
theorem LinearTrustRegionMethod.radius_succ_le_two_mul_radius
    (method : LinearTrustRegionMethod n me mi)
    (k : ℕ) (hk : method.active k) (hcontinue : ¬ method.stageStops k) :
    method.radius (k + 1) ≤ 2 * method.radius k := by
  -- Normalize the Step-4 update once and inspect its three branches directly.
  rw [method.radius_succ_eq k hk hcontinue]
  change
    LinearTrustRegion.nextRadius (method.stageState k) (method.direction k)
      (method.acceptanceRatio k) ≤
      2 * (method.stageState k).radius
  rw [LinearTrustRegion.nextRadius]
  split_ifs with hLow hMid
  · have hRadNonneg : 0 ≤ (method.stageState k).radius := (method.stageState k).radius_pos.le
    nlinarith
  · have hRadNonneg : 0 ≤ (method.stageState k).radius := (method.stageState k).radius_pos.le
    nlinarith
  · exact le_rfl

/-- Helper for Chapter13 Theorem 13.2.2: if the shifted radii do not converge to `0`, then one
can extract a strict-mono shifted bad branch on which the radius stays uniformly positive and the
source quarter-ratio branch holds pointwise. -/
theorem LinearTrustRegionMethod.existsShiftedLargeRadiusQuarterRatioSubsubsequence_of_notTendstoRadiusZero
    (method : LinearTrustRegionMethod n me mi)
    (hAllActive : ∀ k : ℕ, 1 ≤ k → method.active k)
    (hNoStageStops : ∀ k : ℕ, method.active k → ¬ method.stageStops k)
    (hNot :
      ¬ Tendsto (fun k : ℕ ↦ method.radius (k + 1)) atTop (nhds 0)) :
    ∃ δ : ℝ, 0 < δ ∧
      ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
        (∀ j : ℕ, δ ≤ method.radius (ψ j + 1)) ∧
          (∀ j : ℕ, (1 / 4 : ℝ) ≤ method.acceptanceRatio (ψ j + 1)) := by
  rcases
      method.existsRadiusLowerSubsubsequence_of_notTendstoRadiusZero
        (φ := fun k : ℕ ↦ k + 1)
        hNot with
    ⟨δ, hδ, ψRad, hψRad, hRadiusLower⟩
  have hLargeQuarterFreq :
      ∃ᶠ k : ℕ in atTop,
        δ / 2 ≤ method.radius (k + 1) ∧
          (1 / 4 : ℝ) ≤ method.acceptanceRatio (k + 1) := by
    by_contra hNoLargeQuarterFreq
    have hEventuallyLow :
        ∀ᶠ k : ℕ in atTop,
          δ / 2 ≤ method.radius (k + 1) →
            method.acceptanceRatio (k + 1) < (1 / 4 : ℝ) := by
      filter_upwards [not_frequently.mp hNoLargeQuarterFreq] with k hk hRadiusHalf
      exact lt_of_not_ge fun hQuarter ↦ hk ⟨hRadiusHalf, hQuarter⟩
    rcases Filter.eventually_atTop.1 hEventuallyLow with ⟨N, hN⟩
    have hStayBelow :
        ∀ k : ℕ, N ≤ k →
          method.radius (k + 1) < δ →
            method.radius (k + 2) < δ := by
      intro k hk hSmall
      have hkActive : method.active (k + 1) :=
        hAllActive (k + 1) (Nat.succ_le_succ (Nat.zero_le k))
      have hkContinue : ¬ method.stageStops (k + 1) :=
        hNoStageStops (k + 1) hkActive
      by_cases hHalf : δ / 2 ≤ method.radius (k + 1)
      · -- Once the radius is still at least `δ / 2`, the eventual non-bad-branch hypothesis
        -- forces the halving Step-4 branch.
        have hRatioLt : method.acceptanceRatio (k + 1) < (1 / 4 : ℝ) := hN k hk hHalf
        rw [method.radius_succ_eq (k + 1) hkActive hkContinue]
        change
          LinearTrustRegion.nextRadius (method.stageState (k + 1))
            (method.direction (k + 1)) (method.acceptanceRatio (k + 1)) < δ
        rw [LinearTrustRegion.nextRadius, if_pos hRatioLt]
        have hSmallState : (method.stageState (k + 1)).radius < δ := by
          simpa [LinearTrustRegionMethod.radius] using hSmall
        nlinarith
      · -- Below `δ / 2`, the next radius cannot jump above `δ` because one Step-4 update grows
        -- the radius by at most a factor of `2`.
        have hHalfLt : method.radius (k + 1) < δ / 2 := by
          linarith
        have hNextLe :
            method.radius (k + 2) ≤ 2 * method.radius (k + 1) :=
          method.radius_succ_le_two_mul_radius (k + 1) hkActive hkContinue
        linarith
    have hNeverDrops :
        ∀ k : ℕ, N ≤ k → δ ≤ method.radius (k + 1) := by
      intro k hk
      by_contra hlt
      have hkSmall : method.radius (k + 1) < δ := lt_of_not_ge hlt
      have hEventuallyBelow :
          ∀ᶠ m : ℕ in atTop, method.radius (m + 1) < δ := by
        refine Filter.eventually_atTop.2 ⟨k, ?_⟩
        intro m hm
        have hTailBelow : ∀ t : ℕ, method.radius (k + t + 1) < δ := by
          intro t
          induction t with
          | zero =>
              simpa using hkSmall
          | succ t iht =>
              have hk' : N ≤ k + t := le_trans hk (Nat.le_add_right k t)
              have hPrev : method.radius (k + t + 1) < δ := by
                simpa [Nat.add_assoc] using iht
              have hNext := hStayBelow (k + t) hk' hPrev
              simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hNext
        have hmEq : k + (m - k) = m := Nat.add_sub_of_le hm
        simpa [Nat.add_assoc, hmEq] using hTailBelow (m - k)
      have hEventuallyBelowRad :
          ∀ᶠ j : ℕ in atTop, method.radius (ψRad j + 1) < δ := by
        exact hψRad.tendsto_atTop.eventually hEventuallyBelow
      rcases Filter.eventually_atTop.1 hEventuallyBelowRad with ⟨J, hJ⟩
      have hLowerAtJ : δ ≤ method.radius (ψRad J + 1) := hRadiusLower J
      have hUpperAtJ : method.radius (ψRad J + 1) < δ := hJ J le_rfl
      linarith
    have hEventuallyLowAll :
        ∀ᶠ k : ℕ in atTop, method.acceptanceRatio (k + 1) < (1 / 4 : ℝ) := by
      refine Filter.eventually_atTop.2 ⟨N, ?_⟩
      intro k hk
      have hRadiusHalf : δ / 2 ≤ method.radius (k + 1) := by
        have hRadiusLarge : δ ≤ method.radius (k + 1) := hNeverDrops k hk
        linarith
      exact hN k hk hRadiusHalf
    exact
      hNot
        (method.tendstoShiftedRadiusZero_of_eventuallyAcceptanceRatio_lt_quarter
          hAllActive
          hNoStageStops
          hEventuallyLowAll)
  rcases Filter.extraction_of_frequently_atTop hLargeQuarterFreq with ⟨ψ, hψ, hLargeQuarter⟩
  refine ⟨δ / 2, by linarith, ψ, hψ, ?_, ?_⟩
  · -- Keep the positive lower radius bound on the extracted bad branch.
    intro j
    exact (hLargeQuarter j).1
  · -- The same extracted bad branch also lies on the source quarter-ratio side.
    intro j
    exact (hLargeQuarter j).2

/-- The source contradiction proof for Chapter13 Theorem 13.2.2 extracts convergent
subsubsequences from arbitrary infinite bad-branch index sets, so the positive iterate tail is
assumed to lie in one compact set. -/
def HasSourceCompactIterateEnclosure
    (method : LinearTrustRegionMethod n me mi) : Prop :=
  ∃ S : Set Point, IsCompact S ∧
    ∀ k : ℕ, 1 ≤ k → method.iterate k ∈ S

/-- Unfolding `HasSourceCompactIterateEnclosure method` recovers the explicit compact enclosure
for the positive iterate tail used by the source bad-branch subsequence argument. -/
theorem hasSourceCompactIterateEnclosure_iff
    (method : LinearTrustRegionMethod n me mi) :
    HasSourceCompactIterateEnclosure method ↔
      ∃ S : Set Point, IsCompact S ∧
        ∀ k : ℕ, 1 ≤ k → method.iterate k ∈ S :=
  Iff.rfl

/-- Helper for Chapter13 Theorem 13.2.2: expanding the actual reduction minus the predicted
reduction at stage `k` rewrites the gap through the first-order Taylor remainder at
`method.iterate k` and the quadratic model term. -/
theorem LinearTrustRegionMethod.actualPredictedReductionGap_eq
    (method : LinearTrustRegionMethod n me mi) (k : ℕ)
    (hModelGradient :
      (method.stageSubproblem k).modelGradient =
        gradient method.problem.objective (method.iterate k)) :
    LinearTrustRegion.actualReduction method.problem
        (method.stageState k) (method.direction k) -
        LinearTrustRegion.predictedReduction method.problem
          (method.stageState k) (method.stageSubproblem k) =
      -(method.problem.objective (method.iterate k + method.direction k) -
          method.problem.objective (method.iterate k) -
          (fderiv ℝ method.problem.objective (method.iterate k)) (method.direction k)) +
        (1 / 2 : ℝ) *
          dotProduct (method.direction k)
            (WithLp.toLp 2
              ((method.hessianApproximation k).mulVec (method.direction k).ofLp)) := by
  have hGradientDot :
      dotProduct ((gradient method.problem.objective (method.iterate k) : Point))
          (method.direction k) =
        (fderiv ℝ method.problem.objective (method.iterate k)) (method.direction k) := by
    calc
      dotProduct ((gradient method.problem.objective (method.iterate k) : Point))
          (method.direction k)
          = inner ℝ (method.direction k) (gradient method.problem.objective (method.iterate k)) := by
              simpa using
                (EuclideanSpace.inner_eq_star_dotProduct
                  (method.direction k)
                  (gradient method.problem.objective (method.iterate k))).symm
      _ = inner ℝ (gradient method.problem.objective (method.iterate k)) (method.direction k) := by
            rw [real_inner_comm]
      _ = (fderiv ℝ method.problem.objective (method.iterate k)) (method.direction k) := by
            simpa using
              (inner_gradient_left (𝕜 := ℝ) (f := method.problem.objective)
                (x := method.iterate k) (y := method.direction k)).symm
  have hActualExpand :
      LinearTrustRegion.actualReduction method.problem
          (method.stageState k) (method.direction k) =
        method.problem.objective (method.iterate k) -
          method.problem.objective (method.iterate k + method.direction k) := by
    simp [LinearTrustRegion.actualReduction, LinearTrustRegionMethod.iterate,
      LinearTrustRegionMethod.direction]
  have hPredExpand :
      LinearTrustRegion.predictedReduction method.problem
          (method.stageState k) (method.stageSubproblem k) =
        -((fderiv ℝ method.problem.objective (method.iterate k)) (method.direction k) +
          (1 / 2 : ℝ) *
            dotProduct (method.direction k)
              (WithLp.toLp 2
                ((method.hessianApproximation k).mulVec (method.direction k).ofLp))) := by
    have hDotEq :
        dotProduct ((method.stageSubproblem k).modelGradient)
            ((method.stageSubproblem k).direction) =
          (fderiv ℝ method.problem.objective (method.iterate k)) (method.direction k) := by
      rw [hModelGradient]
      simpa [LinearTrustRegionMethod.direction] using hGradientDot
    calc
      LinearTrustRegion.predictedReduction method.problem
          (method.stageState k) (method.stageSubproblem k)
          =
            method.problem.objective (method.iterate k) -
              (method.problem.objective (method.iterate k) +
                (fderiv ℝ method.problem.objective (method.iterate k)) (method.direction k) +
                (1 / 2 : ℝ) *
                  dotProduct (method.direction k)
                    (WithLp.toLp 2
                      ((method.hessianApproximation k).mulVec (method.direction k).ofLp))) := by
                        simp [LinearTrustRegion.predictedReduction, LinearTrustRegion.model,
                          LinearTrustRegionMethod.iterate, LinearTrustRegionMethod.direction,
                          LinearTrustRegionMethod.hessianApproximation, hDotEq]
      _ = -((fderiv ℝ method.problem.objective (method.iterate k)) (method.direction k) +
            (1 / 2 : ℝ) *
              dotProduct (method.direction k)
                (WithLp.toLp 2
                  ((method.hessianApproximation k).mulVec (method.direction k).ofLp))) := by
            ring
  rw [hActualExpand, hPredExpand]
  ring

/-- Helper for Chapter13 Theorem 13.2.2: on a sampled tail whose iterates converge to a feasible
limit while the radii shrink to `0`, the actual-versus-predicted reduction gap is little-o of the
same sampled radius. -/
theorem LinearTrustRegionMethod.sampledActualPredictedLittleO_onLowRatioRefinement
    (method : LinearTrustRegionMethod n me mi)
    (hObjectiveDifferentiableAtFeasible :
      ∀ x ∈ method.problem.feasibleSet, DifferentiableAt ℝ method.problem.objective x)
    (hObjectiveGradientContinuousOnFeasible :
      ContinuousOn (gradient method.problem.objective) method.problem.feasibleSet)
    (hStep2 : LinearTrustRegionMethod.HasSourceStepTwoSubproblems method)
    (h13210 : LinearTrustRegionMethod.HasSourceAssumption13210 method)
    {xHat : Point} {φ : ℕ → ℕ}
    (hactive : ∀ k : ℕ, method.active (φ k))
    (hxφ : Tendsto (fun k : ℕ ↦ method.iterate (φ k)) atTop (nhds xHat))
    (hxHatFeasible : xHat ∈ method.problem.feasibleSet)
    (hRadiusZero :
      Tendsto (fun k : ℕ ↦ method.radius (φ k)) atTop (nhds 0)) :
    ∀ ε > 0, ∀ᶠ k : ℕ in atTop,
      |LinearTrustRegion.actualReduction method.problem
          (method.stageState (φ k)) (method.direction (φ k)) -
          LinearTrustRegion.predictedReduction method.problem
            (method.stageState (φ k)) (method.stageSubproblem (φ k))| ≤
        ε * method.radius (φ k) := by
  rcases (LinearTrustRegionMethod.hasSourceAssumption13210_iff method).1 h13210 with
    ⟨B, hBnonneg, hBbound⟩
  have hStep2' := (LinearTrustRegionMethod.hasSourceStepTwoSubproblems_iff method).1 hStep2
  let K : ℝ := max 1 (Real.sqrt (n : ℝ))
  have hKPos : 0 < K := by
    dsimp [K]
    positivity
  intro ε hε
  let δGrad : ℝ := ε / (4 * K)
  have hδGradPos : 0 < δGrad := by
    dsimp [δGrad]
    positivity
  have hGradWithin :
      ContinuousWithinAt (gradient method.problem.objective) method.problem.feasibleSet xHat :=
    hObjectiveGradientContinuousOnFeasible xHat hxHatFeasible
  rw [Metric.continuousWithinAt_iff] at hGradWithin
  rcases hGradWithin δGrad hδGradPos with ⟨ηGrad, hηGradPos, hGradClose⟩
  let Q : ℝ := B * K ^ (2 : ℕ)
  let M : ℝ := max 1 Q
  have hMPos : 0 < M := by
    dsimp [M]
    positivity
  have hIterateNear :
      ∀ᶠ k : ℕ in atTop, ‖method.iterate (φ k) - xHat‖ < ηGrad / 2 := by
    exact hxφ.eventually (Metric.ball_mem_nhds xHat (by positivity))
  have hRadiusSmall :
      ∀ᶠ k : ℕ in atTop,
        method.radius (φ k) < min (ηGrad / (2 * K)) (ε / M) := by
    have hBoundPos : 0 < min (ηGrad / (2 * K)) (ε / M) := by
      refine lt_min ?_ ?_
      · exact div_pos hηGradPos (by positivity)
      · exact div_pos hε hMPos
    exact hRadiusZero.eventually (Iio_mem_nhds hBoundPos)
  filter_upwards [hIterateNear, hRadiusSmall] with k hkIter hkRadius
  let x : Point := method.iterate (φ k)
  let d : Point := method.direction (φ k)
  let y : Point := x + d
  let rk : ℝ := method.radius (φ k)
  let qk : ℝ :=
    dotProduct d (WithLp.toLp 2 ((method.hessianApproximation (φ k)).mulVec d.ofLp))
  have hxFeasible : x ∈ method.problem.feasibleSet := by
    exact method.iterate_mem_feasibleSet (φ k) (hactive k)
  have hdStage :
      d ∈ LinearTrustRegion.feasibleSteps method.problem (method.stageState (φ k)) := by
    simpa [d] using method.direction_mem_stageFeasible (φ k)
  have hStageFeasible :=
    (mem_linearTrustRegionStageFeasible_iff method.problem (method.stageState (φ k)) d).1 hdStage
  have hyFeasible : y ∈ method.problem.feasibleSet := by
    simpa [LinearTrustRegionMethod.iterate, x, y, d] using hStageFeasible.1
  have hRadiusBound : linftyPointNorm d ≤ rk := by
    simpa [LinearTrustRegionMethod.radius, rk, d] using hStageFeasible.2
  have hrkPos : 0 < rk := by
    dsimp [rk]
    change 0 < (method.stageState (φ k)).radius
    exact (method.stageState (φ k)).radius_pos
  have hrkNonneg : 0 ≤ rk := hrkPos.le
  have hdNormLe : ‖d‖ ≤ K * rk := by
    calc
      ‖d‖ ≤ K * linftyPointNorm d := by
        simpa [K] using norm_le_maxOneSqrtDim_mul_linftyPointNorm (n := n) d
      _ ≤ K * rk := by
        exact mul_le_mul_of_nonneg_left hRadiusBound (by positivity)
  have hdSmall : ‖d‖ < ηGrad / 2 := by
    have hMulLt : K * rk < K * (ηGrad / (2 * K)) := by
      exact mul_lt_mul_of_pos_left (lt_of_lt_of_le hkRadius (min_le_left _ _)) hKPos
    have hEq : K * (ηGrad / (2 * K)) = ηGrad / 2 := by
      field_simp [hKPos.ne']
    exact lt_of_le_of_lt hdNormLe (by simpa [hEq] using hMulLt)
  have hxNear : ‖x - xHat‖ < ηGrad / 2 := by
    simpa [x] using hkIter
  have hyNear : ‖y - xHat‖ < ηGrad := by
    have hTri :
        ‖y - xHat‖ ≤ ‖d‖ + ‖x - xHat‖ := by
      have hDecomp : y - xHat = d + (x - xHat) := by
        simp [x, y, d, sub_eq_add_neg, add_assoc, add_left_comm, add_comm]
      rw [hDecomp]
      exact norm_add_le _ _
    nlinarith [hTri, hdSmall, hxNear]
  have hxInS : x ∈ method.problem.feasibleSet ∩ Metric.ball xHat ηGrad := by
    refine ⟨hxFeasible, ?_⟩
    refine Metric.mem_ball.2 ?_
    exact lt_trans hxNear (by nlinarith [hηGradPos])
  have hyInS : y ∈ method.problem.feasibleSet ∩ Metric.ball xHat ηGrad := by
    refine ⟨hyFeasible, Metric.mem_ball.2 hyNear⟩
  have hConvexS :
      Convex ℝ (method.problem.feasibleSet ∩ Metric.ball xHat ηGrad) :=
    method.problem.convex_feasibleSet.inter (convex_ball _ _)
  have hfderivEq (z : Point) :
      fderiv ℝ method.problem.objective z =
        (InnerProductSpace.toDual ℝ Point) (gradient method.problem.objective z) := by
    simp [gradient]
  have hMean :
      ‖method.problem.objective y - method.problem.objective x -
          (fderiv ℝ method.problem.objective xHat) (y - x)‖ ≤
        δGrad * ‖y - x‖ := by
    exact
      hConvexS.norm_image_sub_le_of_norm_fderiv_le'
        (f := method.problem.objective)
        (φ := fderiv ℝ method.problem.objective xHat)
        (fun z hz ↦ hObjectiveDifferentiableAtFeasible z hz.1)
        (fun z hz ↦ by
          have hzGrad :
              ‖gradient method.problem.objective z - gradient method.problem.objective xHat‖ <
                δGrad := by
            exact hGradClose (x := z) hz.1 (by simpa [Metric.mem_ball] using hz.2)
          calc
            ‖fderiv ℝ method.problem.objective z - fderiv ℝ method.problem.objective xHat‖
                =
                  ‖(InnerProductSpace.toDual ℝ Point)
                      (gradient method.problem.objective z) -
                    (InnerProductSpace.toDual ℝ Point)
                      (gradient method.problem.objective xHat)‖ := by
                        rw [hfderivEq z, hfderivEq xHat]
            _ =
                  ‖(InnerProductSpace.toDual ℝ Point)
                      (gradient method.problem.objective z -
                        gradient method.problem.objective xHat)‖ := by
                          simp
            _ = ‖gradient method.problem.objective z -
                    gradient method.problem.objective xHat‖ := by
                  simpa using
                    (InnerProductSpace.toDual ℝ Point).norm_map
                      (gradient method.problem.objective z -
                        gradient method.problem.objective xHat)
            _ ≤ δGrad := le_of_lt hzGrad)
        hxInS
        hyInS
  have hMeanAbs :
      |method.problem.objective y - method.problem.objective x -
          inner ℝ (gradient method.problem.objective xHat) (y - x)| ≤
        δGrad * ‖y - x‖ := by
    simpa [Real.norm_eq_abs,
      inner_gradient_left (𝕜 := ℝ) (f := method.problem.objective) (x := xHat) (y := y - x)]
      using hMean
  have hGradX :
      ‖gradient method.problem.objective x - gradient method.problem.objective xHat‖ <
        δGrad := by
    have hxDist : dist x xHat < ηGrad := by
      simpa [dist_eq_norm] using (lt_trans hxNear (by nlinarith [hηGradPos]))
    exact hGradClose (x := x) hxFeasible hxDist
  have hLinearDiff :
      |inner ℝ
          (gradient method.problem.objective xHat -
            gradient method.problem.objective x) (y - x)| ≤
        δGrad * ‖y - x‖ := by
    have hNorm :
        |inner ℝ
            (gradient method.problem.objective xHat -
              gradient method.problem.objective x) (y - x)| ≤
          ‖gradient method.problem.objective xHat -
              gradient method.problem.objective x‖ * ‖y - x‖ := by
      exact
        abs_real_inner_le_norm
          (gradient method.problem.objective xHat - gradient method.problem.objective x)
          (y - x)
    have hGradXLe :
        ‖gradient method.problem.objective xHat - gradient method.problem.objective x‖ ≤
          δGrad := by
      simpa [norm_sub_rev] using le_of_lt hGradX
    have hBound :
        |inner ℝ
            (gradient method.problem.objective xHat -
              gradient method.problem.objective x) (y - x)| ≤
          δGrad * ‖y - x‖ := by
      exact le_trans hNorm (mul_le_mul_of_nonneg_right hGradXLe (norm_nonneg _))
    exact hBound
  have hFirstOrderDecomp :
      method.problem.objective y - method.problem.objective x -
          inner ℝ (gradient method.problem.objective x) (y - x) =
        (method.problem.objective y - method.problem.objective x -
            inner ℝ (gradient method.problem.objective xHat) (y - x)) +
          inner ℝ
            (gradient method.problem.objective xHat -
              gradient method.problem.objective x) (y - x) := by
    rw [inner_sub_left]
    ring
  have hFirstOrderAbs :
      |method.problem.objective y - method.problem.objective x -
          inner ℝ (gradient method.problem.objective x) (y - x)| ≤
        (2 * δGrad) * ‖y - x‖ := by
    rw [hFirstOrderDecomp]
    have hAbsAdd :
        |(method.problem.objective y - method.problem.objective x -
              inner ℝ (gradient method.problem.objective xHat) (y - x)) +
            inner ℝ
              (gradient method.problem.objective xHat -
                gradient method.problem.objective x) (y - x)| ≤
          |method.problem.objective y - method.problem.objective x -
              inner ℝ (gradient method.problem.objective xHat) (y - x)| +
            |inner ℝ
              (gradient method.problem.objective xHat -
                gradient method.problem.objective x) (y - x)| :=
      abs_add_le _ _
    nlinarith [hAbsAdd, hMeanAbs, hLinearDiff]
  have hFirstOrderRadius :
      |method.problem.objective y - method.problem.objective x -
          inner ℝ (gradient method.problem.objective x) (y - x)| ≤
        (ε / 2) * rk := by
    have hEq : 2 * δGrad = ε / (2 * K) := by
      dsimp [δGrad]
      field_simp [hKPos.ne']
      norm_num
    have hMul :
        (2 * δGrad) * ‖y - x‖ ≤ (ε / 2) * rk := by
      have hDy : ‖y - x‖ = ‖d‖ := by
        simp [x, y, d]
      calc
        (2 * δGrad) * ‖y - x‖ = (ε / (2 * K)) * ‖d‖ := by rw [hDy, hEq]
        _ ≤ (ε / (2 * K)) * (K * rk) := by
          exact mul_le_mul_of_nonneg_left hdNormLe (by positivity)
        _ = (ε / 2) * rk := by
          field_simp [hKPos.ne']
    exact le_trans hFirstOrderAbs hMul
  have hFderivEqInner :
      (fderiv ℝ method.problem.objective x) d =
        inner ℝ (gradient method.problem.objective x) d := by
    simpa using
      (inner_gradient_left (𝕜 := ℝ) (f := method.problem.objective) (x := x) (y := d)).symm
  have hFirstOrderRadiusFderiv :
      |method.problem.objective y - method.problem.objective x -
          (fderiv ℝ method.problem.objective x) d| ≤
        (ε / 2) * rk := by
    have hDy : y - x = d := by
      simp [x, y, d]
    calc
      |method.problem.objective y - method.problem.objective x -
          (fderiv ℝ method.problem.objective x) d|
          =
            |method.problem.objective y - method.problem.objective x -
                inner ℝ (gradient method.problem.objective x) (y - x)| := by
                  rw [hDy, hFderivEqInner]
      _ ≤ (ε / 2) * rk := hFirstOrderRadius
  have hQuadBase : |qk| ≤ B * ‖d‖ ^ (2 : ℕ) := by
    simpa [qk] using
      method.quadraticTerm_bound_of_hessianBound hBnonneg hBbound (φ k) d
  have hQLeM : Q ≤ M := by
    dsimp [M]
    exact le_max_right _ _
  have hMrkLt : M * rk < ε := by
    have hMulLt : M * rk < M * (ε / M) := by
      exact mul_lt_mul_of_pos_left (lt_of_lt_of_le hkRadius (min_le_right _ _)) hMPos
    have hEq : M * (ε / M) = ε := by
      field_simp [hMPos.ne']
    simpa [hEq] using hMulLt
  have hQuadAbs :
      |(1 / 2 : ℝ) * qk| ≤ (ε / 2) * rk := by
    have hNormSq : ‖d‖ ^ (2 : ℕ) ≤ (K * rk) ^ (2 : ℕ) := by
      nlinarith [hdNormLe, norm_nonneg d]
    have hQuadLe :
        (1 / 2 : ℝ) * |qk| ≤ (1 / 2 : ℝ) * B * (K * rk) ^ (2 : ℕ) := by
      nlinarith [hQuadBase, hBnonneg, hNormSq]
    have hQuadRadius :
        (1 / 2 : ℝ) * B * (K * rk) ^ (2 : ℕ) ≤ (ε / 2) * rk := by
      have hQrkLe : Q * rk ≤ ε := by
        exact le_trans (mul_le_mul_of_nonneg_right hQLeM hrkNonneg) (le_of_lt hMrkLt)
      have hScaled :
          (Q * rk) * (rk / 2) ≤ ε * (rk / 2) := by
        exact mul_le_mul_of_nonneg_right hQrkLe (by positivity)
      calc
        (1 / 2 : ℝ) * B * (K * rk) ^ (2 : ℕ) = (Q * rk) * (rk / 2) := by
          dsimp [Q]
          ring
        _ ≤ ε * (rk / 2) := hScaled
        _ = (ε / 2) * rk := by ring
    rw [abs_mul, abs_of_nonneg (by positivity)]
    exact le_trans hQuadLe hQuadRadius
  have hModelGradient :
      (method.stageSubproblem (φ k)).modelGradient =
        gradient method.problem.objective x := by
    simpa [x] using hStep2' (φ k) (hactive k)
  have hGapEq :
      LinearTrustRegion.actualReduction method.problem
          (method.stageState (φ k)) (method.direction (φ k)) -
          LinearTrustRegion.predictedReduction method.problem
            (method.stageState (φ k)) (method.stageSubproblem (φ k)) =
        -(method.problem.objective y - method.problem.objective x -
            (fderiv ℝ method.problem.objective x) d) +
          (1 / 2 : ℝ) * qk := by
    simpa [x, y, d, qk] using
      method.actualPredictedReductionGap_eq (φ k) hModelGradient
  calc
    |LinearTrustRegion.actualReduction method.problem
        (method.stageState (φ k)) (method.direction (φ k)) -
        LinearTrustRegion.predictedReduction method.problem
          (method.stageState (φ k)) (method.stageSubproblem (φ k))|
        ≤
            |method.problem.objective y - method.problem.objective x -
              (fderiv ℝ method.problem.objective x) d| +
            |(1 / 2 : ℝ) * qk| := by
              rw [hGapEq]
              calc
                |-(method.problem.objective y - method.problem.objective x -
                    (fderiv ℝ method.problem.objective x) d) + (1 / 2 : ℝ) * qk|
                    ≤
                      |-(method.problem.objective y - method.problem.objective x -
                          (fderiv ℝ method.problem.objective x) d)| +
                        |(1 / 2 : ℝ) * qk| := by
                          exact abs_add_le _ _
                _ =
                      |method.problem.objective y - method.problem.objective x -
                          (fderiv ℝ method.problem.objective x) d| +
                        |(1 / 2 : ℝ) * qk| := by
                          rw [abs_neg, abs_sub_comm]
    _ ≤ (ε / 2) * rk + (ε / 2) * rk := by
          nlinarith [hFirstOrderRadiusFderiv, hQuadAbs]
    _ = ε * method.radius (φ k) := by
          dsimp [rk]
          ring_nf

/-- Helper for Chapter13 Theorem 13.2.2: if the shifted radii do not converge to `0`, then the
source large-radius bad branch has a compactly convergent shifted refinement whose fixed
strict-descent witness contradicts the shifted objective-drop limit. -/
theorem LinearTrustRegionMethod.shiftedLargeRadiusBranch_contradicts_noKktAccumulation
    (method : LinearTrustRegionMethod n me mi)
    (hNoExist :
      ¬ ∃ xStar : Point,
        method.HasAccumulationPointAt xStar ∧
          ∃ lamStar : Multiplier,
            method.constrainedOptimizationProblem.IsKKTPoint xStar.ofLp lamStar.ofLp)
    (hObjectiveDifferentiableAtFeasible :
      ∀ x ∈ method.problem.feasibleSet, DifferentiableAt ℝ method.problem.objective x)
    (hObjectiveGradientContinuousOnFeasible :
      ContinuousOn (gradient method.problem.objective) method.problem.feasibleSet)
    (hStep2 : LinearTrustRegionMethod.HasSourceStepTwoSubproblems method)
    (h13210 : LinearTrustRegionMethod.HasSourceAssumption13210 method)
    (hCompactIterates : HasSourceCompactIterateEnclosure method)
    (hAllActive : ∀ k : ℕ, 1 ≤ k → method.active k)
    (hNoStageStops : ∀ k : ℕ, method.active k → ¬ method.stageStops k)
    (hDropZero :
      Tendsto
        (fun k : ℕ ↦
          method.problem.objective (method.iterate (k + 1)) -
            method.problem.objective (method.iterate (k + 2)))
        atTop
        (nhds 0))
    (hNotRadiusZero :
      ¬ Tendsto (fun k : ℕ ↦ method.radius (k + 1)) atTop (nhds 0)) :
    False := by
  classical
  rcases hCompactIterates with ⟨S, hCompact, hMem⟩
  rcases
      method.existsShiftedLargeRadiusQuarterRatioSubsubsequence_of_notTendstoRadiusZero
        hAllActive
        hNoStageStops
        hNotRadiusZero with
    ⟨δ, hδ, ψ, hψ, hRadiusLower, hQuarter⟩
  have hMemShift : ∀ j : ℕ, method.iterate (ψ j + 1) ∈ S := by
    intro j
    exact hMem (ψ j + 1) (Nat.succ_le_succ (Nat.zero_le _))
  rcases method.existsConvergentShiftedIterateSubsequence_inCompact hCompact hMemShift with
    ⟨xStar, _hxStarS, χ, hχ, hxχ⟩
  let ψRef : ℕ → ℕ := fun j ↦ ψ (χ j)
  have hψRef : StrictMono ψRef := hψ.comp hχ
  let φ : ℕ → ℕ := fun j ↦ ψRef j + 1
  have hφ : StrictMono φ := by
    intro a b hab
    exact Nat.succ_lt_succ (hψRef hab)
  have hactiveφ : ∀ j : ℕ, method.active (φ j) := by
    intro j
    exact hAllActive (φ j) (Nat.succ_le_succ (Nat.zero_le _))
  have haccStar : method.HasAccumulationPointAt xStar :=
    method.hasAccumulationPointAt_of_shiftedSubsequence hψRef hAllActive hxχ
  have hxStarFeasible : xStar ∈ method.problem.feasibleSet :=
    method.hasAccumulationPointAt_mem_feasibleSet haccStar
  have hNoKktStar :
      ¬ ∃ lamStar : Multiplier,
        method.constrainedOptimizationProblem.IsKKTPoint xStar.ofLp lamStar.ofLp :=
    noKktAccumulationPoint_of_not_existsKKTAccumulationPoint method hNoExist xStar haccStar
  rcases
      method.existsNormalizedStrictDescentDirection_of_noKkt
        xStar
        (hObjectiveDifferentiableAtFeasible xStar hxStarFeasible)
        hxStarFeasible
        hNoKktStar with
    ⟨dHat, hdHatNorm, hdHatLinearized, hdHatInner⟩
  rcases
      method.eventuallyStageFeasibleSmul_ofCommonInactiveMargin
        hxStarFeasible
        hactiveφ
        hxχ
        hdHatNorm
        hdHatLinearized with
    ⟨τ, hτ, hStageFeasible⟩
  have hDropZeroφ :
      Tendsto
        (fun j : ℕ ↦
          method.problem.objective (method.iterate (φ j)) -
            method.problem.objective (method.iterate (φ j + 1)))
        atTop
        (nhds 0) := by
    convert hDropZero.comp hψRef.tendsto_atTop using 1
    funext j
    simp [φ, ψRef, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]
  have hRadiusLowerφ : ∀ j : ℕ, δ ≤ method.radius (φ j) := by
    intro j
    simpa [φ, ψRef] using hRadiusLower (χ j)
  have hQuarterEventually :
      ∀ᶠ j : ℕ in atTop, (1 / 4 : ℝ) ≤ method.acceptanceRatio (φ j) :=
    Eventually.of_forall fun j ↦ by
      simpa [φ, ψRef] using hQuarter (χ j)
  rcases
      method.existsPositiveObjectiveDropSubsubsequence_of_largeRadiusWitness
        hObjectiveGradientContinuousOnFeasible
        hStep2
        h13210
        hφ
        (fun a b hab ↦ hab)
        hactiveφ
        hxχ
        hdHatLinearized
        hdHatInner
        ⟨τ, hτ, hStageFeasible⟩
        hδ
        hRadiusLowerφ
        hQuarterEventually.frequently with
    ⟨c, hc, χRef, hχRef, hDropLower⟩
  exact
    positiveLowerBoundSubsubsequence_contradicts_tendsto_zero
      hDropZeroφ
      hc
      hχRef
      hDropLower

/-- Helper for Chapter13 Theorem 13.2.2: on the sampled large-radius branch, once a strict-mono
refinement `φ ∘ ψ` already carries both the radius lower bound and quarter-ratio stages
frequently, the fixed strict descent witness yields a positive sampled objective-drop
subsubsequence, contradicting the sampled objective-drop limit. -/
theorem LinearTrustRegionMethod.sampledLargeRadiusTail_contradicts_strictDescentWitness
    (method : LinearTrustRegionMethod n me mi)
    (hObjectiveGradientContinuousOnFeasible :
      ContinuousOn (gradient method.problem.objective) method.problem.feasibleSet)
    (hStep2 : LinearTrustRegionMethod.HasSourceStepTwoSubproblems method)
    (h13210 : LinearTrustRegionMethod.HasSourceAssumption13210 method)
    {xStar dHat : Point} {φ ψ : ℕ → ℕ} {δ : ℝ}
    (hφ : StrictMono φ)
    (hψ : StrictMono ψ)
    (hactive : ∀ k : ℕ, method.active (φ k))
    (hxφ : Tendsto (fun k : ℕ ↦ method.iterate (φ k)) atTop (nhds xStar))
    (hdHatLinearized :
      dHat.ofLp ∈ method.constrainedOptimizationProblem.linearizedFeasibleDirectionSet xStar.ofLp)
    (hdHatInner : inner ℝ dHat (gradient method.problem.objective xStar) < 0)
    (hDropZeroSampled :
      Tendsto
        (fun k : ℕ ↦
          method.problem.objective (method.iterate (φ k)) -
            method.problem.objective (method.iterate (φ k + 1)))
        atTop
        (nhds 0))
    (hδ : 0 < δ)
    (hRadiusLower : ∀ j : ℕ, δ ≤ method.radius (φ (ψ j)))
    (hQuarterFreq :
      ∃ᶠ j : ℕ in atTop, (1 / 4 : ℝ) ≤ method.acceptanceRatio (φ (ψ j)))
    (hWitnessFeasible :
      ∃ τ : ℝ, 0 < τ ∧
        ∀ᶠ k : ℕ in atTop,
          ∀ t, 0 ≤ t → t ≤ min τ (method.radius (φ k)) →
            t • dHat ∈ LinearTrustRegion.feasibleSteps method.problem (method.stageState (φ k))) :
    False := by
  rcases
      method.existsPositiveObjectiveDropSubsubsequence_of_largeRadiusWitness
      hObjectiveGradientContinuousOnFeasible
      hStep2
      h13210
      hφ
      hψ
      hactive
      hxφ
      hdHatLinearized
      hdHatInner
      hWitnessFeasible
      hδ
      hRadiusLower
      hQuarterFreq with
    ⟨c, hc, χ, hχ, hDropLower⟩
  -- Reindex the sampled objective-drop limit along the positive-drop subsubsequence and compare
  -- it with the fixed lower bound `c`.
  exact
    positiveLowerBoundSubsubsequence_contradicts_tendsto_zero
      hDropZeroSampled
      hc
      hχ
      hDropLower

/-- Helper for Chapter13 Theorem 13.2.2: on the sampled radius-zero branch, the remaining work is
to turn the half-radius feasible witness into a sampled actual-versus-predicted comparison that
forces a positive sampled acceptance-ratio tail, contradicting repeated radius contractions. -/
theorem LinearTrustRegionMethod.shiftedLowRatioBranch_contradicts_noKktAccumulation
    (method : LinearTrustRegionMethod n me mi)
    (hNoExist :
      ¬ ∃ xStar : Point,
        method.HasAccumulationPointAt xStar ∧
          ∃ lamStar : Multiplier,
            method.constrainedOptimizationProblem.IsKKTPoint xStar.ofLp lamStar.ofLp)
    (hObjectiveDifferentiableAtFeasible :
      ∀ x ∈ method.problem.feasibleSet, DifferentiableAt ℝ method.problem.objective x)
    (hObjectiveGradientContinuousOnFeasible :
      ContinuousOn (gradient method.problem.objective) method.problem.feasibleSet)
    (hStep2 : LinearTrustRegionMethod.HasSourceStepTwoSubproblems method)
    (h13210 : LinearTrustRegionMethod.HasSourceAssumption13210 method)
    (hCompactIterates : HasSourceCompactIterateEnclosure method)
    (hAllActive : ∀ k : ℕ, 1 ≤ k → method.active k)
    (hNoStageStops : ∀ k : ℕ, method.active k → ¬ method.stageStops k)
    (hRadiusZero :
      Tendsto (fun k : ℕ ↦ method.radius (k + 1)) atTop (nhds 0)) :
    False := by
  classical
  rcases hCompactIterates with ⟨S, hCompact, hMem⟩
  rcases
      method.existsShiftedLowRatioSubsubsequence_of_tendstoRadiusZero
        hAllActive
        hNoStageStops
        hRadiusZero with
    ⟨ψ, hψ, hLowRatio⟩
  have hMemShift : ∀ j : ℕ, method.iterate (ψ j + 1) ∈ S := by
    intro j
    exact hMem (ψ j + 1) (Nat.succ_le_succ (Nat.zero_le _))
  rcases method.existsConvergentShiftedIterateSubsequence_inCompact hCompact hMemShift with
    ⟨xHat, _hxHatS, χ, hχ, hxχ⟩
  let ψRef : ℕ → ℕ := fun j ↦ ψ (χ j)
  have hψRef : StrictMono ψRef := hψ.comp hχ
  let φ : ℕ → ℕ := fun j ↦ ψRef j + 1
  have hactiveφ : ∀ j : ℕ, method.active (φ j) := by
    intro j
    exact hAllActive (φ j) (Nat.succ_le_succ (Nat.zero_le _))
  have haccHat : method.HasAccumulationPointAt xHat :=
    method.hasAccumulationPointAt_of_shiftedSubsequence hψRef hAllActive hxχ
  have hxHatFeasible : xHat ∈ method.problem.feasibleSet :=
    method.hasAccumulationPointAt_mem_feasibleSet haccHat
  have hNoKktHat :
      ¬ ∃ lamStar : Multiplier,
        method.constrainedOptimizationProblem.IsKKTPoint xHat.ofLp lamStar.ofLp :=
    noKktAccumulationPoint_of_not_existsKKTAccumulationPoint method hNoExist xHat haccHat
  rcases
      method.existsNormalizedStrictDescentDirection_of_noKkt
        xHat
        (hObjectiveDifferentiableAtFeasible xHat hxHatFeasible)
        hxHatFeasible
        hNoKktHat with
    ⟨dHat, hdHatNorm, hdHatLinearized, hdHatInner⟩
  rcases
      method.eventuallyStageFeasibleSmul_ofCommonInactiveMargin
        hxHatFeasible
        hactiveφ
        hxχ
        hdHatNorm
        hdHatLinearized with
    ⟨τ, hτ, hStageFeasible⟩
  have hRadiusZeroφ :
      Tendsto (fun j : ℕ ↦ method.radius (φ j)) atTop (nhds 0) := by
    convert hRadiusZero.comp hψRef.tendsto_atTop using 1
    funext j
    simp [φ, ψRef]
  have hHalfFeasible :
      ∀ᶠ j : ℕ in atTop,
        (method.radius (φ j) / 2) • dHat ∈
          LinearTrustRegion.feasibleSteps method.problem (method.stageState (φ j)) :=
    method.eventuallyStageFeasible_halfRadiusWitness_of_tendstoRadiusZero
      hτ
      hRadiusZeroφ
      hStageFeasible
  have hIterateFeasibleφ : ∀ j : ℕ, method.iterate (φ j) ∈ method.problem.feasibleSet := by
    intro j
    exact method.iterate_mem_feasibleSet (φ j) (hactiveφ j)
  rcases
      method.sampledPairingLower_of_gradientContinuousOnFeasible
        hObjectiveGradientContinuousOnFeasible
        hxHatFeasible
        hIterateFeasibleφ
        hxχ
        hdHatInner with
    ⟨a, ha, hPairing⟩
  rcases
      method.sampledPredictedReduction_ge_c_mulRadius_of_halfRadiusWitness
        hStep2
        h13210
        hactiveφ
        ha
        hRadiusZeroφ
        hPairing
        hHalfFeasible with
    ⟨c, hc, hPredLower⟩
  have hError :
      ∀ ε > 0, ∀ᶠ j : ℕ in atTop,
        |LinearTrustRegion.actualReduction method.problem
            (method.stageState (φ j)) (method.direction (φ j)) -
            LinearTrustRegion.predictedReduction method.problem
              (method.stageState (φ j)) (method.stageSubproblem (φ j))| ≤
          ε * method.radius (φ j) :=
    method.sampledActualPredictedLittleO_onLowRatioRefinement
      hObjectiveDifferentiableAtFeasible
      hObjectiveGradientContinuousOnFeasible
      hStep2
      h13210
      hactiveφ
      hxχ
      hxHatFeasible
      hRadiusZeroφ
  exact
    method.lowRatioRefinement_contradicts_predictedLowerLittleOError
      (φ := φ)
      (ψ := id)
      hc
      (fun a b hab ↦ hab)
      (fun j ↦ by
        simpa [φ, ψRef] using hLowRatio (χ j))
      hPredLower
      (by
        intro ε hε
        simpa using hError ε hε)

#print axioms standardConstraint
#print axioms toStandardConstrainedOptimizationProblem

/-- Internal companion for Chapter13 Theorem 13.2.2 that keeps the explicit ambient
feasible-set `C¹` package and the Step-2 gradient bridge needed by the current proof-facing helper
API. -/
theorem existsKKTAccumulationPoint_of_sourceStepTwo
    (method : LinearTrustRegionMethod n me mi)
    (hObjectiveC1 : ContDiffOn ℝ 1 method.problem.objective method.problem.feasibleSet)
    (hObjectiveDifferentiableAtFeasible :
      ∀ x ∈ method.problem.feasibleSet, DifferentiableAt ℝ method.problem.objective x)
    (hObjectiveGradientContinuousOnFeasible :
      ContinuousOn (gradient method.problem.objective) method.problem.feasibleSet)
    (hStep2 : LinearTrustRegionMethod.HasSourceStepTwoSubproblems method)
    (h13210 : LinearTrustRegionMethod.HasSourceAssumption13210 method)
    (hCompactIterates : HasSourceCompactIterateEnclosure method)
    (hAccum : method.HasAccumulationPoint) :
    ∃ xStar : Point,
      method.HasAccumulationPointAt xStar ∧
      ∃ lamStar : Multiplier,
        method.constrainedOptimizationProblem.IsKKTPoint xStar.ofLp lamStar.ofLp := by
  classical
  by_contra hNoExist
  have hNoExist' :
      ¬ ∃ xStar : Point,
        method.HasAccumulationPointAt xStar ∧
          ∃ lamStar : Multiplier,
            method.constrainedOptimizationProblem.IsKKTPoint xStar.ofLp lamStar.ofLp := hNoExist
  rcases hAccum with ⟨xStar, hacc⟩
  have hAllActive :
      ∀ k : ℕ, 1 ≤ k → method.active k :=
    method.active_of_hasAccumulationPointAt hacc
  have hNoStageStops :
      ∀ k : ℕ, method.active k → ¬ method.stageStops k :=
    method.not_stageStops_of_hasAccumulationPointAt hacc
  have hDropZero :
      Tendsto
        (fun k : ℕ ↦
          method.problem.objective (method.iterate (k + 1)) -
            method.problem.objective (method.iterate (k + 2)))
        atTop
        (nhds 0) :=
    method.objectiveDrop_tendsto_zero_of_hasAccumulationPointAt hObjectiveC1 hacc
  by_cases hRadiusZero :
      Tendsto (fun k : ℕ ↦ method.radius (k + 1)) atTop (nhds 0)
  · exact
      method.shiftedLowRatioBranch_contradicts_noKktAccumulation
        hNoExist'
        hObjectiveDifferentiableAtFeasible
        hObjectiveGradientContinuousOnFeasible
        hStep2
        h13210
        hCompactIterates
        hAllActive
        hNoStageStops
        hRadiusZero
  · exact
      method.shiftedLargeRadiusBranch_contradicts_noKktAccumulation
        hNoExist'
        hObjectiveDifferentiableAtFeasible
        hObjectiveGradientContinuousOnFeasible
        hStep2
        h13210
        hCompactIterates
        hAllActive
        hNoStageStops
        hDropZero
        hRadiusZero

/-- The source phrase "`method.problem.objective` is continuously differentiable on the feasible
set" for Chapter13 Theorem 13.2.2, packaged as the relative `ContDiffOn` hypothesis together with
the ambient differentiability and gradient continuity on feasible points needed by the current
proof-facing Chapter 13 API. -/
def HasSourceObjectiveC1OnFeasible
    (method : LinearTrustRegionMethod n me mi) : Prop :=
  ContDiffOn ℝ 1 method.problem.objective method.problem.feasibleSet ∧
    (∀ x ∈ method.problem.feasibleSet, DifferentiableAt ℝ method.problem.objective x) ∧
      ContinuousOn (gradient method.problem.objective) method.problem.feasibleSet

/-- Unfolding `HasSourceObjectiveC1OnFeasible method` recovers the explicit ambient smoothness
package used by the internal companion theorem. -/
theorem hasSourceObjectiveC1OnFeasible_iff
    (method : LinearTrustRegionMethod n me mi) :
    HasSourceObjectiveC1OnFeasible method ↔
      ContDiffOn ℝ 1 method.problem.objective method.problem.feasibleSet ∧
        (∀ x ∈ method.problem.feasibleSet, DifferentiableAt ℝ method.problem.objective x) ∧
          ContinuousOn (gradient method.problem.objective) method.problem.feasibleSet :=
  Iff.rfl

/-- Chapter13 Theorem 13.2.2: assume `method.problem.objective` is continuously differentiable on
the feasible set of the original linearly constrained problem, represented by the source-level
hypothesis `LinearTrustRegionMethod.HasSourceObjectiveC1OnFeasible method`. Assume also that the
source condition `(13.2.10)` holds, and that the positive iterate tail lies in a compact set so
the bad-branch subsequences used in `(13.2.12) → (13.2.13)` and `(13.2.21) → (13.2.22)` have
convergent subsubsequences. Keep the current Algorithm 13.2.1 Step-2 source condition explicit so
the `LinearTrustRegionMethod` data really represents a run of the source algorithm rather than an
arbitrary trust-region method record. If the iterate sequence `{x_k}` generated by Algorithm
13.2.1 has at least one accumulation point, then one accumulation point of the sequence is a KKT
point of the original linearly constrained optimization problem, formalized by the canonical
Chapter 8 predicate on
`method.problem.toConstrainedOptimizationProblem`. -/
theorem existsKKTAccumulationPoint
    (method : LinearTrustRegionMethod n me mi)
    (hObjectiveC1 : HasSourceObjectiveC1OnFeasible method)
    (hStep2 : LinearTrustRegionMethod.HasSourceStepTwoSubproblems method)
    (h13210 : LinearTrustRegionMethod.HasSourceAssumption13210 method)
    (hCompactIterates : HasSourceCompactIterateEnclosure method)
    (hAccum : method.HasAccumulationPoint) :
    ∃ xStar : Point,
      method.HasAccumulationPointAt xStar ∧
      ∃ lamStar : Multiplier,
        method.constrainedOptimizationProblem.IsKKTPoint xStar.ofLp lamStar.ofLp := by
  rcases (hasSourceObjectiveC1OnFeasible_iff method).1 hObjectiveC1 with
    ⟨hObjectiveC1', hObjectiveDifferentiableAtFeasible, hObjectiveGradientContinuousOnFeasible⟩
  -- The public theorem is a thin source-facing wrapper around the proof-facing companion theorem
  -- with the explicit feasible-set smoothness package unpacked once.
  exact
    existsKKTAccumulationPoint_of_sourceStepTwo
      method
      hObjectiveC1'
      hObjectiveDifferentiableAtFeasible
      hObjectiveGradientContinuousOnFeasible
      hStep2
      h13210
      hCompactIterates
      hAccum

end
