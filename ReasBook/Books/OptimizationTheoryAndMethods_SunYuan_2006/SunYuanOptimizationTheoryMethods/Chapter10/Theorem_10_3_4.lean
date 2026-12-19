/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter10.Theorem_10_3_4.RunSemantics

noncomputable section

open Filter

section

-- Domain sampling:
-- * `InteriorPointPenaltyProblem` in `Definition_10_3_extra_1` is the Chapter 10 core owner for
--   the feasible-set, strict-feasible-set, barrier-sum, and penalty-function surfaces.
-- * `InteriorPointPenaltyFunctionMethod` in `Algorithm_10_3_3` is the source-facing owner for
--   Algorithm 10.3.3 itself, already extending that penalty-problem owner.
-- * `IsMinOn`, `Tendsto`, and `nhds` are the canonical mathlib minimizer/asymptotic surfaces for
--   the theorem-level consequences below.
-- This file therefore stays at the theorem layer: it adds only theorem-specific derived API to
-- the existing method owner and states Theorem 10.3.4 directly in terms of that owner.

variable {Point : Type*} {ι : Type*} [Fintype ι]

namespace InteriorPointPenaltyFunctionMethod

/-- Auxiliary run owner for the asymptotic helper lemmas of Chapter10 Theorem 10.3.4. Besides
the raw Algorithm 10.3.3 data, the source proof uses the fact that each active next iterate lies
in `int(X)`. Since the current `InteriorPointPenaltyFunctionMethod` owner does not store that
generated-sequence consequence explicitly, this theorem-specific run owner packages exactly that
context for Theorem 10.3.4. -/
structure Theorem1034Run (Point : Type*) (ι : Type*) [Fintype ι]
    extends _root_.InteriorPointPenaltyFunctionMethod Point ι where
  iterate_succ_mem_strictFeasibleSet (k : ℕ) (_ : 1 ≤ k) (_ : active k) :
    iterate (k + 1) ∈ toInteriorPointPenaltyProblem.strictFeasibleSet

/-- Smart constructor for the theorem-specific run owner used by the asymptotic clauses of
Chapter10 Theorem 10.3.4. -/
def toTheorem1034Run
    (method : InteriorPointPenaltyFunctionMethod Point ι)
    (hIterateSuccMemStrictFeasibleSet :
      ∀ k : ℕ, 1 ≤ k → method.active k →
        method.iterate (k + 1) ∈ method.toInteriorPointPenaltyProblem.strictFeasibleSet) :
    Theorem1034Run Point ι where
  toInteriorPointPenaltyFunctionMethod := method
  iterate_succ_mem_strictFeasibleSet := hIterateSuccMemStrictFeasibleSet

/-- Forgetting the extra proof-side data of the auxiliary Chapter 10 run semantics gives the
chapter's mixed-constraint standard penalty problem on the same Euclidean decision space. -/
private def Theorem1034Run.toStandardPenaltyProblem
    {n m : ℕ}
    (method : Theorem1034Run (EuclideanSpace ℝ (Fin n)) (Fin m)) :
    StandardPenaltyProblem n m :=
  method.toInteriorPointPenaltyProblem.toStandardPenaltyProblem

/-- Feasibility in `method.toStandardPenaltyProblem` is exactly feasibility in the inherited
interior-point penalty problem. -/
private theorem Theorem1034Run.mem_toStandardPenaltyProblem_iff
    {n m : ℕ}
    (method : Theorem1034Run (EuclideanSpace ℝ (Fin n)) (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) :
    x ∈ method.toStandardPenaltyProblem ↔
      x ∈ method.toInteriorPointPenaltyProblem := by
  simpa [Theorem1034Run.toStandardPenaltyProblem] using
    method.toInteriorPointPenaltyProblem.mem_toStandardPenaltyProblem_iff x

/-- In the auxiliary Chapter 10 run-semantics owner, every active next iterate is feasible
because Step 2 places it in the strict feasible region `int(X)`. -/
private theorem Theorem1034Run.iterate_succ_mem_feasibleSet
    (method : Theorem1034Run Point ι) {k : ℕ} (hk : 1 ≤ k)
    (hactive : method.active k) :
    method.iterate (k + 1) ∈ method.toInteriorPointPenaltyProblem.feasibleSet :=
  method.toInteriorPointPenaltyProblem.strictFeasibleSet_subset_feasibleSet
    (method.iterate_succ_mem_strictFeasibleSet k hk hactive)

/-- Auxiliary same-file regularity package for Chapter10 Theorem 10.3.4: the source
accumulation-point argument passes limits through the constraint and objective data. Since these
continuity assumptions are not stored on the bare method owner, this helper packages exactly that
regularity for the theorem-specific accumulation-point run owner. -/
structure AccumulationPointHypotheses
    {n m : ℕ}
    (method : InteriorPointPenaltyFunctionMethod
      (EuclideanSpace ℝ (Fin n)) (Fin m)) : Prop where
  constraintContinuous : ∀ i : Fin m, Continuous (method.constraint i)
  objectiveContinuous : Continuous method.objective

/-- Smart constructor for the auxiliary Section 10.3 accumulation-point regularity helper used in
Chapter10 Theorem 10.3.4. -/
def accumulationPointHypothesesOfContinuous
    {n m : ℕ}
    (method : InteriorPointPenaltyFunctionMethod
      (EuclideanSpace ℝ (Fin n)) (Fin m))
    (hConstraintContinuous : ∀ i : Fin m, Continuous (method.constraint i))
    (hObjectiveContinuous : Continuous method.objective) :
    AccumulationPointHypotheses method where
  constraintContinuous := hConstraintContinuous
  objectiveContinuous := hObjectiveContinuous

/-- The auxiliary Section 10.3 regularity package yields continuity of each constraint at every
point, including any accumulation point considered in Chapter10 Theorem 10.3.4. -/
theorem AccumulationPointHypotheses.constraintContinuousAt
    {n m : ℕ}
    {method : InteriorPointPenaltyFunctionMethod
      (EuclideanSpace ℝ (Fin n)) (Fin m)}
    (hSource : method.AccumulationPointHypotheses)
    (i : Fin m) (x : EuclideanSpace ℝ (Fin n)) :
    ContinuousAt (method.constraint i) x :=
  (hSource.constraintContinuous i).continuousAt

/-- The auxiliary Section 10.3 regularity package yields continuity of the objective at every
point, including any accumulation point considered in Chapter10 Theorem 10.3.4. -/
theorem AccumulationPointHypotheses.objectiveContinuousAt
    {n m : ℕ}
    {method : InteriorPointPenaltyFunctionMethod
      (EuclideanSpace ℝ (Fin n)) (Fin m)}
    (hSource : method.AccumulationPointHypotheses)
    (x : EuclideanSpace ℝ (Fin n)) :
  ContinuousAt method.objective x :=
  hSource.objectiveContinuous.continuousAt

/-- Auxiliary Euclidean run owner for the accumulation-point helper lemmas of
Chapter10 Theorem 10.3.4. In addition to the generated-sequence context bundled in
`Theorem1034Run`, it records the continuity hypotheses used in the source accumulation-point
argument. -/
structure Theorem1034AccumulationRun (n m : ℕ)
    extends Theorem1034Run (EuclideanSpace ℝ (Fin n)) (Fin m) where
  accumulationPointHypotheses :
    toTheorem1034Run.toInteriorPointPenaltyFunctionMethod.AccumulationPointHypotheses

/-- Smart constructor for the Euclidean theorem-specific run owner used in
Chapter10 Theorem 10.3.4 (4). -/
def toTheorem1034AccumulationRun
    {n m : ℕ}
    (method : Theorem1034Run (EuclideanSpace ℝ (Fin n)) (Fin m))
    (hSource :
      method.toInteriorPointPenaltyFunctionMethod.AccumulationPointHypotheses) :
    Theorem1034AccumulationRun n m where
  toTheorem1034Run := method
  accumulationPointHypotheses := hSource

/-- Forgetting only the theorem-specific accumulation-point regularity data recovers the same
mixed-constraint penalty problem used in Chapter10 Theorem 10.3.4 (4). -/
private def Theorem1034AccumulationRun.toStandardPenaltyProblem
    {n m : ℕ}
    (method : Theorem1034AccumulationRun n m) :
    StandardPenaltyProblem n m :=
  method.toInteriorPointPenaltyProblem.toStandardPenaltyProblem

/-- Feasibility in the accumulation-run view is exactly feasibility in the inherited
interior-point penalty problem. -/
private theorem Theorem1034AccumulationRun.mem_toStandardPenaltyProblem_iff
    {n m : ℕ}
    (method : Theorem1034AccumulationRun n m)
    (x : EuclideanSpace ℝ (Fin n)) :
    x ∈ method.toStandardPenaltyProblem ↔
      x ∈ method.toInteriorPointPenaltyProblem := by
  simpa [Theorem1034AccumulationRun.toStandardPenaltyProblem] using
    method.toInteriorPointPenaltyProblem.mem_toStandardPenaltyProblem_iff x

end InteriorPointPenaltyFunctionMethod

namespace InteriorPointPenaltyProblem

/-- Helper for Chapter10 Theorem 10.3.4: boundedness below of the objective on the feasible
region also bounds it below on the strict feasible region. -/
private theorem strictFeasibleObjectiveImage_bddBelow_of_feasibleImage_bddBelow
    (problem : InteriorPointPenaltyProblem Point ι)
    (hBoundedBelow : BddBelow (problem.objective '' problem.feasibleSet)) :
    BddBelow (problem.objective '' problem.strictFeasibleSet) := by
  -- Push the feasible-region lower bound through the inclusion `int(X) ⊆ X`.
  rcases hBoundedBelow with ⟨b, hb⟩
  refine ⟨b, ?_⟩
  intro y hy
  rcases hy with ⟨x, hx, rfl⟩
  exact hb ⟨x, problem.strictFeasibleSet_subset_feasibleSet hx, rfl⟩

/-- Helper for Chapter10 Theorem 10.3.4: every strict-feasible point bounds the strict-feasible
objective infimum from above. -/
private theorem strictFeasibleObjectiveInfimum_le_of_mem_strictFeasibleSet
    (problem : InteriorPointPenaltyProblem Point ι)
    (hBoundedBelow : BddBelow (problem.objective '' problem.feasibleSet))
    {x : Point} (hx : x ∈ problem.strictFeasibleSet) :
    problem.strictFeasibleObjectiveInfimum ≤ problem.objective x := by
  -- Unfold the infimum and apply the canonical `csInf_le` comparison on the strict-feasible
  -- image of the objective.
  rw [problem.strictFeasibleObjectiveInfimum_eq]
  refine csInf_le
    (problem.strictFeasibleObjectiveImage_bddBelow_of_feasibleImage_bddBelow hBoundedBelow)
    ?_
  exact ⟨x, hx, rfl⟩

/-- Helper for Chapter10 Theorem 10.3.4: any strict upper bound on the strict-feasible objective
infimum is attained by some strict-feasible comparison point. -/
private theorem exists_mem_strictFeasibleSet_lt_of_lt_infimum
    (problem : InteriorPointPenaltyProblem Point ι)
    {a : ℝ} (ha : problem.strictFeasibleObjectiveInfimum < a) :
    ∃ x ∈ problem.strictFeasibleSet, problem.objective x < a := by
  -- Convert the source `η`-comparison point into the standard `exists_lt_of_csInf_lt` form.
  rw [problem.strictFeasibleObjectiveInfimum_eq] at ha
  have hNonempty : (problem.objective '' problem.strictFeasibleSet).Nonempty := by
    rcases problem.strictFeasibleSet_nonempty with ⟨x, hx⟩
    exact ⟨problem.objective x, ⟨x, hx, rfl⟩⟩
  rcases exists_lt_of_csInf_lt hNonempty ha with ⟨y, hy, hya⟩
  rcases hy with ⟨x, hx, rfl⟩
  exact ⟨x, hx, hya⟩

end InteriorPointPenaltyProblem

namespace InteriorPointPenaltyFunctionMethod

/-- Helper for Chapter10 Theorem 10.3.4: if no active stage terminates, then the run is in the
canonical nontermination regime. -/
private theorem doesNotTerminateFinitely_of_not_terminatesFinitely
    (method : Theorem1034Run Point ι)
    (hNoStage : ¬ method.terminatesFinitely) :
    method.doesNotTerminateFinitely := by
  -- Repackage the absence of a terminating active stage into the pointwise nontermination owner.
  refine (method.doesNotTerminateFinitely_iff_forall_active_not_terminatedAt).2 ?_
  intro k hk hactive hterminated
  exact hNoStage ⟨k, hk, hactive, hterminated⟩

/-- Helper for Chapter10 Theorem 10.3.4: a nonterminating run updates the barrier parameter by
the source rule `σ_(k+1) = 10 * σ_k` at every active stage. -/
private theorem penaltyParameter_succ_eq_ten_mul_of_doesNotTerminateFinitely
    (method : Theorem1034Run Point ι)
    (hNoTerminate : method.doesNotTerminateFinitely)
    {k : ℕ} (hk : 1 ≤ k) :
    method.penaltyParameter (k + 1) = 10 * method.penaltyParameter k := by
  -- Nontermination supplies both activity of stage `k` and failure of its stopping test.
  have hactive : method.active k :=
    method.active_of_doesNotTerminateFinitely hNoTerminate k hk
  exact method.penaltyParameter_update_eq hk hactive
    (method.not_terminatedAt_of_doesNotTerminateFinitely hNoTerminate hk)

/-- Helper for Chapter10 Theorem 10.3.4: in the nonterminating regime, the stage parameters obey
the geometric closed form `σ_k = 10^(k - 1) * σ₁` for every `k ≥ 1`. -/
private theorem penaltyParameter_eq_pow_mul_initial
    (method : Theorem1034Run Point ι)
    (hNoTerminate : method.doesNotTerminateFinitely)
    {k : ℕ} (hk : 1 ≤ k) :
    method.penaltyParameter k =
      (10 : ℝ) ^ (k - 1) * method.initialPenaltyParameter := by
  rcases Nat.exists_eq_add_of_le hk with ⟨t, rfl⟩
  induction t with
  | zero =>
      -- The first stage uses the recorded initial penalty parameter.
      simp [method.penaltyParameter_one]
  | succ t iht =>
      have hstage : 1 ≤ t + 1 := Nat.succ_le_succ (Nat.zero_le t)
      -- Each later stage multiplies the previous penalty parameter by `10`.
      calc
        method.penaltyParameter (1 + (t + 1))
            = method.penaltyParameter ((t + 1) + 1) := by
              simp [Nat.add_comm]
        _ = 10 * method.penaltyParameter (t + 1) :=
          penaltyParameter_succ_eq_ten_mul_of_doesNotTerminateFinitely
            method hNoTerminate hstage
        _ = 10 * ((10 : ℝ) ^ ((t + 1) - 1) * method.initialPenaltyParameter) := by
          have iht' :
              method.penaltyParameter (t + 1) =
                (10 : ℝ) ^ ((t + 1) - 1) * method.initialPenaltyParameter := by
            have hprev := iht (show 1 ≤ 1 + t by simp)
            rw [Nat.add_comm] at hprev
            exact hprev
          rw [iht']
        _ = (10 : ℝ) ^ (t + 1) * method.initialPenaltyParameter := by
          simp [pow_succ, mul_left_comm, mul_comm]
        _ = (10 : ℝ) ^ ((1 + (t + 1)) - 1) * method.initialPenaltyParameter := by
          simp

/-- Helper for Chapter10 Theorem 10.3.4: the barrier parameters tend to `+∞` along any
nonterminating run. -/
private theorem penaltyParameter_tendsto_atTop_of_doesNotTerminateFinitely
    (method : Theorem1034Run Point ι)
    (hNoTerminate : method.doesNotTerminateFinitely) :
    Tendsto (fun k : ℕ ↦ method.penaltyParameter k) atTop atTop := by
  have hPowTendsto :
      Tendsto (fun k : ℕ ↦ (10 : ℝ) ^ k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 10)
  have hGeometricTendsto :
      Tendsto
        (fun k : ℕ ↦ (10 : ℝ) ^ k * (method.initialPenaltyParameter / 10))
        atTop
        atTop := by
    have hScaledPos : 0 < method.initialPenaltyParameter / 10 := by
      exact div_pos method.initialPenaltyParameterPos (by norm_num)
    exact hPowTendsto.atTop_mul_const' hScaledPos
  have hLower :
      (fun k : ℕ ↦ (10 : ℝ) ^ k * (method.initialPenaltyParameter / 10)) ≤ᶠ[atTop]
        fun k : ℕ ↦ method.penaltyParameter k := by
    refine (eventually_ge_atTop 1).mono ?_
    intro k hk
    rcases Nat.exists_eq_add_of_le hk with ⟨t, rfl⟩
    have hEq :
        method.penaltyParameter (1 + t) =
          (10 : ℝ) ^ ((1 + t) - 1) * method.initialPenaltyParameter :=
      penaltyParameter_eq_pow_mul_initial
        method hNoTerminate (show 1 ≤ 1 + t by simp)
    rw [show
      (fun k : ℕ ↦ method.penaltyParameter k) (1 + t) =
        method.penaltyParameter (1 + t) by
      rfl]
    rw [hEq]
    have hCalc :
        (10 : ℝ) ^ (1 + t) * (method.initialPenaltyParameter / 10) =
          (10 : ℝ) ^ t * method.initialPenaltyParameter := by
      calc
        (10 : ℝ) ^ (1 + t) * (method.initialPenaltyParameter / 10)
            = ((10 : ℝ) ^ t * 10) * (method.initialPenaltyParameter / 10) := by
                simp [pow_succ, Nat.add_comm, mul_left_comm, mul_comm]
        _ = (10 : ℝ) ^ t * method.initialPenaltyParameter := by
            field_simp
    simpa using hCalc.le
  exact Filter.tendsto_atTop_mono' atTop hLower hGeometricTendsto

/-- Helper for Chapter10 Theorem 10.3.4: every iterate with index at least `1` lies in the
strict feasible region along a nonterminating source-faithful run. -/
private theorem iterate_mem_strictFeasibleSet_of_one_le
    (method : Theorem1034Run Point ι)
    (hNoTerminate : method.doesNotTerminateFinitely)
    {k : ℕ} (hk : 1 ≤ k) :
    method.iterate k ∈ method.toInteriorPointPenaltyProblem.strictFeasibleSet := by
  rcases Nat.exists_eq_add_of_le hk with ⟨t, rfl⟩
  cases t with
  | zero =>
      -- Stage `1` is the recorded strictly feasible initial point.
      simpa [method.iterate_one] using method.initialPoint_mem_strictFeasibleSet
  | succ t =>
      have hstage : 1 ≤ t + 1 := Nat.succ_le_succ (Nat.zero_le t)
      -- Later iterates inherit strict feasibility from the theorem-specific run owner.
      have hactive : method.active (t + 1) :=
        method.active_of_doesNotTerminateFinitely hNoTerminate (t + 1) hstage
      simpa [Nat.add_assoc, Nat.add_comm] using
        method.iterate_succ_mem_strictFeasibleSet (t + 1) hstage hactive

/-- Helper for Chapter10 Theorem 10.3.4: evaluating the stagewise minimizer inequality at a
strict-feasible comparison point gives the normalized source estimate
`f(x_(k+1)) + (1/σ_k) * ∑ h(cᵢ(x_(k+1))) ≤ f(x) + (1/σ_k) * ∑ h(cᵢ(x))`. -/
private theorem objectiveValueAt_add_barrierBudgetAt_le_of_mem_strictFeasibleSet
    (method : Theorem1034Run Point ι)
    (hNoTerminate : method.doesNotTerminateFinitely)
    {k : ℕ} (hk : 1 ≤ k) {x : Point}
    (hx : x ∈ method.toInteriorPointPenaltyProblem.strictFeasibleSet) :
    method.objectiveValueAt (k + 1) + method.barrierBudgetAt k ≤
      method.objective x +
        (1 / method.penaltyParameter k) *
          method.toInteriorPointPenaltyProblem.barrierSum x := by
  -- Rewrite the minimizer inequality entirely in the stagewise `objectiveValueAt`/`barrierBudgetAt`
  -- surface used by Theorem 10.3.4.
  have hactive : method.active k :=
    method.active_of_doesNotTerminateFinitely hNoTerminate k hk
  have hIter :
      method.iterate (k + 1) = method.subproblemSolution k :=
    method.iterate_succ_eq_subproblemSolution hk hactive
  have hMin :=
    (isMinOn_iff.mp (method.subproblemSolution_isMinimizer hk hactive)) x hx
  simpa [InteriorPointPenaltyFunctionMethod.objectiveValueAt_eq,
    InteriorPointPenaltyFunctionMethod.barrierBudgetAt_eq,
    InteriorPointPenaltyProblem.penaltyFunction, hIter, add_assoc, add_left_comm, add_comm]
    using hMin

/-- Helper for Chapter10 Theorem 10.3.4: the nontermination inequalities force the stage
objective values below every strict-feasible comparison point up to the vanishing
`(1/σ_k) * ∑ h(cᵢ(x))` correction. -/
private theorem objectiveValueAt_le_compareStrictFeasiblePoint
    (method : Theorem1034Run Point ι)
    (hNoTerminate : method.doesNotTerminateFinitely)
    {k : ℕ} (hk : 1 ≤ k) {x : Point}
    (hx : x ∈ method.toInteriorPointPenaltyProblem.strictFeasibleSet) :
    method.objectiveValueAt (k + 1) ≤
      method.objective x +
        (1 / method.penaltyParameter k) *
          method.toInteriorPointPenaltyProblem.barrierSum x := by
  -- The stopping test fails along a nonterminating run, so the stage barrier budget is
  -- nonnegative and can be dropped from the left-hand side.
  have hCompare :=
    objectiveValueAt_add_barrierBudgetAt_le_of_mem_strictFeasibleSet
      method hNoTerminate hk hx
  have hBudgetNonneg : 0 ≤ method.barrierBudgetAt k := by
    have hnotTerm :
        ¬ method.terminatedAt k :=
      method.not_terminatedAt_of_doesNotTerminateFinitely hNoTerminate hk
    rw [method.terminatedAt_iff_barrierBudgetAt_le] at hnotTerm
    exact le_trans method.toleranceNonneg (le_of_not_ge hnotTerm)
  have hDrop :
      method.objectiveValueAt (k + 1) ≤
        method.objectiveValueAt (k + 1) + method.barrierBudgetAt k := by
    linarith
  exact le_trans hDrop hCompare

/-- Helper for Chapter10 Theorem 10.3.4: the stage barrier budgets are bounded above by the gap
between a strict-feasible comparison objective and the strict-feasible infimum. -/
private theorem barrierBudgetAt_le_compareStrictFeasibleGap_of_doesNotTerminateFinitely
    (method : Theorem1034Run Point ι)
    (hBoundedBelow :
      BddBelow (method.objective '' method.toInteriorPointPenaltyProblem.feasibleSet))
    (hNoTerminate : method.doesNotTerminateFinitely)
    {k : ℕ} (hk : 1 ≤ k) {x : Point}
    (hx : x ∈ method.toInteriorPointPenaltyProblem.strictFeasibleSet) :
    method.barrierBudgetAt k ≤
      method.objective x +
        (1 / method.penaltyParameter k) *
          method.toInteriorPointPenaltyProblem.barrierSum x -
        method.toInteriorPointPenaltyProblem.strictFeasibleObjectiveInfimum := by
  -- Combine the stagewise comparison estimate with the lower bound
  -- `inf_{int(X)} f ≤ f(x_(k+1))`.
  have hCompare :=
    objectiveValueAt_add_barrierBudgetAt_le_of_mem_strictFeasibleSet
      method hNoTerminate hk hx
  have hStrictFeasible :
      method.iterate (k + 1) ∈ method.toInteriorPointPenaltyProblem.strictFeasibleSet :=
    iterate_mem_strictFeasibleSet_of_one_le method hNoTerminate
      (Nat.succ_le_succ (Nat.zero_le k))
  have hLower :
      method.toInteriorPointPenaltyProblem.strictFeasibleObjectiveInfimum ≤
        method.objectiveValueAt (k + 1) :=
    InteriorPointPenaltyProblem.strictFeasibleObjectiveInfimum_le_of_mem_strictFeasibleSet
      method.toInteriorPointPenaltyProblem hBoundedBelow hStrictFeasible
  have hLift :
      method.toInteriorPointPenaltyProblem.strictFeasibleObjectiveInfimum +
          method.barrierBudgetAt k ≤
        method.objectiveValueAt (k + 1) + method.barrierBudgetAt k := by
    gcongr
  have hBound :
      method.toInteriorPointPenaltyProblem.strictFeasibleObjectiveInfimum +
          method.barrierBudgetAt k ≤
        method.objective x +
          (1 / method.penaltyParameter k) *
            method.toInteriorPointPenaltyProblem.barrierSum x :=
    le_trans hLift hCompare
  linarith

/-- Helper for Chapter10 Theorem 10.3.4: under nontermination, the total scaled barrier budget
`(1 / σ_k) * ∑ i, h (cᵢ(x_(k+1)))` tends to `0`. -/
private theorem barrierBudgetAt_tendsto_zero_of_doesNotTerminateFinitely
    (method : Theorem1034Run Point ι)
    (hBoundedBelow :
      BddBelow (method.objective '' method.toInteriorPointPenaltyProblem.feasibleSet))
    (hNoTerminate : method.doesNotTerminateFinitely) :
    Tendsto (fun k : ℕ ↦ method.barrierBudgetAt k) atTop (nhds 0) := by
  -- The lower side comes from nontermination (`barrierBudgetAt k > ε ≥ 0`), and the upper side
  -- comes from the source `η`-comparison point plus `σ_k → +∞`.
  rw [tendsto_order]
  constructor
  · intro a ha
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hnotTerm :
        ¬ method.terminatedAt k :=
      method.not_terminatedAt_of_doesNotTerminateFinitely hNoTerminate hk
    rw [method.terminatedAt_iff_barrierBudgetAt_le] at hnotTerm
    have hBudgetPos : method.tolerance < method.barrierBudgetAt k :=
      lt_of_not_ge hnotTerm
    exact lt_of_lt_of_le ha (le_trans method.toleranceNonneg hBudgetPos.le)
  · intro a ha
    rcases
        InteriorPointPenaltyProblem.exists_mem_strictFeasibleSet_lt_of_lt_infimum
        method.toInteriorPointPenaltyProblem
        (show method.toInteriorPointPenaltyProblem.strictFeasibleObjectiveInfimum <
          method.toInteriorPointPenaltyProblem.strictFeasibleObjectiveInfimum + a / 2 by linarith)
      with ⟨xEta, hxEta, hxEtaLt⟩
    have hPenaltyTendsto :
        Tendsto (fun k : ℕ ↦ method.penaltyParameter k) atTop atTop :=
      penaltyParameter_tendsto_atTop_of_doesNotTerminateFinitely method hNoTerminate
    have hInv :
        Tendsto (fun k : ℕ ↦ 1 / method.penaltyParameter k) atTop (nhds 0) := by
      convert
        ((tendsto_inv_atTop_zero : Tendsto (fun r : ℝ ↦ r⁻¹) atTop (nhds 0)).comp hPenaltyTendsto)
        using 1
      funext k
      simp [one_div]
    have hCorrection :
        Tendsto
          (fun k : ℕ ↦
            (1 / method.penaltyParameter k) *
              method.toInteriorPointPenaltyProblem.barrierSum xEta)
          atTop
          (nhds 0) := by
      simpa [mul_comm] using
        hInv.const_mul (method.toInteriorPointPenaltyProblem.barrierSum xEta)
    have hCorrectionSmall :
        ∀ᶠ k : ℕ in atTop,
          (1 / method.penaltyParameter k) *
              method.toInteriorPointPenaltyProblem.barrierSum xEta < a / 2 :=
      hCorrection.eventually (Iio_mem_nhds (by linarith : (0 : ℝ) < a / 2))
    filter_upwards [eventually_ge_atTop 1, hCorrectionSmall] with k hk hSmall
    have hBudgetUpper :=
      barrierBudgetAt_le_compareStrictFeasibleGap_of_doesNotTerminateFinitely
        method hBoundedBelow hNoTerminate hk hxEta
    linarith

end InteriorPointPenaltyFunctionMethod

private theorem interiorPointPenaltyFunctionMethod_terminatesFinitely_of_run
    (method : InteriorPointPenaltyFunctionMethod.Theorem1034Run Point ι)
    (hTolerance : 0 < method.tolerance)
    (hBoundedBelow :
      BddBelow (method.objective '' method.toInteriorPointPenaltyProblem.feasibleSet)) :
    method.terminatesFinitely := by
  -- Route correction: the source proof uses that every active next iterate `x_(k+1)` stays in
  -- `int(X)`, but the bare owner only stores `IsMinOn` on `strictFeasibleSet`, which does not
  -- imply membership of `subproblemSolution k` in that set.
  by_contra hNoStage
  have hNoTerminate :
      method.doesNotTerminateFinitely :=
    InteriorPointPenaltyFunctionMethod.doesNotTerminateFinitely_of_not_terminatesFinitely
      method hNoStage
  have hBudgetTendsto :
      Tendsto (fun k : ℕ ↦ method.barrierBudgetAt k) atTop (nhds 0) :=
    InteriorPointPenaltyFunctionMethod.barrierBudgetAt_tendsto_zero_of_doesNotTerminateFinitely
      method hBoundedBelow hNoTerminate
  -- Once the barrier budget falls below the positive tolerance, the active stage must terminate.
  have hEventuallySmall :
      ∀ᶠ k : ℕ in atTop, method.barrierBudgetAt k < method.tolerance :=
    hBudgetTendsto.eventually (Iio_mem_nhds hTolerance)
  rcases (eventually_atTop.1 hEventuallySmall) with ⟨k, hk⟩
  have hactive : method.active (max k 1) :=
    method.active_of_doesNotTerminateFinitely hNoTerminate (max k 1) (le_max_right k 1)
  have hterminated : method.terminatedAt (max k 1) := by
    rw [method.terminatedAt_iff_barrierBudgetAt_le]
    exact (hk (max k 1) (le_max_left k 1)).le
  exact hNoStage ⟨max k 1, le_max_right k 1, hactive, hterminated⟩

/-- Chapter10 Theorem 10.3.4: if `f` is bounded below
on the feasible region `X` and
`ε > 0`, then Algorithm 10.3.3 terminates finitely at an active stage. The source proof uses
that each active next iterate `x_(k+1)` lies in `int(X)`, so that generated-sequence fact is
kept as an explicit theorem hypothesis on the base method owner instead of being hidden in a
theorem-specific wrapper. -/
theorem interiorPointPenaltyFunctionMethod_terminatesFinitely
    (method : InteriorPointPenaltyFunctionMethod Point ι)
    (hIterateSuccMemStrictFeasibleSet :
      ∀ k : ℕ, 1 ≤ k → method.active k →
        method.iterate (k + 1) ∈ method.toInteriorPointPenaltyProblem.strictFeasibleSet)
    (hTolerance : 0 < method.tolerance)
    (hBoundedBelow :
      BddBelow (method.objective '' method.toInteriorPointPenaltyProblem.feasibleSet)) :
    method.terminatesFinitely := by
  simpa [InteriorPointPenaltyFunctionMethod.toTheorem1034Run] using
    interiorPointPenaltyFunctionMethod_terminatesFinitely_of_run
      (method.toTheorem1034Run hIterateSuccMemStrictFeasibleSet)
      hTolerance
      hBoundedBelow

private theorem interiorPointPenaltyFunctionMethod_barrierTerm_tendsto_zero_of_run
    (method : InteriorPointPenaltyFunctionMethod.Theorem1034Run Point ι)
    (hPositiveBarrierValues :
      method.toInteriorPointPenaltyProblem.HasPositiveBarrierValues)
    (hBoundedBelow :
      BddBelow (method.objective '' method.toInteriorPointPenaltyProblem.feasibleSet))
    (hNoTerminate : method.doesNotTerminateFinitely) :
    ∀ i : ι, Tendsto (fun k : ℕ ↦ method.barrierTermAt i k) atTop (nhds 0) := by
  classical
  have hBudgetTendsto :
      Tendsto (fun k : ℕ ↦ method.barrierBudgetAt k) atTop (nhds 0) :=
    InteriorPointPenaltyFunctionMethod.barrierBudgetAt_tendsto_zero_of_doesNotTerminateFinitely
      method hBoundedBelow hNoTerminate
  intro i
  -- Control each coordinate barrier contribution by the aggregate budget from the source proof.
  rw [tendsto_order]
  constructor
  · intro a ha
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hStrictFeasible :
        method.iterate (k + 1) ∈ method.toInteriorPointPenaltyProblem.strictFeasibleSet :=
      InteriorPointPenaltyFunctionMethod.iterate_mem_strictFeasibleSet_of_one_le
        method hNoTerminate (Nat.succ_le_succ (Nat.zero_le k))
    have hConstraintPos :
        0 < method.constraint i (method.iterate (k + 1)) :=
      (method.toInteriorPointPenaltyProblem.mem_strictFeasibleSet_iff
        (method.iterate (k + 1))).1 hStrictFeasible i
    have hPenaltyPos :
        0 < method.penaltyParameter k := by
      rw [InteriorPointPenaltyFunctionMethod.penaltyParameter_eq_pow_mul_initial
        method hNoTerminate hk]
      exact mul_pos (pow_pos (by norm_num) _) method.initialPenaltyParameterPos
    have hBarrierNonneg :
        0 ≤ method.barrier (method.constraint i (method.iterate (k + 1))) :=
      le_of_lt (hPositiveBarrierValues hConstraintPos)
    have hTermNonneg :
        0 ≤ method.barrierTermAt i k := by
      rw [InteriorPointPenaltyFunctionMethod.barrierTermAt_eq]
      exact mul_nonneg (by positivity) hBarrierNonneg
    exact lt_of_lt_of_le ha hTermNonneg
  · intro a ha
    have hBudgetSmall :
        ∀ᶠ k : ℕ in atTop, method.barrierBudgetAt k < a :=
      hBudgetTendsto.eventually (Iio_mem_nhds ha)
    filter_upwards [eventually_ge_atTop 1, hBudgetSmall] with k hk hka
    have hStrictFeasible :
        method.iterate (k + 1) ∈ method.toInteriorPointPenaltyProblem.strictFeasibleSet :=
      InteriorPointPenaltyFunctionMethod.iterate_mem_strictFeasibleSet_of_one_le
        method hNoTerminate (Nat.succ_le_succ (Nat.zero_le k))
    have hConstraintPos :
        0 < method.constraint i (method.iterate (k + 1)) :=
      (method.toInteriorPointPenaltyProblem.mem_strictFeasibleSet_iff
        (method.iterate (k + 1))).1 hStrictFeasible i
    have hPenaltyPos :
        0 < method.penaltyParameter k := by
      rw [InteriorPointPenaltyFunctionMethod.penaltyParameter_eq_pow_mul_initial
        method hNoTerminate hk]
      exact mul_pos (pow_pos (by norm_num) _) method.initialPenaltyParameterPos
    have hBarrierNonneg :
        0 ≤ method.barrier (method.constraint i (method.iterate (k + 1))) :=
      le_of_lt (hPositiveBarrierValues hConstraintPos)
    have hBarrierLe :
        method.barrier (method.constraint i (method.iterate (k + 1))) ≤
          method.toInteriorPointPenaltyProblem.barrierSum (method.iterate (k + 1)) := by
      rw [InteriorPointPenaltyProblem.barrierSum_apply]
      exact Finset.single_le_sum
        (fun j _ ↦
          le_of_lt <|
            hPositiveBarrierValues <|
              (method.toInteriorPointPenaltyProblem.mem_strictFeasibleSet_iff
                (method.iterate (k + 1))).1 hStrictFeasible j)
        (by simp)
    have hTermLeBudget :
        method.barrierTermAt i k ≤ method.barrierBudgetAt k := by
      rw [InteriorPointPenaltyFunctionMethod.barrierTermAt_eq,
        InteriorPointPenaltyFunctionMethod.barrierBudgetAt_eq]
      exact mul_le_mul_of_nonneg_left hBarrierLe (by positivity)
    exact lt_of_le_of_lt hTermLeBudget hka

/-- sun_yuan_otm_ch10_theorem_10_3_4_0472 (2): Chapter10 Theorem 10.3.4: if `f` is bounded below
on the feasible region `X` and
Algorithm 10.3.3 does not terminate finitely, then each scaled barrier term
`(1 / σ_k) * h (cᵢ(x_(k+1)))` tends to `0`, provided the barrier is positive on the positive
half-line. The source proof uses only the aggregate estimate `(10.3.21)`, so the positivity side
condition is kept explicit on the base method owner when recovering the coordinatewise
conclusion. The generated-sequence fact that active next iterates stay in `int(X)` also remains
an explicit theorem hypothesis. -/
theorem interiorPointPenaltyFunctionMethod_barrierTerm_tendsto_zero
    (method : InteriorPointPenaltyFunctionMethod Point ι)
    (hIterateSuccMemStrictFeasibleSet :
      ∀ k : ℕ, 1 ≤ k → method.active k →
        method.iterate (k + 1) ∈ method.toInteriorPointPenaltyProblem.strictFeasibleSet)
    (hPositiveBarrierValues :
      method.toInteriorPointPenaltyProblem.HasPositiveBarrierValues)
    (hBoundedBelow :
      BddBelow (method.objective '' method.toInteriorPointPenaltyProblem.feasibleSet))
    (hNoTerminate : method.doesNotTerminateFinitely) :
    ∀ i : ι, Tendsto (fun k : ℕ ↦ method.barrierTermAt i k) atTop (nhds 0) := by
  -- This is the coordinatewise form of the already-proved run-level asymptotic estimate.
  simpa [InteriorPointPenaltyFunctionMethod.toTheorem1034Run] using
    interiorPointPenaltyFunctionMethod_barrierTerm_tendsto_zero_of_run
      (method.toTheorem1034Run hIterateSuccMemStrictFeasibleSet)
      hPositiveBarrierValues
      hBoundedBelow
      hNoTerminate

/-- Companion aggregate form of Chapter10 Theorem 10.3.4 (2): the total scaled barrier budget
`(1 / σ_k) * ∑ i, h (cᵢ(x_(k+1)))`, recorded by `method.barrierBudgetAt k`, tends to `0` on the
base method owner under the same explicit generated-sequence hypothesis used in clause (2). -/
theorem interiorPointPenaltyFunctionMethod_barrierBudgetAt_tendsto_zero
    (method : InteriorPointPenaltyFunctionMethod Point ι)
    (hIterateSuccMemStrictFeasibleSet :
      ∀ k : ℕ, 1 ≤ k → method.active k →
        method.iterate (k + 1) ∈ method.toInteriorPointPenaltyProblem.strictFeasibleSet)
    (hBoundedBelow :
      BddBelow (method.objective '' method.toInteriorPointPenaltyProblem.feasibleSet))
    (hNoTerminate : method.doesNotTerminateFinitely) :
    Tendsto (fun k : ℕ ↦ method.barrierBudgetAt k) atTop (nhds 0) := by
  -- This is exactly the aggregate asymptotic estimate already proved privately above.
  simpa [InteriorPointPenaltyFunctionMethod.toTheorem1034Run] using
    InteriorPointPenaltyFunctionMethod.barrierBudgetAt_tendsto_zero_of_doesNotTerminateFinitely
      (method.toTheorem1034Run hIterateSuccMemStrictFeasibleSet)
      hBoundedBelow
      hNoTerminate

private theorem objectiveValueAt_tendsto_strictFeasibleObjectiveInfimum_of_run
    (method : InteriorPointPenaltyFunctionMethod.Theorem1034Run Point ι)
    (hBoundedBelow :
      BddBelow (method.objective '' method.toInteriorPointPenaltyProblem.feasibleSet))
    (hNoTerminate : method.doesNotTerminateFinitely) :
    Tendsto
      (fun k : ℕ ↦ method.objectiveValueAt (k + 1))
      atTop
      (nhds method.toInteriorPointPenaltyProblem.strictFeasibleObjectiveInfimum) := by
  -- The lower bound comes from strict feasibility of every nonterminating iterate, and the
  -- upper bound comes from the source comparison point `xEta` with a vanishing correction term.
  rw [tendsto_order]
  constructor
  · intro a ha
    refine Filter.Eventually.of_forall ?_
    intro k
    have hStrictFeasible :
        method.iterate (k + 1) ∈ method.toInteriorPointPenaltyProblem.strictFeasibleSet :=
      InteriorPointPenaltyFunctionMethod.iterate_mem_strictFeasibleSet_of_one_le
        method hNoTerminate (Nat.succ_le_succ (Nat.zero_le k))
    have hLower :
        method.toInteriorPointPenaltyProblem.strictFeasibleObjectiveInfimum ≤
          method.objectiveValueAt (k + 1) :=
      InteriorPointPenaltyProblem.strictFeasibleObjectiveInfimum_le_of_mem_strictFeasibleSet
        method.toInteriorPointPenaltyProblem hBoundedBelow hStrictFeasible
    exact lt_of_lt_of_le ha hLower
  · intro a ha
    have hHalfGapPos :
        0 <
          (a - method.toInteriorPointPenaltyProblem.strictFeasibleObjectiveInfimum) / 2 := by
      linarith
    rcases
        InteriorPointPenaltyProblem.exists_mem_strictFeasibleSet_lt_of_lt_infimum
        method.toInteriorPointPenaltyProblem
        (show method.toInteriorPointPenaltyProblem.strictFeasibleObjectiveInfimum <
          method.toInteriorPointPenaltyProblem.strictFeasibleObjectiveInfimum +
            (a - method.toInteriorPointPenaltyProblem.strictFeasibleObjectiveInfimum) / 2 by
          linarith)
      with ⟨xEta, hxEta, hxEtaLt⟩
    have hPenaltyTendsto :
        Tendsto (fun k : ℕ ↦ method.penaltyParameter k) atTop atTop :=
      InteriorPointPenaltyFunctionMethod.penaltyParameter_tendsto_atTop_of_doesNotTerminateFinitely
        method hNoTerminate
    have hInv :
        Tendsto (fun k : ℕ ↦ 1 / method.penaltyParameter k) atTop (nhds 0) := by
      convert
        ((tendsto_inv_atTop_zero : Tendsto (fun r : ℝ ↦ r⁻¹) atTop (nhds 0)).comp hPenaltyTendsto)
        using 1
      funext k
      simp [one_div]
    have hCorrection :
        Tendsto
          (fun k : ℕ ↦
            (1 / method.penaltyParameter k) *
              method.toInteriorPointPenaltyProblem.barrierSum xEta)
          atTop
          (nhds 0) := by
      simpa [mul_comm] using
        hInv.const_mul (method.toInteriorPointPenaltyProblem.barrierSum xEta)
    have hCorrectionSmall :
        ∀ᶠ k : ℕ in atTop,
          (1 / method.penaltyParameter k) *
              method.toInteriorPointPenaltyProblem.barrierSum xEta <
            (a - method.toInteriorPointPenaltyProblem.strictFeasibleObjectiveInfimum) / 2 :=
      hCorrection.eventually (Iio_mem_nhds hHalfGapPos)
    filter_upwards [eventually_ge_atTop 1, hCorrectionSmall] with k hk hSmall
    have hUpper :=
      InteriorPointPenaltyFunctionMethod.objectiveValueAt_le_compareStrictFeasiblePoint
        method hNoTerminate hk hxEta
    have hLower :
        method.toInteriorPointPenaltyProblem.strictFeasibleObjectiveInfimum ≤
          method.objectiveValueAt (k + 1) :=
      InteriorPointPenaltyProblem.strictFeasibleObjectiveInfimum_le_of_mem_strictFeasibleSet
        method.toInteriorPointPenaltyProblem hBoundedBelow
        (InteriorPointPenaltyFunctionMethod.iterate_mem_strictFeasibleSet_of_one_le
          method hNoTerminate (Nat.succ_le_succ (Nat.zero_le k)))
    linarith

/-- sun_yuan_otm_ch10_theorem_10_3_4_0472 (3): Chapter10 Theorem 10.3.4: if `f` is bounded below
on the feasible region `X` and
Algorithm 10.3.3 does not terminate finitely, then the objective values `f(x_k)` tend to
`inf_{x ∈ int(X)} f(x)`, encoded here by the inherited problem-level owner
`method.toInteriorPointPenaltyProblem.strictFeasibleObjectiveInfimum`. The source-generated
strict-feasibility of active next iterates is kept as an explicit theorem hypothesis on the base
method owner. -/
theorem InteriorPointPenaltyFunctionMethod.objectiveValueAt_tendsto_strictFeasibleObjectiveInfimum
    (method : InteriorPointPenaltyFunctionMethod Point ι)
    (hIterateSuccMemStrictFeasibleSet :
      ∀ k : ℕ, 1 ≤ k → method.active k →
        method.iterate (k + 1) ∈ method.toInteriorPointPenaltyProblem.strictFeasibleSet)
    (hBoundedBelow :
      BddBelow (method.objective '' method.toInteriorPointPenaltyProblem.feasibleSet))
    (hNoTerminate : method.doesNotTerminateFinitely) :
    Tendsto
      (fun k : ℕ ↦ method.objectiveValueAt (k + 1))
      atTop
      (nhds method.toInteriorPointPenaltyProblem.strictFeasibleObjectiveInfimum) := by
  simpa [InteriorPointPenaltyFunctionMethod.toTheorem1034Run] using
    objectiveValueAt_tendsto_strictFeasibleObjectiveInfimum_of_run
      (method.toTheorem1034Run hIterateSuccMemStrictFeasibleSet)
      hBoundedBelow
      hNoTerminate

namespace InteriorPointPenaltyFunctionMethod

/-- Helper for Chapter10 Theorem 10.3.4: a convergent subsequence of strict-feasible iterates has
its limit in the weak feasible set because each constraint is continuous and the coordinates stay
eventually in `Ici 0`. -/
private theorem accumulationPoint_mem_feasibleSet
    {n m : ℕ}
    (method : Theorem1034AccumulationRun n m)
    (hNoTerminate : method.doesNotTerminateFinitely)
    {xStar : EuclideanSpace ℝ (Fin n)}
    {φ : ℕ → ℕ}
    (hxStar : Tendsto (fun k : ℕ ↦ method.iterate (φ k + 1)) atTop (nhds xStar)) :
    xStar ∈ method.toInteriorPointPenaltyProblem.feasibleSet := by
  -- Check each inequality constraint separately and pass to the limit through continuity.
  rw [InteriorPointPenaltyProblem.mem_feasibleSet_iff]
  intro i
  have hConstraintTendsto :
      Tendsto
        (fun k : ℕ ↦ method.constraint i (method.iterate (φ k + 1)))
        atTop
        (nhds (method.constraint i xStar)) := by
    exact
      (method.accumulationPointHypotheses.constraintContinuousAt i xStar).tendsto.comp hxStar
  have hEventuallyNonneg :
      ∀ᶠ k : ℕ in atTop,
        method.constraint i (method.iterate (φ k + 1)) ∈ Set.Ici (0 : ℝ) := by
    refine Filter.Eventually.of_forall ?_
    intro k
    have hStrictFeasible :
        method.iterate (φ k + 1) ∈ method.toInteriorPointPenaltyProblem.strictFeasibleSet :=
      InteriorPointPenaltyFunctionMethod.iterate_mem_strictFeasibleSet_of_one_le
        method.toTheorem1034Run
        (show method.toTheorem1034Run.doesNotTerminateFinitely from hNoTerminate)
        (Nat.succ_le_succ (Nat.zero_le (φ k)))
    exact le_of_lt ((method.toInteriorPointPenaltyProblem.mem_strictFeasibleSet_iff
      (method.iterate (φ k + 1))).1 hStrictFeasible i)
  exact isClosed_Ici.mem_of_tendsto hConstraintTendsto hEventuallyNonneg

/-- Helper for Chapter10 Theorem 10.3.4: any convergent subsequence of a nonterminating run has
objective value equal to the strict-feasible objective infimum, because the same subsequence
inherits both the continuity limit at `xStar` and the already-proved full-sequence infimum
limit. -/
private theorem accumulationPoint_objective_eq_strictFeasibleObjectiveInfimum
    {n m : ℕ}
    (method : Theorem1034AccumulationRun n m)
    (hBoundedBelow :
      BddBelow (method.objective '' method.toInteriorPointPenaltyProblem.feasibleSet))
    (hNoTerminate : method.doesNotTerminateFinitely)
    {xStar : EuclideanSpace ℝ (Fin n)}
    {φ : ℕ → ℕ}
    (hφ : StrictMono φ)
    (hxStar : Tendsto (fun k : ℕ ↦ method.iterate (φ k + 1)) atTop (nhds xStar)) :
    method.objective xStar =
      method.toInteriorPointPenaltyProblem.strictFeasibleObjectiveInfimum := by
  have hObjectiveAtXStar :
      Tendsto (fun k : ℕ ↦ method.objective (method.iterate (φ k + 1))) atTop
        (nhds (method.objective xStar)) := by
    -- Pass the subsequence limit through the continuous objective map.
    exact
      (method.accumulationPointHypotheses.objectiveContinuousAt xStar).tendsto.comp hxStar
  have hObjectiveAtInfimum :
      Tendsto (fun k : ℕ ↦ method.objective (method.iterate (φ k + 1))) atTop
        (nhds method.toInteriorPointPenaltyProblem.strictFeasibleObjectiveInfimum) := by
    -- Reindex the full-sequence objective convergence along the strictly monotone subsequence.
    have hObjectiveAtInfimumComp :
        Tendsto
          ((fun k : ℕ ↦ method.objectiveValueAt (k + 1)) ∘ φ)
          atTop
          (nhds method.toInteriorPointPenaltyProblem.strictFeasibleObjectiveInfimum) :=
      (objectiveValueAt_tendsto_strictFeasibleObjectiveInfimum_of_run
        method.toTheorem1034Run hBoundedBelow
        (show method.toTheorem1034Run.doesNotTerminateFinitely from hNoTerminate)).comp
        hφ.tendsto_atTop
    have hObjectiveSubseq_eq :
        ((fun k : ℕ ↦ method.objectiveValueAt (k + 1)) ∘ φ) =
          (fun k : ℕ ↦ method.objective (method.iterate (φ k + 1))) := by
      funext k
      simp [Function.comp, InteriorPointPenaltyFunctionMethod.objectiveValueAt_eq]
    rw [hObjectiveSubseq_eq] at hObjectiveAtInfimumComp
    exact hObjectiveAtInfimumComp
  exact tendsto_nhds_unique hObjectiveAtXStar hObjectiveAtInfimum

private theorem accumulationPoint_solvesProblem_of_run
    {n m : ℕ}
    (method : Theorem1034AccumulationRun n m)
    (hBoundedBelow :
      BddBelow (method.objective '' method.toInteriorPointPenaltyProblem.feasibleSet))
    (hStrictFeasibleObjectiveInfimum_le_objective :
      ∀ x ∈ method.toInteriorPointPenaltyProblem.feasibleSet,
        method.toInteriorPointPenaltyProblem.strictFeasibleObjectiveInfimum ≤ method.objective x)
    (hNoTerminate : method.doesNotTerminateFinitely)
    {xStar : EuclideanSpace ℝ (Fin n)}
    {φ : ℕ → ℕ}
    (hφ : StrictMono φ)
    (hxStar : Tendsto (fun k : ℕ ↦ method.iterate (φ k + 1)) atTop (nhds xStar)) :
    method.toStandardPenaltyProblem.IsGlobalMinimizer xStar := by
  refine (method.toStandardPenaltyProblem.isGlobalMinimizer_iff xStar).2 ?_
  refine ⟨?_, ?_⟩
  · -- The accumulation-point limit preserves feasibility through the continuous constraints.
    exact (method.mem_toStandardPenaltyProblem_iff xStar).2 <|
      accumulationPoint_mem_feasibleSet method hNoTerminate hxStar
  · -- After identifying the limit objective with the strict-feasible infimum, the explicit
    -- feasible lower bound becomes the required minimizing inequality.
    rw [isMinOn_iff]
    intro x hx
    have hxFeasible :
        x ∈ method.toInteriorPointPenaltyProblem.feasibleSet :=
      (method.mem_toStandardPenaltyProblem_iff x).1 hx
    have hInfLe :
        method.toInteriorPointPenaltyProblem.strictFeasibleObjectiveInfimum ≤ method.objective x :=
      hStrictFeasibleObjectiveInfimum_le_objective x hxFeasible
    have hObjectiveEq :
        method.objective xStar =
          method.toInteriorPointPenaltyProblem.strictFeasibleObjectiveInfimum :=
      accumulationPoint_objective_eq_strictFeasibleObjectiveInfimum
        method hBoundedBelow hNoTerminate hφ hxStar
    change method.objective xStar ≤ method.objective x
    simpa [hObjectiveEq] using hInfLe

/-- sun_yuan_otm_ch10_theorem_10_3_4_0472 (4): Chapter10 Theorem 10.3.4: if `f` is bounded below
on the feasible region `X` and
Algorithm 10.3.3 does not terminate finitely, then any accumulation point `xStar` of the iterate
sequence `x_k`, encoded by a convergent subsequence `x_(φ k + 1)`, solves the original problem
`(10.3.1)`-`(10.3.2)`. This is recorded on the canonical mixed-constraint solution surface
`method.toStandardPenaltyProblem.IsGlobalMinimizer xStar`. The source-used generated-sequence and
continuity assumptions are kept as explicit hypotheses on the base method owner, and the bridge
from `inf_{x ∈ int(X)} f(x)` to a lower bound on all feasible objective values is also recorded
explicitly. -/
theorem accumulationPoint_solvesProblem
    {n m : ℕ}
    (method : InteriorPointPenaltyFunctionMethod (EuclideanSpace ℝ (Fin n)) (Fin m))
    (hIterateSuccMemStrictFeasibleSet :
      ∀ k : ℕ, 1 ≤ k → method.active k →
        method.iterate (k + 1) ∈ method.toInteriorPointPenaltyProblem.strictFeasibleSet)
    (hConstraintContinuous : ∀ i : Fin m, Continuous (method.constraint i))
    (hObjectiveContinuous : Continuous method.objective)
    (hBoundedBelow :
      BddBelow (method.objective '' method.toInteriorPointPenaltyProblem.feasibleSet))
    (hStrictFeasibleObjectiveInfimum_le_objective :
      ∀ x ∈ method.toInteriorPointPenaltyProblem.feasibleSet,
        method.toInteriorPointPenaltyProblem.strictFeasibleObjectiveInfimum ≤ method.objective x)
    (hNoTerminate : method.doesNotTerminateFinitely)
    {xStar : EuclideanSpace ℝ (Fin n)}
    {φ : ℕ → ℕ}
    (hφ : StrictMono φ)
    (hxStar : Tendsto (fun k : ℕ ↦ method.iterate (φ k + 1)) atTop (nhds xStar)) :
    method.toStandardPenaltyProblem.IsGlobalMinimizer xStar := by
  let run : InteriorPointPenaltyFunctionMethod.Theorem1034AccumulationRun n m :=
    InteriorPointPenaltyFunctionMethod.toTheorem1034AccumulationRun
      (method.toTheorem1034Run hIterateSuccMemStrictFeasibleSet)
      (InteriorPointPenaltyFunctionMethod.accumulationPointHypothesesOfContinuous
        method hConstraintContinuous hObjectiveContinuous)
  have hRun :
      run.toStandardPenaltyProblem.IsGlobalMinimizer xStar :=
    accumulationPoint_solvesProblem_of_run
      run hBoundedBelow hStrictFeasibleObjectiveInfimum_le_objective hNoTerminate hφ hxStar
  have hRun' :
      xStar ∈ run.toStandardPenaltyProblem.feasibleSet ∧
        IsMinOn method.objective run.toStandardPenaltyProblem.feasibleSet xStar :=
    (run.toStandardPenaltyProblem.isGlobalMinimizer_iff xStar).1 hRun
  refine (method.toStandardPenaltyProblem.isGlobalMinimizer_iff xStar).2 ?_
  refine ⟨?_, ?_⟩
  · have hxBase :
        xStar ∈ method.toInteriorPointPenaltyProblem := by
      simpa [run, InteriorPointPenaltyFunctionMethod.toTheorem1034Run,
        InteriorPointPenaltyFunctionMethod.toTheorem1034AccumulationRun] using
        (run.mem_toStandardPenaltyProblem_iff xStar).1 hRun'.1
    exact (method.mem_toStandardPenaltyProblem_iff xStar).2 hxBase
  · have hRunMin :
        IsMinOn method.objective run.toStandardPenaltyProblem.feasibleSet xStar :=
      hRun'.2
    rw [isMinOn_iff] at hRunMin ⊢
    intro x hx
    have hxRun :
        x ∈ run.toStandardPenaltyProblem.feasibleSet := by
      refine (run.mem_toStandardPenaltyProblem_iff x).2 ?_
      exact (method.mem_toStandardPenaltyProblem_iff x).1 hx
    exact hRunMin x hxRun

/-- Companion source-facing expansion of Chapter10 Theorem 10.3.4 (4): the canonical
mixed-constraint global-minimizer conclusion is equivalent to feasibility together with
minimization of `method.objective` on the feasible region `X`. -/
theorem accumulationPoint_solvesProblem_spec
    {n m : ℕ}
    (method : InteriorPointPenaltyFunctionMethod (EuclideanSpace ℝ (Fin n)) (Fin m))
    (hIterateSuccMemStrictFeasibleSet :
      ∀ k : ℕ, 1 ≤ k → method.active k →
        method.iterate (k + 1) ∈ method.toInteriorPointPenaltyProblem.strictFeasibleSet)
    (hConstraintContinuous : ∀ i : Fin m, Continuous (method.constraint i))
    (hObjectiveContinuous : Continuous method.objective)
    (hBoundedBelow :
      BddBelow (method.objective '' method.toInteriorPointPenaltyProblem.feasibleSet))
    (hStrictFeasibleObjectiveInfimum_le_objective :
      ∀ x ∈ method.toInteriorPointPenaltyProblem.feasibleSet,
        method.toInteriorPointPenaltyProblem.strictFeasibleObjectiveInfimum ≤ method.objective x)
    (hNoTerminate : method.doesNotTerminateFinitely)
    {xStar : EuclideanSpace ℝ (Fin n)}
    {φ : ℕ → ℕ}
    (hφ : StrictMono φ)
    (hxStar : Tendsto (fun k : ℕ ↦ method.iterate (φ k + 1)) atTop (nhds xStar)) :
    xStar ∈ method.toInteriorPointPenaltyProblem.feasibleSet ∧
      IsMinOn method.objective method.toInteriorPointPenaltyProblem.feasibleSet xStar := by
  have hGlobal :
      xStar ∈ method.toStandardPenaltyProblem.feasibleSet ∧
        IsMinOn method.objective method.toStandardPenaltyProblem.feasibleSet xStar :=
    (method.toStandardPenaltyProblem.isGlobalMinimizer_iff xStar).1
      (accumulationPoint_solvesProblem
        method
        hIterateSuccMemStrictFeasibleSet
        hConstraintContinuous
        hObjectiveContinuous
        hBoundedBelow
        hStrictFeasibleObjectiveInfimum_le_objective
        hNoTerminate
        hφ
        hxStar)
  refine ⟨?_, ?_⟩
  · exact (method.mem_toStandardPenaltyProblem_iff xStar).1 hGlobal.1
  · rw [isMinOn_iff] at hGlobal ⊢
    intro x hx
    exact hGlobal.2 x ((method.mem_toStandardPenaltyProblem_iff x).2 hx)

/-- Companion bundled form for Chapter10 Theorem 10.3.4: if `f` is bounded below on the feasible
region `X`, then every
positive tolerance yields finite termination of Algorithm 10.3.3; when the algorithm does not
terminate finitely, the scaled barrier terms tend to `0`, the objective values tend to
`inf_{x ∈ int(X)} f(x)`, and every accumulation point solves the original problem. -/
theorem chapter10Theorem1034
    {n m : ℕ}
    (method : InteriorPointPenaltyFunctionMethod (EuclideanSpace ℝ (Fin n)) (Fin m))
    (hIterateSuccMemStrictFeasibleSet :
      ∀ k : ℕ, 1 ≤ k → method.active k →
        method.iterate (k + 1) ∈ method.toInteriorPointPenaltyProblem.strictFeasibleSet)
    (hPositiveBarrierValues :
      method.toInteriorPointPenaltyProblem.HasPositiveBarrierValues)
    (hConstraintContinuous : ∀ i : Fin m, Continuous (method.constraint i))
    (hObjectiveContinuous : Continuous method.objective)
    (hBoundedBelow :
      BddBelow (method.objective '' method.toInteriorPointPenaltyProblem.feasibleSet))
    (hStrictFeasibleObjectiveInfimum_le_objective :
      ∀ x ∈ method.toInteriorPointPenaltyProblem.feasibleSet,
        method.toInteriorPointPenaltyProblem.strictFeasibleObjectiveInfimum ≤ method.objective x) :
    (0 < method.tolerance → method.terminatesFinitely) ∧
      (method.doesNotTerminateFinitely →
        ∀ i : Fin m,
        Tendsto (fun k : ℕ ↦ method.barrierTermAt i k) atTop (nhds 0)) ∧
      (method.doesNotTerminateFinitely →
        Tendsto
          (fun k : ℕ ↦ method.objectiveValueAt (k + 1))
          atTop
          (nhds method.toInteriorPointPenaltyProblem.strictFeasibleObjectiveInfimum)) ∧
      (∀ {xStar : EuclideanSpace ℝ (Fin n)} {φ : ℕ → ℕ},
        StrictMono φ →
        Tendsto (fun k : ℕ ↦ method.iterate (φ k + 1)) atTop (nhds xStar) →
        method.doesNotTerminateFinitely →
        xStar ∈ method.toInteriorPointPenaltyProblem.feasibleSet ∧
          IsMinOn method.objective method.toInteriorPointPenaltyProblem.feasibleSet xStar) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hTolerance
    exact interiorPointPenaltyFunctionMethod_terminatesFinitely
      method hIterateSuccMemStrictFeasibleSet hTolerance hBoundedBelow
  · intro hNoTerminate i
    exact interiorPointPenaltyFunctionMethod_barrierTerm_tendsto_zero
      method
      hIterateSuccMemStrictFeasibleSet
      hPositiveBarrierValues
      hBoundedBelow
      hNoTerminate
      i
  · intro hNoTerminate
    exact objectiveValueAt_tendsto_strictFeasibleObjectiveInfimum
      method
      hIterateSuccMemStrictFeasibleSet
      hBoundedBelow
      hNoTerminate
  · intro xStar φ hφ hxStar hNoTerminate
    exact accumulationPoint_solvesProblem_spec
      method
      hIterateSuccMemStrictFeasibleSet
      hConstraintContinuous
      hObjectiveContinuous
      hBoundedBelow
      hStrictFeasibleObjectiveInfimum_le_objective
      hNoTerminate
      hφ
      hxStar

/-- Equation (10.3.17) for signed barriers. A common lower bound along
the iterates suffices. The shifted terms are eventually nonnegative and
their sum still converges to zero. -/
theorem barrierTerm_tendsto_zero_of_lower_bound
    (method : InteriorPointPenaltyFunctionMethod Point ι)
    (hIterateSuccMemStrictFeasibleSet :
      ∀ k : ℕ, 1 ≤ k → method.active k →
        method.iterate (k + 1) ∈ method.toInteriorPointPenaltyProblem.strictFeasibleSet)
    (hBoundedBelow :
      BddBelow (method.objective '' method.toInteriorPointPenaltyProblem.feasibleSet))
    (hNoTerminate : method.doesNotTerminateFinitely)
    {b : ℝ} (hb : ∀ᶠ k : ℕ in atTop, ∀ i,
      b ≤ method.barrier (method.constraint i (method.iterate (k + 1)))) (i : ι) :
    Tendsto (method.barrierTermAt i) atTop (nhds 0) := by
  let A := method.toTheorem1034Run hIterateSuccMemStrictFeasibleSet
  have hσ : Tendsto method.penaltyParameter atTop atTop :=
    penaltyParameter_tendsto_atTop_of_doesNotTerminateFinitely A hNoTerminate
  let a (k : ℕ) := (1 / method.penaltyParameter k) * b
  have ha : Tendsto a atTop (nhds 0) := by
    simpa [a, one_div] using ((tendsto_inv_atTop_zero :
      Tendsto (fun x : ℝ => x⁻¹) atTop (nhds 0)).comp hσ).mul_const b
  let term (k : ℕ) (j : ι) := method.barrierTermAt j k - a k
  have hnn : ∀ᶠ k in atTop, ∀ j, 0 ≤ term k j := by
    filter_upwards [hb, hσ.eventually (eventually_gt_atTop 0)] with k hk hp
    exact fun j => sub_nonneg.mpr (mul_le_mul_of_nonneg_left (hk j)
      (one_div_pos.mpr hp).le)
  have hbudget := interiorPointPenaltyFunctionMethod_barrierBudgetAt_tendsto_zero
    method hIterateSuccMemStrictFeasibleSet hBoundedBelow hNoTerminate
  have hsum : Tendsto (fun k => ∑ j, term k j) atTop (nhds 0) := by
    have hEq (k) : ∑ j, term k j =
        method.barrierBudgetAt k - Fintype.card ι * a k := by
      simp only [term, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
        Finset.card_univ, barrierBudgetAt_eq, InteriorPointPenaltyProblem.barrierSum_apply,
        barrierTermAt_eq, Finset.mul_sum]
    simp_rw [hEq]
    simpa using hbudget.sub (ha.const_mul (Fintype.card ι : ℝ))
  have hti : Tendsto (fun k => term k i) atTop (nhds 0) := by
    apply squeeze_zero' (hnn.mono (fun k hk => hk i)) _ hsum
    filter_upwards [hnn] with k hk using
      Finset.single_le_sum (f := term k) (fun j _ => hk j) (Finset.mem_univ i)
  simpa [term] using hti.add ha

/-- Signed barriers including the logarithmic barrier are covered when
the positive constraint values are bounded above along the iterates. -/
theorem barrierTerm_tendsto_zero_of_bounded_constraints
    (method : InteriorPointPenaltyFunctionMethod Point ι)
    (hIterateSuccMemStrictFeasibleSet :
      ∀ k : ℕ, 1 ≤ k → method.active k →
        method.iterate (k + 1) ∈ method.toInteriorPointPenaltyProblem.strictFeasibleSet)
    (hBoundedBelow :
      BddBelow (method.objective '' method.toInteriorPointPenaltyProblem.feasibleSet))
    (hNoTerminate : method.doesNotTerminateFinitely)
    {R : ℝ} (hR : ∀ᶠ k : ℕ in atTop, ∀ i, method.constraint i (method.iterate (k + 1)) ≤ R)
    (i : ι) : Tendsto (method.barrierTermAt i) atTop (nhds 0) := by
  refine method.barrierTerm_tendsto_zero_of_lower_bound hIterateSuccMemStrictFeasibleSet
    hBoundedBelow hNoTerminate (b := method.barrier R) ?_ i
  let A := method.toTheorem1034Run hIterateSuccMemStrictFeasibleSet
  filter_upwards [hR] with k hk
  intro j
  have hm := iterate_mem_strictFeasibleSet_of_one_le A hNoTerminate (Nat.succ_le_succ (Nat.zero_le k))
  have hp := (method.toInteriorPointPenaltyProblem.mem_strictFeasibleSet_iff _).mp hm j
  rcases (hk j).lt_or_eq with h | h
  · exact method.barrier_antitone hp h
  · exact (congrArg method.barrier h).ge

/-- Sufficient geometric hypothesis for the final claim of Theorem 10.3.4.
Continuity extends comparison with every strict feasible point to the
closure, hence to every feasible point if strict feasibility is dense. -/
theorem accumulationPoint_solvesProblem_of_dense
    {n m : ℕ}
    (method : InteriorPointPenaltyFunctionMethod (EuclideanSpace ℝ (Fin n)) (Fin m))
    (hIterateSuccMemStrictFeasibleSet :
      ∀ k : ℕ, 1 ≤ k → method.active k →
        method.iterate (k + 1) ∈ method.toInteriorPointPenaltyProblem.strictFeasibleSet)
    (hConstraintContinuous : ∀ i : Fin m, Continuous (method.constraint i))
    (hObjectiveContinuous : Continuous method.objective)
    (hBoundedBelow :
      BddBelow (method.objective '' method.toInteriorPointPenaltyProblem.feasibleSet))
    (hdense : method.toInteriorPointPenaltyProblem.feasibleSet ⊆
      closure method.toInteriorPointPenaltyProblem.strictFeasibleSet)
    (hNoTerminate : method.doesNotTerminateFinitely)
    {xStar : EuclideanSpace ℝ (Fin n)}
    {φ : ℕ → ℕ}
    (hφ : StrictMono φ)
    (hxStar : Tendsto (fun k : ℕ ↦ method.iterate (φ k + 1)) atTop (nhds xStar)) :
    xStar ∈ method.toInteriorPointPenaltyProblem.feasibleSet ∧
      IsMinOn method.objective method.toInteriorPointPenaltyProblem.feasibleSet xStar := by
  refine method.accumulationPoint_solvesProblem_spec hIterateSuccMemStrictFeasibleSet
    hConstraintContinuous hObjectiveContinuous hBoundedBelow ?_ hNoTerminate hφ hxStar
  let P := method.toInteriorPointPenaltyProblem
  have hc : IsClosed {x | P.strictFeasibleObjectiveInfimum ≤ method.objective x} :=
    isClosed_le continuous_const hObjectiveContinuous
  exact fun x hx => closure_minimal (fun _ hy =>
    P.strictFeasibleObjectiveInfimum_le_of_mem_strictFeasibleSet hBoundedBelow hy) hc (hdense hx)

end InteriorPointPenaltyFunctionMethod

#print axioms InteriorPointPenaltyFunctionMethod.terminatesFinitely
#print axioms InteriorPointPenaltyFunctionMethod.doesNotTerminateFinitely
#print axioms InteriorPointPenaltyProblem.strictFeasibleObjectiveInfimum
#print axioms InteriorPointPenaltyFunctionMethod.barrierTermAt
#print axioms InteriorPointPenaltyFunctionMethod.objectiveValueAt

end
