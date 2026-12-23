/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter10.Lemma_10_2_2
import SunYuanOptimizationTheoryMethods.Chapter10.Theorem_10_2_5

open Filter
open StandardPenaltyProblem

section

variable {n m : ℕ}

local notation "Point" => EuclideanSpace ℝ (Fin n)

-- Domain sampling:
-- * primary domain: Chapter 10 simple-penalty methods for mixed equality/inequality constrained
--   problems in `ℝ^n`
-- * inspected project declarations:
--   `StandardPenaltyProblem.feasibleSet` and
--   `StandardPenaltyProblem.mem_iff_constraintViolation_eq_zero` in
--   `Definition_10_1_extra_1` as the owner API for the original constrained problem,
--   `simplePenaltyViolationSublevelSet` in `Lemma_10_2_2` as the source-facing owner for the
--   attained violation sublevel sets,
--   `SimplePenaltyFunctionMethod.terminatedAt` in `Algorithm_10_2_3` as the stagewise stopping
--   owner,
--   `StandardPenaltyProblem.minimalViolationSet` and
--   `simplePenaltyFunctionMethod_accumulationPoint_isMinOn_minimalViolationSet` in
--   `Theorem_10_2_5` as the nontermination-side owner API
-- * best owner abstraction: `method.problem.feasibleSet` for "solves the original problem",
--   together with `simplePenaltyViolationSublevelSet` for the attained-violation finite branch
-- * primitive data vs. derived API:
--   primitive method data are the constrained problem, tolerance, iterates, and stage
--   subproblem minimizers already bundled by `SimplePenaltyFunctionMethod`;
--   attained-sublevel optimality is derived API, and original-problem feasibility/optimality
--   should reuse `method.problem.feasibleSet` rather than a parallel zero-sublevel wrapper

namespace SimplePenaltyFunctionMethod

/-- Source-facing packaging of the finite-termination branch in Chapter 10 Corollary 10.2.6:
the method reaches a stage `k ≥ 1`, terminates there, and the corresponding stage solution lies
in its attained violation sublevel set while minimizing the original objective on that set. -/
inductive FiniteTerminationCertificate
    (method : SimplePenaltyFunctionMethod n m) : Prop
  | mk
      (stage : ℕ)
      (one_le_stage : 1 ≤ stage)
      (reached : method.reached stage)
      (terminatedAt : method.terminatedAt stage)
      (mem_attainedViolationSublevelSet :
        method.subproblemSolution stage ∈
          simplePenaltyViolationSublevelSet
            (c⁽-⁾[method.problem])
            ‖c⁽-⁾[method.problem] (method.subproblemSolution stage)‖)
      (isMinOn_attainedViolationSublevelSet :
        IsMinOn
          method.problem.objective
          (simplePenaltyViolationSublevelSet
            (c⁽-⁾[method.problem])
            ‖c⁽-⁾[method.problem] (method.subproblemSolution stage)‖)
          (method.subproblemSolution stage)) :
      FiniteTerminationCertificate method

/-- Every stage solution `x(σ_k)` minimizes the original objective on the attained violation
sublevel set `‖c⁽-⁾(x)‖ ≤ ‖c⁽-⁾(x(σ_k))‖`. This is the Chapter 10 owner-level consequence of
`Lemma_10_2_2` for the method's stage-`k` subproblem. -/
theorem subproblemSolution_isMinOnObjectiveOnAttainedViolationSublevelSet
    (method : SimplePenaltyFunctionMethod n m) {k : ℕ} (hk : 1 ≤ k)
    (hreached : method.reached k) :
    IsMinOn
      method.problem.objective
      (simplePenaltyViolationSublevelSet
        (c⁽-⁾[method.problem])
        ‖c⁽-⁾[method.problem] (method.subproblemSolution k)‖)
      (method.subproblemSolution k) :=
  let hσ : 0 ≤ method.penaltyParameter k := le_of_lt (method.penaltyParameterPos k hk hreached)
  let hα : 0 ≤ method.penaltyExponent := le_of_lt method.penaltyExponentPos
  isMinOnObjectiveOnSimplePenaltyViolationSublevelSet_of_isMinOn_simplePenaltyObjective
    method.problem hσ hα (method.subproblemSolution k)
    (method.subproblemSolution_isMinimizer hk hreached)

/-- The stage-`k` solution belongs to its attained violation sublevel set. -/
theorem subproblemSolution_mem_attainedViolationSublevelSet
    (method : SimplePenaltyFunctionMethod n m) (k : ℕ) :
    method.subproblemSolution k ∈
      simplePenaltyViolationSublevelSet
        (c⁽-⁾[method.problem])
        ‖c⁽-⁾[method.problem] (method.subproblemSolution k)‖ := by
  exact
    (mem_simplePenaltyViolationSublevelSet_iff
      (c⁽-⁾[method.problem])
      ‖c⁽-⁾[method.problem] (method.subproblemSolution k)‖
      (method.subproblemSolution k)).2 le_rfl

/-- If the method does not terminate finitely, then each step update satisfies
`x_(k + 1) = x(σ_k)` for every stage `k ≥ 1`. -/
theorem iterate_succ_eq_subproblemSolution_of_doesNotTerminateFinitely
    (method : SimplePenaltyFunctionMethod n m)
    (hNoTerminate : method.doesNotTerminateFinitely)
    {k : ℕ} (hk : 1 ≤ k) :
    method.iterate (k + 1) = method.subproblemSolution k := by
  have hreached : method.reached k :=
    method.reached_of_doesNotTerminateFinitely hNoTerminate k hk
  exact method.iterate_update_eq hk hreached
    (method.not_terminatedAt_of_doesNotTerminateFinitely hNoTerminate hk)

/-- Helper for Chapter10 Corollary 10.2.6: if the original problem has a feasible point, then
the canonical minimal violation value must be `0`. -/
theorem minimalViolationValue_eq_zero_of_feasible
    (method : SimplePenaltyFunctionMethod n m)
    (hfeasible : Set.Nonempty method.problem.feasibleSet) :
    method.problem.minimalViolationValue = 0 := by
  rcases hfeasible with ⟨xFeas, hxFeas⟩
  -- A feasible witness has zero violation, so the canonical minimum is squeezed to `0`.
  have hxFeasZero : c⁽-⁾[method.problem] xFeas = 0 :=
    (method.problem.mem_iff_constraintViolation_eq_zero xFeas).1 hxFeas
  refine le_antisymm ?_ method.problem.minimalViolationValue_nonneg
  have hLe : method.problem.minimalViolationValue ≤ ‖c⁽-⁾[method.problem] xFeas‖ :=
    method.problem.minimalViolationValue_le_constraintViolationNorm xFeas
  simpa [hxFeasZero] using hLe

/-- If the original problem has a feasible point and the method does not terminate finitely, then
the Chapter 10 minimal-violation set agrees with the original feasible set. -/
theorem minimalViolationSet_eq_feasibleSet
    (method : SimplePenaltyFunctionMethod n m)
    (hfeasible : Set.Nonempty method.problem.feasibleSet)
    (_hNoTerminate : method.doesNotTerminateFinitely) :
    method.problem.minimalViolationSet = method.problem.feasibleSet := by
  -- Rewrite both owner sets through the zero-violation characterization.
  ext x
  have hMinimalZero : method.problem.minimalViolationValue = 0 :=
    method.minimalViolationValue_eq_zero_of_feasible hfeasible
  rw [StandardPenaltyProblem.mem_minimalViolationSet_iff, hMinimalZero]
  constructor
  · intro hx
    -- Zero norm forces the full violation vector to vanish, hence `x` is feasible.
    have hxZero : c⁽-⁾[method.problem] x = 0 := norm_eq_zero.mp hx
    exact (method.problem.mem_iff_constraintViolation_eq_zero x).2 hxZero
  · intro hx
    -- Feasibility gives zero violation, which is exactly the normalized minimal-violation test.
    have hxZero : c⁽-⁾[method.problem] x = 0 :=
      (method.problem.mem_iff_constraintViolation_eq_zero x).1 hx
    simp [hxZero]

/-- If the original problem is feasible and the method does not terminate finitely, then under the
explicit Section 10.2 regularity package used in the source accumulation-point argument, any
accumulation point of the generated iterate sequence, encoded by a convergent subsequence
`x_(φ k + 1)`, solves the original problem. This is the source-facing bridge from
`simplePenaltyFunctionMethod_accumulationPoint_isMinOn_minimalViolationSet` to
`method.problem.feasibleSet`. -/
theorem accumulationPoint_solvesOriginalProblem_of_doesNotTerminateFinitely
    (method : SimplePenaltyFunctionMethod n m)
    (hfeasible : Set.Nonempty method.problem.feasibleSet)
    (hNoTerminate : method.doesNotTerminateFinitely)
    (hSource : method.AccumulationPointHypotheses)
    {xStar : Point} {φ : ℕ → ℕ}
    (hφ : StrictMono φ)
    (hxStar : Tendsto (fun k : ℕ ↦ method.iterate (φ k + 1)) atTop (nhds xStar)) :
    xStar ∈ method.problem.feasibleSet ∧
      IsMinOn method.problem.objective method.problem.feasibleSet xStar := by
  -- Shift the iterate subsequence once so every stage index is positive and compatible
  -- with the nontermination update theorem.
  let ψ : ℕ → ℕ := fun k ↦ φ (k + 1)
  have hψStrict : StrictMono ψ := by
    intro a b hab
    exact hφ (Nat.succ_lt_succ hab)
  have hψPos : ∀ k : ℕ, 1 ≤ ψ k := by
    intro k
    dsimp [ψ]
    have hlt : φ 0 < φ (k + 1) := hφ (Nat.succ_pos k)
    exact Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le _) hlt)
  have hxStarShift :
      Tendsto (fun k : ℕ ↦ method.iterate (ψ k + 1)) atTop (nhds xStar) := by
    convert hxStar.comp (Filter.tendsto_add_atTop_nat 1) using 1
    funext k
    simp [ψ]
  have hxStarSubproblem :
      Tendsto (method.subproblemSolution ∘ ψ) atTop (nhds xStar) := by
    -- In the nonterminating regime, every shifted iterate is the corresponding stage solution.
    convert hxStarShift using 1
    funext k
    simpa [Function.comp] using
      (method.iterate_succ_eq_subproblemSolution_of_doesNotTerminateFinitely
        hNoTerminate (hψPos k)).symm
  -- Apply the imported minimal-violation accumulation theorem on the stage-solution subsequence.
  rcases method.accumulationPoint_isMinOn_minimalViolationSet_of_hypotheses
      hNoTerminate hSource hψStrict hxStarSubproblem with
    ⟨hxStarMinimal, hxStarMinOn⟩
  -- Transport the conclusion from the minimal-violation set to the feasible set.
  have hSetEq :
      method.problem.minimalViolationSet = method.problem.feasibleSet :=
    method.minimalViolationSet_eq_feasibleSet hfeasible hNoTerminate
  constructor
  · simpa [hSetEq] using hxStarMinimal
  · simpa [hSetEq] using hxStarMinOn

end SimplePenaltyFunctionMethod

/-- Chapter10 Corollary 10.2.6: if the original constrained problem has a feasible point, then
under the explicit Section 10.2 regularity package used in the source accumulation-point
argument, Algorithm 10.2.3 either finitely terminates at a stage solution that also minimizes
`method.problem.objective` on its attained violation sublevel set, or every accumulation point
of the generated iterate sequence, encoded by a convergent subsequence `x_(φ k + 1)`, solves the
original problem, represented here by membership in `method.problem.feasibleSet` together with
`IsMinOn` on that feasible set. -/
theorem finiteTermination_or_accumulationPoint_solvesProblem
    (method : SimplePenaltyFunctionMethod n m)
    (hfeasible : Set.Nonempty method.problem.feasibleSet)
    (hSource : method.AccumulationPointHypotheses) :
    method.FiniteTerminationCertificate
    ∨
      ∀ {xStar : Point} {φ : ℕ → ℕ},
        StrictMono φ →
        Tendsto (fun k : ℕ ↦ method.iterate (φ k + 1)) atTop (nhds xStar) →
        xStar ∈ method.problem.feasibleSet ∧
          IsMinOn method.problem.objective method.problem.feasibleSet xStar := by
  -- Split according to whether a reached stage satisfies the textbook stopping test.
  by_cases hTerminate :
      ∃ k : ℕ, 1 ≤ k ∧ method.reached k ∧ method.terminatedAt k
  · rcases hTerminate with ⟨k, hk, hreached, hterminated⟩
    -- A terminating reached stage packages directly into the source-facing finite certificate.
    exact Or.inl <|
      SimplePenaltyFunctionMethod.FiniteTerminationCertificate.mk
        k
        hk
        hreached
        hterminated
        (method.subproblemSolution_mem_attainedViolationSublevelSet k)
        (method.subproblemSolution_isMinOnObjectiveOnAttainedViolationSublevelSet
          hk hreached)
  · -- If no reached stage terminates, convert that pointwise fact into the canonical
    -- nontermination predicate and invoke the nontermination accumulation theorem.
    have hNoTerminate : method.doesNotTerminateFinitely := by
      refine (method.doesNotTerminateFinitely_iff_forall_reached_not_terminatedAt).2 ?_
      intro k hk hreached hkTerm
      exact hTerminate ⟨k, hk, hreached, hkTerm⟩
    refine Or.inr ?_
    intro xStar φ hφ hxStar
    exact method.accumulationPoint_solvesOriginalProblem_of_doesNotTerminateFinitely
      hfeasible hNoTerminate hSource hφ hxStar

end
