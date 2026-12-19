/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter12.Algorithm_12_7_1

noncomputable section

section Chapter12SmoothExactPenaltyMethodSourceRun

variable {n m : ℕ}

private abbrev Point (n : ℕ) := EuclideanSpace ℝ (Fin n)

namespace SmoothExactPenaltyMethod

/-- `method.sourceIterate k` is the source-facing iterate sequence `{x_k}` from Algorithm
12.7.1: while no earlier stage below `k` has satisfied the Step-2 stopping test it agrees with
the recorded iterate `method.iterate k`; once termination has occurred, it freezes from the
next stage onward at the first terminated iterate instead of reading arbitrary totalized
bookkeeping. -/
noncomputable def sourceIterate
    (method : SmoothExactPenaltyMethod n m) (k : ℕ) : Point n := by
  classical
  exact
    if h : ∃ j : ℕ, 1 ≤ j ∧ j < k ∧ method.terminatedAt j then
      method.iterate (Nat.find h)
    else
      method.iterate k

/-- If no stage up to `k` satisfies the Step-2 stopping test, then the source-facing iterate
sequence agrees with the recorded iterate `x_k`. -/
theorem sourceIterate_eq_iterate_of_no_terminatedAt
    (method : SmoothExactPenaltyMethod n m) {k : ℕ}
    (hNoTerminated : ¬ ∃ j : ℕ, 1 ≤ j ∧ j ≤ k ∧ method.terminatedAt j) :
    method.sourceIterate k = method.iterate k := by
  -- Any witness for the frozen branch would also terminate at some stage `j ≤ k`.
  rw [SmoothExactPenaltyMethod.sourceIterate]
  by_cases hPast : ∃ j : ℕ, 1 ≤ j ∧ j < k ∧ method.terminatedAt j
  · rcases hPast with ⟨j, hj1, hjk, hjTerm⟩
    exact False.elim <| hNoTerminated ⟨j, hj1, Nat.le_of_lt hjk, hjTerm⟩
  · simp [hPast]

/-- `method.sourceSearchDirection k` is the source-facing search-direction sequence `{d_k}`:
before and at the first Step-2 stopping index it agrees with the recorded direction
`method.searchDirection k`, and only afterwards it is canonically frozen to `0`, matching the
fact that the source algorithm produces no further search directions beyond termination. -/
noncomputable def sourceSearchDirection
    (method : SmoothExactPenaltyMethod n m) (k : ℕ) : Point n := by
  classical
  exact
    if h : ∃ j : ℕ, 1 ≤ j ∧ j < k ∧ method.terminatedAt j then
      0
    else
      method.searchDirection k

/-- If no stage up to `k` satisfies the Step-2 stopping test, then the source-facing
search-direction sequence agrees with the recorded direction `d_k`. -/
theorem sourceSearchDirection_eq_searchDirection_of_no_terminatedAt
    (method : SmoothExactPenaltyMethod n m) {k : ℕ}
    (hNoTerminated : ¬ ∃ j : ℕ, 1 ≤ j ∧ j ≤ k ∧ method.terminatedAt j) :
    method.sourceSearchDirection k = method.searchDirection k := by
  -- The source sequence only freezes after an earlier terminated stage appears.
  rw [SmoothExactPenaltyMethod.sourceSearchDirection]
  by_cases hPast : ∃ j : ℕ, 1 ≤ j ∧ j < k ∧ method.terminatedAt j
  · rcases hPast with ⟨j, hj1, hjk, hjTerm⟩
    exact False.elim <| hNoTerminated ⟨j, hj1, Nat.le_of_lt hjk, hjTerm⟩
  · simp [hPast]

/-- `method.sourceHessianOperator k` is the source-facing Hessian-model sequence `{B_k}` viewed
as continuous linear operators: it agrees with the recorded `method.hessianOperator k` while the
algorithm is still running and freezes from the stage after first termination onward. -/
noncomputable def sourceHessianOperator
    (method : SmoothExactPenaltyMethod n m) (k : ℕ) : Point n →L[ℝ] Point n := by
  classical
  exact
    if h : ∃ j : ℕ, 1 ≤ j ∧ j < k ∧ method.terminatedAt j then
      method.hessianOperator (Nat.find h)
    else
      method.hessianOperator k

/-- If no stage up to `k` satisfies the Step-2 stopping test, then the source-facing
Hessian-model sequence agrees with the recorded operator `B_k`. -/
theorem sourceHessianOperator_eq_hessianOperator_of_no_terminatedAt
    (method : SmoothExactPenaltyMethod n m) {k : ℕ}
    (hNoTerminated : ¬ ∃ j : ℕ, 1 ≤ j ∧ j ≤ k ∧ method.terminatedAt j) :
    method.sourceHessianOperator k = method.hessianOperator k := by
  -- The Hessian model is frozen only after an earlier terminated stage appears.
  rw [SmoothExactPenaltyMethod.sourceHessianOperator]
  by_cases hPast : ∃ j : ℕ, 1 ≤ j ∧ j < k ∧ method.terminatedAt j
  · rcases hPast with ⟨j, hj1, hjk, hjTerm⟩
    exact False.elim <| hNoTerminated ⟨j, hj1, Nat.le_of_lt hjk, hjTerm⟩
  · simp [hPast]

end SmoothExactPenaltyMethod

end Chapter12SmoothExactPenaltyMethodSourceRun
