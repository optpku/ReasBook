/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import ReasLib.Optimization.LineSearch.FeasibleRun

/- OptimizationTheoryAndMethods_SunYuan_2006:Chap11/Algorithm_11_1_5.lean
Chapter11 Algorithm 11.1.5: a feasible point method for minimizing `objective` on
`feasibleSet` starts from `x₁ ∈ feasibleSet`. Step 2 stops when no vector satisfies the concrete
conditions `LineSearch.IsFeasibleGradientDescent objective x_k feasibleSet d`; otherwise it chooses `d_k`
with that property. Step 3 produces a positive feasible steplength
`stepSize k ∈ LineSearch.positiveFeasibleSteps x_k d_k feasibleSet`, and Step 4 updates
`x_(k + 1) = x_k + α_k • d_k`. Here `continues k` means that Step 2 succeeds at stage `k`, so
the method carries out Steps 3-4 from `x_k`; after that, stage `k + 1` is continuing exactly
when the new iterate `x_(k + 1)` again admits a Step-2 direction.
-/
#check (_root_.LineSearch.FeasibleRun : ℕ → Type)

#check (_root_.LineSearch.FeasibleRun.feasiblePoints :
  ∀ {n : ℕ}, LineSearch.FeasibleRun n → Set (EuclideanSpace ℝ (Fin n)))

#check (_root_.LineSearch.FeasibleRun.mem_feasibleSet_iff :
  ∀ {n : ℕ} (method : LineSearch.FeasibleRun n) (x : EuclideanSpace ℝ (Fin n)),
    x ∈ method.feasiblePoints ↔ x ∈ method.feasibleSet)

#check (_root_.LineSearch.FeasibleRun.terminatedAt :
  ∀ {n : ℕ}, LineSearch.FeasibleRun n → ℕ → Prop)

#check (_root_.LineSearch.FeasibleRun.terminatedAt_iff :
  ∀ {n : ℕ} (method : LineSearch.FeasibleRun n) (k : ℕ),
    method.terminatedAt k ↔
      ¬ ∃ d : EuclideanSpace ℝ (Fin n),
        LineSearch.IsFeasibleGradientDescent
          method.objective (method.iterate k) method.feasibleSet d)

#check (_root_.LineSearch.FeasibleRun.initialPoint_mem_feasibleSet :
  ∀ {n : ℕ} (method : LineSearch.FeasibleRun n),
    method.initialPoint ∈ method.feasibleSet)

#check (_root_.LineSearch.FeasibleRun.iterate_one_eq_initialPoint :
  ∀ {n : ℕ} (method : LineSearch.FeasibleRun n),
    method.iterate 1 = method.initialPoint)

#check (_root_.LineSearch.FeasibleRun.iterate_one_mem_feasibleSet :
  ∀ {n : ℕ} (method : LineSearch.FeasibleRun n),
    method.iterate 1 ∈ method.feasibleSet)

#check (_root_.LineSearch.FeasibleRun.continues_one_iff_exists_feasibleDescentDirection :
  ∀ {n : ℕ} (method : LineSearch.FeasibleRun n),
    method.continues 1 ↔
      ∃ d : EuclideanSpace ℝ (Fin n),
        LineSearch.IsFeasibleGradientDescent
          method.objective (method.iterate 1) method.feasibleSet d)

#check (_root_.LineSearch.FeasibleRun.stepSize_pos :
  ∀ {n : ℕ} (method : LineSearch.FeasibleRun n) (k : ℕ),
    1 ≤ k → method.continues k → 0 < method.stepSize k)

#check (_root_.LineSearch.FeasibleRun.iterate_succ_mem_feasibleSet :
  ∀ {n : ℕ} (method : LineSearch.FeasibleRun n) (k : ℕ),
    1 ≤ k → method.continues k → method.iterate (k + 1) ∈ method.feasibleSet)

#check (_root_.LineSearch.FeasibleRun.continues_succ_iff_not_terminatedAt :
  ∀ {n : ℕ} (method : LineSearch.FeasibleRun n) (k : ℕ),
    1 ≤ k → method.continues k →
      (method.continues (k + 1) ↔ ¬ method.terminatedAt (k + 1)))
