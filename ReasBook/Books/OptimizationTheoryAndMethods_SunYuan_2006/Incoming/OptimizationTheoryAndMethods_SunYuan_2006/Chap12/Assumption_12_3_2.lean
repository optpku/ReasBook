/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import ReasLib.Optimization.EqualityConstrained.SQP

/- OptimizationTheoryAndMethods_SunYuan_2006:Chap12/Assumption_12_3_2.lean
Chapter 12, Assumption 12.3.2. For all sufficiently large iterations `k`, the recorded step
`d k` minimizes the SQP quadratic model over directions satisfying the linearized equalities.
The map `activeJacobian (x k) xStar` represents `A(x_k)`, and
`activeConstraintValues (x k) xStar` represents `ĉ(x_k)` for the active index set
`E ∪ I(x*)` selected at `xStar`.
-/
#check (_root_.satisfiesEventualSqpSubproblemAssumption_iff :
  ∀ {Point Multiplier : Type*}
    [NormedAddCommGroup Point] [InnerProductSpace ℝ Point] [CompleteSpace Point]
    [NormedAddCommGroup Multiplier] [InnerProductSpace ℝ Multiplier] [CompleteSpace Multiplier]
    (x : ℕ → Point) (xStar : Point) (g : ℕ → Point)
    (B : ℕ → Point →L[ℝ] Point)
    (activeJacobian : Point → Point → Multiplier →L[ℝ] Point)
    (activeConstraintValues : Point → Point → Multiplier)
    (d : ℕ → Point),
    satisfiesEventualSqpSubproblemAssumption x xStar g B activeJacobian activeConstraintValues d ↔
      ∃ K : ℕ, ∀ k ≥ K,
        isSqpSubproblemSolution
          (g k) (B k)
          (activeJacobian (x k) xStar)
          (activeConstraintValues (x k) xStar)
          (d k))
