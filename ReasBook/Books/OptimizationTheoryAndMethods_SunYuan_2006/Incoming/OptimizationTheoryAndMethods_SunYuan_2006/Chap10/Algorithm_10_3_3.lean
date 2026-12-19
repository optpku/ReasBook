/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Incoming.OptimizationTheoryAndMethods_SunYuan_2006.Compat
import SunYuanOptimizationTheoryMethods.Chapter10.Definition_10_3_extra_1
import ReasLib.Optimization.Constraints.InteriorPoint.Iteration

universe u v

/- OptimizationTheoryAndMethods_SunYuan_2006:Chap10/Algorithm_10_3_3.lean
Chapter 10, Algorithm 10.3.3 uses the interior-point penalty function for a one-based
iteration with tolerance `ε ≥ 0` and initial barrier parameter `σ₁ > 0`. The initial
point `x₁` satisfies the strict-feasibility premise in (10.3.15).

At each active stage `k ≥ 1`, Step 2 selects `x(σ_k)` with penalty objective value at
most that of every strictly feasible point, and sets `x_(k+1) = x(σ_k)`. In Step 3,
the recorded activity law continues to stage `k + 1` exactly when stage `k` is active
and `(1 / σ_k) * ∑ i, h (cᵢ(x_(k+1))) ≤ ε` fails. On continuation it sets
`σ_(k+1) = 10 * σ_k`.
-/
#check (_root_.InteriorPointPenaltyFunctionMethod :
  ∀ (Point : Type u) (ι : Type v) [Fintype ι], Type (max u v))
