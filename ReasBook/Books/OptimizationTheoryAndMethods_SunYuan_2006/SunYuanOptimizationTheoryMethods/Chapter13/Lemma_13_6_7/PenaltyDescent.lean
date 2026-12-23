/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Mathlib.Order.Filter.Extr
import SunYuanOptimizationTheoryMethods.Chapter13.Algorithm_13_6_1

noncomputable section

open Filter

section

variable {m n : ℕ}

namespace PowellYuanTrustRegionMethod

/-- Quantitative penalty-descent context for Chapter13 Lemma 13.6.7: the source proof uses a
monotone convergent penalty sequence `P(x_k)` together with the continuity of `c(x)` to identify
the actual reductions `Ared_k` with a telescoping penalty difference tending to `0`. -/
def HasPenaltyDescentContext (method : @_root_.PowellYuanTrustRegionMethod m n) : Prop :=
  ∃ penalty : EuclideanSpace ℝ (Fin n) → ℝ,
    Continuous method.constraintResidualAt ∧
      ∃ penaltyLimit : ℝ,
        Tendsto (fun k : ℕ ↦ penalty (method.iterate (k + 1))) atTop (nhds penaltyLimit) ∧
          ∀ k : ℕ, 1 ≤ k → ¬ method.terminatedAt k →
            penalty (method.iterate (k + 1)) ≤ penalty (method.iterate k) ∧
              method.actualReduction k =
                penalty (method.iterate k) - penalty (method.iterate (k + 1))

/-- Unfolding `HasPenaltyDescentContext` recovers the convergent penalty profile and continuity
data used in the source proof route for Chapter13 Lemma 13.6.7. -/
theorem hasPenaltyDescentContext_iff
    (method : @_root_.PowellYuanTrustRegionMethod m n) :
    method.HasPenaltyDescentContext ↔
      ∃ penalty : EuclideanSpace ℝ (Fin n) → ℝ,
        Continuous method.constraintResidualAt ∧
          ∃ penaltyLimit : ℝ,
            Tendsto (fun k : ℕ ↦ penalty (method.iterate (k + 1))) atTop
                (nhds penaltyLimit) ∧
              ∀ k : ℕ, 1 ≤ k → ¬ method.terminatedAt k →
                penalty (method.iterate (k + 1)) ≤ penalty (method.iterate k) ∧
                  method.actualReduction k =
                    penalty (method.iterate k) - penalty (method.iterate (k + 1)) := Iff.rfl

end PowellYuanTrustRegionMethod

end
