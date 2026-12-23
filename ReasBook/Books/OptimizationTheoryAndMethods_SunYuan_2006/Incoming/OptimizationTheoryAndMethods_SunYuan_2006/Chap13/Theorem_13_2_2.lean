/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter13.Theorem_13_2_2
import Mathlib.Tactic.Recall

noncomputable section
section
variable {n me mi : ℕ}
namespace LinearTrustRegionProblem

-- S-107-L79
recall _root_.LinearTrustRegionProblem.toStandardConstrainedOptimizationProblem_feasibleSet (problem : LinearTrustRegionProblem n me mi) :
    (EuclideanSpace.equiv (Fin n) ℝ) ⁻¹'
        problem.toStandardConstrainedOptimizationProblem.feasibleSet =
      problem.feasibleSet

end LinearTrustRegionProblem
end
end

noncomputable section
open Filter
section
variable {n me mi : ℕ}
namespace LinearTrustRegionMethod

-- S-107-L139
recall _root_.LinearTrustRegionMethod.hasAccumulationPointAt_iff (method : LinearTrustRegionMethod n me mi) (xStar : Point n) :
    method.HasAccumulationPointAt xStar ↔
      ∃ φ : ℕ → ℕ,
        StrictMono φ ∧
          (∀ k : ℕ, method.active (φ k)) ∧
          Tendsto (fun k : ℕ ↦ method.iterate (φ k)) atTop (nhds xStar)

-- S-107-L155
recall _root_.LinearTrustRegionMethod.hasAccumulationPoint_iff (method : LinearTrustRegionMethod n me mi) :
    method.HasAccumulationPoint ↔
      ∃ xStar : Point n,
        ∃ φ : ℕ → ℕ,
          StrictMono φ ∧
            (∀ k : ℕ, method.active (φ k)) ∧
            Tendsto (fun k : ℕ ↦ method.iterate (φ k)) atTop (nhds xStar)

end LinearTrustRegionMethod
end
end

noncomputable section
open Filter
open scoped Matrix.Norms.Frobenius
section
variable {n me mi : ℕ}
local notation "Point" => EuclideanSpace ℝ (Fin n)
local notation "Multiplier" => EuclideanSpace ℝ (Fin (me + mi))
open LinearTrustRegionProblem

-- S-107-L204
recall _root_.existsKKTAccumulationPoint (method : LinearTrustRegionMethod n me mi)
    (hObjectiveC1 : HasSourceObjectiveC1OnFeasible method)
    (hStep2 : LinearTrustRegionMethod.HasSourceStepTwoSubproblems method)
    (h13210 : LinearTrustRegionMethod.HasSourceAssumption13210 method)
    (hCompactIterates : HasSourceCompactIterateEnclosure method)
    (hAccum : method.HasAccumulationPoint) :
    ∃ xStar : Point,
      method.HasAccumulationPointAt xStar ∧
      ∃ lamStar : Multiplier,
        method.constrainedOptimizationProblem.IsKKTPoint xStar.ofLp lamStar.ofLp

end
end
