/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

module

public import SunYuanOptimizationTheoryMethods.Chapter13.LinearTrustRegion
public import ReasLib.Optimization.Algorithms.TrustRegion.LinearConstraints

noncomputable section

public section

variable {n me mi : ℕ}

local notation "Point" => EuclideanSpace ℝ (Fin n)
local notation "HessianMatrix" => Matrix (Fin n) (Fin n) ℝ

-- `LinearTrustRegion.lean` owns the fixed problem data, stage subproblem, and full algorithm
-- structure. This item keeps Algorithm 13.2.1 source-facing by exporting the generated
-- sequences `x_k`, `Δ_k`, and `B_k` together with their recorded update rules.

namespace LinearTrustRegionMethod

#check @_root_.LinearTrustRegionMethod.iterate

#check @_root_.LinearTrustRegionMethod.direction

#check @_root_.LinearTrustRegionMethod.radius

#check @_root_.LinearTrustRegionMethod.hessianApproximation

#check @_root_.LinearTrustRegionMethod.acceptanceRatio

#check @_root_.LinearTrustRegionMethod.iterate_one_eq

#check @_root_.LinearTrustRegionMethod.radius_one_eq

#check @_root_.LinearTrustRegionMethod.hessianApproximation_one_eq

/-- Every active iterate `x_k` recorded by Algorithm 13.2.1 stays feasible for the fixed linear
constraints. -/
theorem iterate_mem_feasibleSet
    (method : LinearTrustRegionMethod n me mi) (k : ℕ) (hk : method.active k) :
    method.iterate k ∈ method.problem.feasibleSet :=
  method.feasible_stage k hk

/-- The Step-2 direction `d_k` recorded at stage `k` is feasible for the current trust-region
subproblem. -/
theorem direction_mem_stageFeasible
    (method : LinearTrustRegionMethod n me mi) (k : ℕ) :
    method.direction k ∈ LinearTrustRegion.feasibleSteps method.problem (method.stageState k) := by
  simpa [direction] using method.stageSubproblem_direction_mem_stageFeasible k

/-- On a nonterminal active stage, the next iterate `x_(k+1)` is the source Step-3/Step-4 update
determined by `d_k` and `r_k`. -/
theorem iterate_succ_eq
    (method : LinearTrustRegionMethod n me mi)
    (k : ℕ) (hk : method.active k) (hcontinue : ¬ method.stageStops k) :
    method.iterate (k + 1) =
      LinearTrustRegion.nextIterate (method.stageState k) (method.direction k)
        (method.acceptanceRatio k) := by
  simpa [iterate, direction, acceptanceRatio] using
    method.stageState_succ_iterate_eq k hk hcontinue

/-- On a nonterminal active stage, the next trust-region radius `Δ_(k+1)` is the source
Step-3/Step-4 radius update determined by `d_k` and `r_k`. -/
theorem radius_succ_eq
    (method : LinearTrustRegionMethod n me mi)
    (k : ℕ) (hk : method.active k) (hcontinue : ¬ method.stageStops k) :
    method.radius (k + 1) =
      LinearTrustRegion.nextRadius (method.stageState k) (method.direction k)
        (method.acceptanceRatio k) := by
  simpa [radius, direction, acceptanceRatio] using
    method.stageState_succ_radius_eq k hk hcontinue

#check @_root_.LinearTrustRegionMethod.hessianApproximation_succ_spec

end LinearTrustRegionMethod

end
