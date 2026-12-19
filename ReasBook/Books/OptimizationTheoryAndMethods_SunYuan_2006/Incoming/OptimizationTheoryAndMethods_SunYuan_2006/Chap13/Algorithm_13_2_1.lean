/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

module

public import ReasLib.Optimization.Algorithms.TrustRegion.LinearConstraints

/- OptimizationTheoryAndMethods_SunYuan_2006:Chap13/Algorithm_13_2_1.lean
Algorithm 13.2.1 presents the iterates `x_k`, the directions `d_k` selected by the Step-2
subproblems, the trust-region radii `Δ_k`, the Hessian approximations `B_k`, and the
acceptance ratios `r_k`. The checks below also record the initial values, feasibility,
the Step-3/Step-4 iterate and radius updates, and the chosen Hessian update relation.
-/
#check (_root_.LinearTrustRegionMethod.iterate :
  ∀ {n me mi : ℕ}, LinearTrustRegionMethod n me mi → ℕ → EuclideanSpace ℝ (Fin n))

#check (_root_.LinearTrustRegionMethod.direction :
  ∀ {n me mi : ℕ}, LinearTrustRegionMethod n me mi → ℕ → EuclideanSpace ℝ (Fin n))

#check (_root_.LinearTrustRegionMethod.radius :
  ∀ {n me mi : ℕ}, LinearTrustRegionMethod n me mi → ℕ → ℝ)

#check (_root_.LinearTrustRegionMethod.hessianApproximation :
  ∀ {n me mi : ℕ}, LinearTrustRegionMethod n me mi → ℕ → Matrix (Fin n) (Fin n) ℝ)

#check (_root_.LinearTrustRegionMethod.acceptanceRatio :
  ∀ {n me mi : ℕ}, LinearTrustRegionMethod n me mi → ℕ → ℝ)

#check (_root_.LinearTrustRegionMethod.iterate_one_eq :
  ∀ {n me mi : ℕ} (method : LinearTrustRegionMethod n me mi),
    method.iterate 1 = method.initialState.iterate)

#check (_root_.LinearTrustRegionMethod.radius_one_eq :
  ∀ {n me mi : ℕ} (method : LinearTrustRegionMethod n me mi),
    method.radius 1 = method.initialState.radius)

#check (_root_.LinearTrustRegionMethod.hessianApproximation_one_eq :
  ∀ {n me mi : ℕ} (method : LinearTrustRegionMethod n me mi),
    method.hessianApproximation 1 = method.initialState.hessianApproximation)

#check (_root_.LinearTrustRegionMethod.feasible_stage :
  ∀ {n me mi : ℕ} (method : LinearTrustRegionMethod n me mi) (k : ℕ),
    method.active k → method.iterate k ∈ method.problem.feasibleSet)

#check (_root_.LinearTrustRegionMethod.stageSubproblem_direction_mem_stageFeasible :
  ∀ {n me mi : ℕ} (method : LinearTrustRegionMethod n me mi) (k : ℕ),
    method.direction k ∈ LinearTrustRegion.feasibleSteps method.problem (method.stageState k))

#check (_root_.LinearTrustRegionMethod.stageState_succ_iterate_eq :
  ∀ {n me mi : ℕ} (method : LinearTrustRegionMethod n me mi) (k : ℕ),
    method.active k → ¬ method.stageStops k →
      method.iterate (k + 1) =
        LinearTrustRegion.nextIterate (method.stageState k) (method.direction k)
          (method.acceptanceRatio k))

#check (_root_.LinearTrustRegionMethod.stageState_succ_radius_eq :
  ∀ {n me mi : ℕ} (method : LinearTrustRegionMethod n me mi) (k : ℕ),
    method.active k → ¬ method.stageStops k →
      method.radius (k + 1) =
        LinearTrustRegion.nextRadius (method.stageState k) (method.direction k)
          (method.acceptanceRatio k))

#check (_root_.LinearTrustRegionMethod.hessianApproximation_succ_spec :
  ∀ {n me mi : ℕ} (method : LinearTrustRegionMethod n me mi) (k : ℕ),
    method.active k → ¬ method.stageStops k →
      method.hessianUpdateRule k (method.hessianApproximation k)
        (method.hessianApproximation (k + 1)))
