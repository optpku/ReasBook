/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

module

public import ReasLib.Optimization.Algorithms.TrustRegion.LinearConstraints

/-
OptimizationTheoryAndMethods_SunYuan_2006:Chap13/LinearTrustRegion.lean
Algorithm 13.2.1 specifies a linearly constrained trust-region method with a coordinate ℓ∞
radius test, a Euclidean stopping test, the acceptance ratio from (13.2.8), and the Step 2–5
transition laws.
-/
#check (_root_.LinearTrustRegionMethod : ℕ → ℕ → ℕ → Type)

#check (_root_.LinearTrustRegionProblem : ℕ → ℕ → ℕ → Type)
#check (_root_.LinearTrustRegionProblem.equalityValues : ∀ {n me mi : ℕ},
  LinearTrustRegionProblem n me mi → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin me))
#check (_root_.LinearTrustRegionProblem.inequalityValues : ∀ {n me mi : ℕ},
  LinearTrustRegionProblem n me mi → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin mi))
#check (_root_.LinearTrustRegionProblem.feasibleSet : ∀ {n me mi : ℕ},
  LinearTrustRegionProblem n me mi → Set (EuclideanSpace ℝ (Fin n)))
#check (_root_.LinearTrustRegionProblem.mem_feasibleSet_iff : ∀ {n me mi : ℕ}
    (problem : LinearTrustRegionProblem n me mi) (x : EuclideanSpace ℝ (Fin n)),
  x ∈ problem.feasibleSet ↔
    problem.equalityValues x = problem.equalityRhs ∧
      ∀ i : Fin mi, problem.inequalityRhs i ≤ problem.inequalityValues x i)
#check (_root_.EuclideanSpace.lInfNorm : ∀ {n : ℕ}, EuclideanSpace ℝ (Fin n) → ℝ)

#check (_root_.LinearTrustRegionState : ℕ → Type)
#check (_root_.LinearTrustRegion.feasibleSteps : ∀ {n me mi : ℕ},
  LinearTrustRegionProblem n me mi → LinearTrustRegionState n → Set (EuclideanSpace ℝ (Fin n)))
#check (_root_.LinearTrustRegion.mem_feasibleSteps_iff : ∀ {n me mi : ℕ}
    (problem : LinearTrustRegionProblem n me mi) (state : LinearTrustRegionState n)
    (d : EuclideanSpace ℝ (Fin n)),
  d ∈ LinearTrustRegion.feasibleSteps problem state ↔
    state.iterate + d ∈ problem.feasibleSet ∧ EuclideanSpace.lInfNorm d ≤ state.radius)
#check (_root_.LinearTrustRegion.model : ∀ {n me mi : ℕ},
  LinearTrustRegionProblem n me mi → LinearTrustRegionState n →
    EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
#check (_root_.LinearTrustRegionSubproblemSolution : ∀ {n me mi : ℕ},
  LinearTrustRegionProblem n me mi → LinearTrustRegionState n → Type)
#check (_root_.LinearTrustRegionSubproblemSolution.direction_mem_stageFeasible :
  ∀ {n me mi : ℕ} {problem : LinearTrustRegionProblem n me mi} {state : LinearTrustRegionState n}
    (subproblem : LinearTrustRegionSubproblemSolution problem state),
    subproblem.direction ∈ LinearTrustRegion.feasibleSteps problem state)

#check (_root_.LinearTrustRegion.actualReduction : ∀ {n me mi : ℕ},
  LinearTrustRegionProblem n me mi → LinearTrustRegionState n → EuclideanSpace ℝ (Fin n) → ℝ)
#check (_root_.LinearTrustRegion.predictedReduction : ∀ {n me mi : ℕ}
    (problem : LinearTrustRegionProblem n me mi) (state : LinearTrustRegionState n),
  LinearTrustRegionSubproblemSolution problem state → ℝ)
#check (_root_.LinearTrustRegion.acceptanceRatio : ∀ {n me mi : ℕ}
    (problem : LinearTrustRegionProblem n me mi) (state : LinearTrustRegionState n),
  LinearTrustRegionSubproblemSolution problem state → ℝ)
#check (_root_.LinearTrustRegion.nextIterate : ∀ {n : ℕ},
  LinearTrustRegionState n → EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n))
#check (_root_.LinearTrustRegion.nextRadius : ∀ {n : ℕ},
  LinearTrustRegionState n → EuclideanSpace ℝ (Fin n) → ℝ → ℝ)

#check (_root_.LinearTrustRegionMethod.problemCoe : ∀ {n me mi : ℕ},
  Coe (LinearTrustRegionMethod n me mi) (LinearTrustRegionProblem n me mi))
#check (_root_.LinearTrustRegionMethod.stageSubproblem_direction_mem_stageFeasible :
  ∀ {n me mi : ℕ} (method : LinearTrustRegionMethod n me mi) (k : ℕ),
    (method.stageSubproblem k).direction ∈
      LinearTrustRegion.feasibleSteps method.problem (method.stageState k))
#check (_root_.LinearTrustRegionMethod.stageState_succ_iterate_eq :
  ∀ {n me mi : ℕ} (method : LinearTrustRegionMethod n me mi)
    (k : ℕ), method.active k → ¬ method.stageStops k →
    (method.stageState (k + 1)).iterate =
      LinearTrustRegion.nextIterate (method.stageState k) (method.stageSubproblem k).direction
        (LinearTrustRegion.acceptanceRatio method.problem (method.stageState k)
          (method.stageSubproblem k)))
#check (_root_.LinearTrustRegionMethod.stageState_succ_radius_eq :
  ∀ {n me mi : ℕ} (method : LinearTrustRegionMethod n me mi)
    (k : ℕ), method.active k → ¬ method.stageStops k →
    (method.stageState (k + 1)).radius =
      LinearTrustRegion.nextRadius (method.stageState k) (method.stageSubproblem k).direction
        (LinearTrustRegion.acceptanceRatio method.problem (method.stageState k)
          (method.stageSubproblem k)))
