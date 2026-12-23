/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import ReasLib.Optimization.LinearProgramming.CentralPath
import ReasLib.Optimization.LinearProgramming.PrimalBarrier
import ReasLib.Optimization.LinearProgramming.CentralPath.Existence

open Matrix LinearProgramming

-- Domain-style sampling for this file:
-- * primary domain: linear-program primal-dual interior-point central-path data
-- * sampled Chapter 9 owners:
--   - `PrimalDual.State`, `EuclideanSpace.IsStrictlyPositive`, and `LinearProgramming.strictlyFeasibleSet`
--     from the shared Euclidean and linear programming modules
--   - the residual-map formulation `residualCentralPath` from `Definition_9_7_extra_2`
-- * owner decision:
--   - core/canonical owner: `LinearProgramming.strictlyFeasibleSet A b c` on `PrimalDual.State n m`
--   - source-facing bridge here: `IsCentralPathPoint A b c τ point`
-- * primitive data already owned upstream: affine primal-dual feasibility and strict positivity
-- * derived data added here: the constant complementarity condition `x i * s i = τ`

/- OptimizationTheoryAndMethods_SunYuan_2006:Chap09/Definition_9_7_extra_1.lean
The central path is the set of primal-dual-slack triples on a positive-parameter central fiber.
-/
#check (_root_.LinearProgramming.centralPath :
    ∀ {n m : ℕ},
    Matrix (Fin m) (Fin n) ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) →
      Set (PrimalDual.State n m))

#check (_root_.LinearProgramming.IsCentralPathPoint :
    ∀ {n m : ℕ},
    Matrix (Fin m) (Fin n) ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) →
      ℝ → PrimalDual.State n m → Prop)

#check (_root_.LinearProgramming.centralResidualMap :
    ∀ {n m : ℕ},
    Matrix (Fin m) (Fin n) ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) →
      PrimalDual.State n m → PrimalDual.State n m)

#check (_root_.LinearProgramming.centralResidualMap_x_apply :
    ∀ {n m : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (c : EuclideanSpace ℝ (Fin n))
    (point : PrimalDual.State n m) (i : Fin n),
    (centralResidualMap A b c point).x i =
      (A.transpose.mulVec point.lam) i + point.s i - c i)

#check (_root_.LinearProgramming.centralResidualMap_lam_apply :
    ∀ {n m : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (c : EuclideanSpace ℝ (Fin n))
    (point : PrimalDual.State n m) (i : Fin m),
    (centralResidualMap A b c point).lam i =
      (A.mulVec point.x) i - b i)

#check (_root_.LinearProgramming.centralResidualMap_s_apply :
    ∀ {n m : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (c : EuclideanSpace ℝ (Fin n))
    (point : PrimalDual.State n m) (i : Fin n),
    (centralResidualMap A b c point).s i = point.x i * point.s i)

#check (_root_.LinearProgramming.mem_centralPath_iff :
    ∀ {n m : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (c : EuclideanSpace ℝ (Fin n))
    (point : PrimalDual.State n m),
    point ∈ centralPath A b c ↔ ∃ τ > 0, IsCentralPathPoint A b c τ point)

#check (_root_.LinearProgramming.centralPathPoint_eq :
    ∀ {n m : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (c : EuclideanSpace ℝ (Fin n))
    (τ : ℝ) (p q : PrimalDual.State n m),
    Function.Injective A.transpose.mulVec →
      IsCentralPathPoint A b c τ p → IsCentralPathPoint A b c τ q → p = q)

#check (_root_.LinearProgramming.primalFeasibleSlice :
    ∀ {n m : ℕ},
    Matrix (Fin m) (Fin n) ℝ → EuclideanSpace ℝ (Fin m) → Set (EuclideanSpace ℝ (Fin n)))

#check (_root_.LinearProgramming.primalBarrierObjective :
    ∀ {n : ℕ}, ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)

#check (_root_.LinearProgramming.exists_primalBarrierMinimizer :
    ∀ {n m : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (c : EuclideanSpace ℝ (Fin n))
    {τ : ℝ} {z0 : PrimalDual.State n m},
    z0 ∈ strictlyFeasibleSet A b c → 0 < τ → ∃ xτ : EuclideanSpace ℝ (Fin n),
      A.mulVec xτ = b ∧
        EuclideanSpace.IsStrictlyPositive xτ ∧
        IsMinOn (primalBarrierObjective τ c) (primalFeasibleSlice A b) xτ)

#check (_root_.LinearProgramming.hasLineDerivAt_primalBarrierObjective :
    ∀ {n : ℕ} {τ : ℝ} (c : EuclideanSpace ℝ (Fin n)) {x d : EuclideanSpace ℝ (Fin n)},
    EuclideanSpace.IsStrictlyPositive x → HasLineDerivAt ℝ (primalBarrierObjective τ c)
      (((fun i ↦ c i - τ / x i) ⬝ᵥ d)) x d)

#check (_root_.LinearProgramming.barrierReducedCost_orthogonalKernel_of_isMinOn :
    ∀ {n m : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (c : EuclideanSpace ℝ (Fin n))
    {τ : ℝ} {xτ : EuclideanSpace ℝ (Fin n)},
    A.mulVec xτ = b → EuclideanSpace.IsStrictlyPositive xτ →
      IsMinOn (primalBarrierObjective τ c) (primalFeasibleSlice A b) xτ → ∀ d : EuclideanSpace ℝ (Fin n), A.mulVec d = 0 → ((fun i ↦ c i - τ / xτ i) ⬝ᵥ d = 0))

#check (_root_.LinearProgramming.exists_centralPathPoint :
    ∀ {n m : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (c : EuclideanSpace ℝ (Fin n)),
    (strictlyFeasibleSet A b c).Nonempty →
      ∀ {τ : ℝ}, 0 < τ → ∃ point : PrimalDual.State n m, IsCentralPathPoint A b c τ point)

#check (_root_.LinearProgramming.existsUnique_centralPathPoint_iff_strictFeasible :
    ∀ {n m : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (c : EuclideanSpace ℝ (Fin n)),
    Function.Injective A.transpose.mulVec →
      ((∀ τ : ℝ, 0 < τ → ∃! point : PrimalDual.State n m, IsCentralPathPoint A b c τ point) ↔
        (strictlyFeasibleSet A b c).Nonempty))

#check (_root_.LinearProgramming.isCentralPathPoint_iff_strictlyFeasible_and_residual_s :
    ∀ {n m : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (c : EuclideanSpace ℝ (Fin n))
    (τ : ℝ) (point : PrimalDual.State n m),
    IsCentralPathPoint A b c τ point ↔
      point ∈ strictlyFeasibleSet A b c ∧
        (∀ i, (centralResidualMap A b c point).s i = τ))
