/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter03.Theorem_3_5_9
import SunYuanOptimizationTheoryMethods.Chapter03.Theorem_3_5_9.Goldfarb

-- The Goldfarb trial (3.5.44) uses x + a • s + a^2 • d. The former
-- draft used the reversed powers from (3.5.29). For scaled directions the
-- comparison hypotheses follow from the least-eigenvalue prescription.
#check @Goldfarb.Run.of_scaled

open Filter Topology

section

variable {n : ℕ} {D : Set (EuclideanSpace ℝ (Fin n))} {f : EuclideanSpace ℝ (Fin n) → ℝ}
  {x₀ : EuclideanSpace ℝ (Fin n)} {x s d : ℕ → EuclideanSpace ℝ (Fin n)}
  {γ ρ c : ℝ} {i : ℕ → ℕ}
  (R : Goldfarb.Run D f γ ρ x₀ x s d i c)

include R

-- S-012-L86
theorem negativeCurvatureLineSearchMethod_tendsto_of_finiteStationaryPoints
    (h : Set.Finite (negativeCurvatureStationaryPointsInLevelSet D f x₀)) :
    ∃ y ∈ negativeCurvatureLevelSet D f x₀, Tendsto x atTop (𝓝 y) := R.tendsto_of_finite h

-- S-012-L94
theorem negativeCurvatureLineSearchMethod_limit_stationary {y : EuclideanSpace ℝ (Fin n)}
    (ht : Tendsto x atTop (𝓝 y)) : IsStationaryPoint f y := R.stationary_of_limit ht

theorem negativeCurvatureLineSearchMethod_tendsto_to_stationaryPoint_of_finiteStationaryPoints
    (h : Set.Finite (negativeCurvatureStationaryPointsInLevelSet D f x₀)) :
    ∃ y ∈ negativeCurvatureLevelSet D f x₀, Tendsto x atTop (𝓝 y) ∧ IsStationaryPoint f y := by
  obtain ⟨y,hy,ht⟩ := R.tendsto_of_finite h
  exact ⟨y,hy,ht,R.stationary_of_limit ht⟩

-- S-012-L126
theorem hasPositiveSemidefiniteHessianAt_limit_of_negativeCurvatureLineSearchMethod
    {y : EuclideanSpace ℝ (Fin n)} (ht : Tendsto x atTop (𝓝 y)) :
    HasPositiveSemidefiniteHessianAt f y := R.semidefinite_of_limit ht

-- S-012-L136
theorem hessianAt_hasZeroEigenvalue_at_limit_of_negativeCurvatureLineSearchMethod
    {y : EuclideanSpace ℝ (Fin n)} (ht : Tendsto x atTop (𝓝 y))
    (hi : Set.Infinite {k : ℕ | ¬ HasPositiveSemidefiniteHessianAt f (x k)}) :
    Module.End.HasEigenvalue (hessianAt f y).toLinearMap 0 := R.singular_of_limit ht hi

end
