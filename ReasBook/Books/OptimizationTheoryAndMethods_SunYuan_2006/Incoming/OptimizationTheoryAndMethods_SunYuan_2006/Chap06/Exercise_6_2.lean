/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Mathlib
import Incoming.OptimizationTheoryAndMethods_SunYuan_2006.Compat
import SunYuanOptimizationTheoryMethods.Chapter06.Theorem_6_1_11
import ReasLib.Optimization.Algorithms.TrustRegion.DiagonalQuadratic

open TrustRegion

/- OptimizationTheoryAndMethods_SunYuan_2006:Chap06/Exercise_6_2.lean
For the quadratic f(x) = x₀² / 2 + x₁² starting at (1, 1), compute the dogleg
and double-dogleg first iterates at radii 1 and 5 / 4. At radius 1 the methods
share the first iterate. For each radius the second double-dogleg iterate
reaches the origin by a feasible Newton step in the recentered subproblem.
-/
#check (_root_.TrustRegion.DiagonalQuadratic.firstIterate_radiusOne :
    let P := DiagonalQuadratic.initialRadiusOne
    P.cauchyPointScale = 1 ∧
      DiagonalQuadratic.firstPointRadiusOne = DiagonalQuadratic.start + P.gradientBoundaryStep)

#check (_root_.TrustRegion.DiagonalQuadratic.point :
    ∀ (a b : ℝ), EuclideanSpace ℝ (Fin 2))

#check (_root_.TrustRegion.DiagonalQuadratic.objective :
    ∀ (x : EuclideanSpace ℝ (Fin 2)), ℝ)

#check (_root_.TrustRegion.DiagonalQuadratic.origin : EuclideanSpace ℝ (Fin 2))

#check (_root_.TrustRegion.DiagonalQuadratic.gradient :
    ∀ (x : EuclideanSpace ℝ (Fin 2)), EuclideanSpace ℝ (Fin 2))

#check (_root_.TrustRegion.DiagonalQuadratic.start : EuclideanSpace ℝ (Fin 2))

#check (_root_.TrustRegion.DiagonalQuadratic.hessian : Matrix (Fin 2) (Fin 2) ℝ)

#check (_root_.TrustRegion.DiagonalQuadratic.hessian_symm :
    DiagonalQuadratic.hessian.IsSymm)

#check (_root_.TrustRegion.DiagonalQuadratic.hessian_posDef :
    DiagonalQuadratic.hessian.PosDef)

#check (_root_.TrustRegion.DiagonalQuadratic.subproblemAt :
    ∀ (x : EuclideanSpace ℝ (Fin 2)) (Δ : ℝ) (hΔ : 0 < Δ), TrustRegionSubproblem 2)

#check (_root_.TrustRegion.DiagonalQuadratic.firstPointRadiusOne : EuclideanSpace ℝ (Fin 2))

#check (_root_.TrustRegion.DiagonalQuadratic.doglegFirstPointRadiusFiveQuarters : EuclideanSpace ℝ (Fin 2))

#check (_root_.TrustRegion.DiagonalQuadratic.doubleDoglegFirstPointRadiusFiveQuarters : EuclideanSpace ℝ (Fin 2))

#check (_root_.TrustRegion.DiagonalQuadratic.initialRadiusOne : TrustRegionSubproblem 2)

#check (_root_.TrustRegion.DiagonalQuadratic.initialRadiusFiveQuarters : TrustRegionSubproblem 2)

#check (_root_.TrustRegion.DiagonalQuadratic.initialRadiusOne_posDef :
    DiagonalQuadratic.initialRadiusOne.hessianApprox.PosDef)

#check (_root_.TrustRegion.DiagonalQuadratic.initialRadiusFiveQuarters_posDef :
    DiagonalQuadratic.initialRadiusFiveQuarters.hessianApprox.PosDef)

#check (_root_.TrustRegion.DiagonalQuadratic.nextRadiusOne : TrustRegionSubproblem 2)

#check (_root_.TrustRegion.DiagonalQuadratic.nextRadiusFiveQuarters :
    TrustRegionSubproblem 2)

#check (_root_.TrustRegion.DiagonalQuadratic.nextRadiusOne_posDef :
    DiagonalQuadratic.nextRadiusOne.hessianApprox.PosDef)

#check (_root_.TrustRegion.DiagonalQuadratic.nextRadiusFiveQuarters_posDef :
    DiagonalQuadratic.nextRadiusFiveQuarters.hessianApprox.PosDef)

#check (_root_.TrustRegion.DiagonalQuadratic.point_norm_sq :
    ∀ (a b : ℝ), ‖DiagonalQuadratic.point a b‖ ^ (2 : ℕ) = a ^ (2 : ℕ) + b ^ (2 : ℕ))

#check (_root_.TrustRegion.DiagonalQuadratic.start_gradient_norm :
    ‖DiagonalQuadratic.gradient DiagonalQuadratic.start‖ = Real.sqrt 5)

#check (_root_.TrustRegion.DiagonalQuadratic.start_gradientCurvature_eq :
    ∀ (Δ : ℝ) (hΔ : 0 < Δ),
      (DiagonalQuadratic.subproblemAt DiagonalQuadratic.start Δ hΔ).gradientCurvature = 9)

#check (_root_.TrustRegion.DiagonalQuadratic.inv_hessian_mulVec_gradient :
    ∀ (x : EuclideanSpace ℝ (Fin 2)),
      (DiagonalQuadratic.hessian⁻¹).mulVec (DiagonalQuadratic.gradient x).ofLp = x.ofLp)

#check (_root_.TrustRegion.DiagonalQuadratic.subproblemAt_posDef :
    ∀ (x : EuclideanSpace ℝ (Fin 2)) (Δ : ℝ) (hΔ : 0 < Δ),
      (DiagonalQuadratic.subproblemAt x Δ hΔ).hessianApprox.PosDef)

#check (_root_.TrustRegion.DiagonalQuadratic.initialRadiusOne_firstStepData :
    let P := DiagonalQuadratic.initialRadiusOne
    P.cauchyPointScale = 1 ∧
      P.gradientBoundaryStep =
        DiagonalQuadratic.point (-(1 : ℝ) / Real.sqrt 5) (-(2 : ℝ) / Real.sqrt 5))

#check (_root_.TrustRegion.DiagonalQuadratic.initialRadiusFiveQuarters_cauchyData :
    let P := DiagonalQuadratic.initialRadiusFiveQuarters
    P.cauchyPointScale = (4 : ℝ) * Real.sqrt 5 / 9 ∧
      P.cauchyPoint = DiagonalQuadratic.point (-(5 : ℝ) / 9) (-(10 : ℝ) / 9))

#check (_root_.TrustRegion.DiagonalQuadratic.newtonStep_eq_negCenter :
    ∀ (x : EuclideanSpace ℝ (Fin 2)) (Δ : ℝ) (hΔ : 0 < Δ),
    let P := DiagonalQuadratic.subproblemAt x Δ hΔ
    P.newtonStep (DiagonalQuadratic.subproblemAt_posDef x Δ hΔ).isUnit = -x)

#check (_root_.TrustRegion.DiagonalQuadratic.initialRadiusFiveQuarters_gamma_eq :
    let P := DiagonalQuadratic.initialRadiusFiveQuarters
    P.doubleDoglegGamma (DiagonalQuadratic.initialRadiusFiveQuarters_posDef.isUnit)
      = (25 : ℝ) / 27)

#check (_root_.TrustRegion.DiagonalQuadratic.negCenter_mem_feasibleSet_of_norm_le :
    ∀ (x : EuclideanSpace ℝ (Fin 2)) (Δ : ℝ) (hΔ : 0 < Δ) (hx : ‖x‖ ≤ Δ),
    let P := DiagonalQuadratic.subproblemAt x Δ hΔ
    (-x) ∈ P.feasibleSet)

#check (_root_.TrustRegion.DiagonalQuadratic.dogleg_firstIterate_radiusFiveQuarters :
    let P := DiagonalQuadratic.initialRadiusFiveQuarters
    P.cauchyPointScale < 1 ∧
      ∃ θ ∈ Set.Icc (0 : ℝ) 1,
        DiagonalQuadratic.doglegFirstPointRadiusFiveQuarters =
          DiagonalQuadratic.start +
            P.doglegPath
              (DiagonalQuadratic.initialRadiusFiveQuarters_posDef.isUnit)
              (1 + θ) ∧
          dist DiagonalQuadratic.start
            DiagonalQuadratic.doglegFirstPointRadiusFiveQuarters = P.radius)

#check (_root_.TrustRegion.DiagonalQuadratic.doubleDogleg_firstIterate_radiusFiveQuarters :
    let P := DiagonalQuadratic.initialRadiusFiveQuarters
    P.cauchyPointScale < 1 ∧
      ∃ θ ∈ Set.Icc (0 : ℝ) 1,
        DiagonalQuadratic.doubleDoglegFirstPointRadiusFiveQuarters =
          DiagonalQuadratic.start +
            P.doubleDoglegPath
              (DiagonalQuadratic.initialRadiusFiveQuarters_posDef.isUnit)
              (P.doubleDoglegGamma
              (DiagonalQuadratic.initialRadiusFiveQuarters_posDef.isUnit))
              (1 + θ) ∧
          dist DiagonalQuadratic.start
            DiagonalQuadratic.doubleDoglegFirstPointRadiusFiveQuarters = P.radius)

#check (_root_.TrustRegion.DiagonalQuadratic.doubleDogleg_secondIterate_radiusOne :
    let P := DiagonalQuadratic.nextRadiusOne
    let hP := DiagonalQuadratic.nextRadiusOne_posDef
    P.newtonStep (hP.isUnit) ∈ P.feasibleSet ∧
      DiagonalQuadratic.firstPointRadiusOne +
          P.newtonStep (hP.isUnit) =
        DiagonalQuadratic.origin)

#check (_root_.TrustRegion.DiagonalQuadratic.doubleDogleg_secondIterate_radiusFiveQuarters :
    let P := DiagonalQuadratic.nextRadiusFiveQuarters
    let hP := DiagonalQuadratic.nextRadiusFiveQuarters_posDef
    P.newtonStep (hP.isUnit) ∈ P.feasibleSet ∧
      DiagonalQuadratic.doubleDoglegFirstPointRadiusFiveQuarters +
          P.newtonStep (hP.isUnit) =
        DiagonalQuadratic.origin)
