/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter04.Exercise_4_2
import Mathlib.Tactic.Recall

open Filter Topology
section
local notation "Point" => EuclideanSpace ℝ (Fin 2)

-- S-018-L70
#check @_root_.exercise42QuadraticInitialGradient_hasGradientAt
example :
    HasGradientAt exercise42QuadraticObjective
      exercise42QuadraticInitialGradient exercise42InitialPoint := by
  apply _root_.exercise42QuadraticInitialGradient_hasGradientAt <;> assumption

-- S-018-L74
#check @_root_.exercise42QuadraticInitialDirection_eq
example :
    exercise42QuadraticInitialDirection = -exercise42QuadraticInitialGradient := by
  apply _root_.exercise42QuadraticInitialDirection_eq <;> assumption

-- S-018-L80
#check @_root_.exercise42QuadraticFirstStep_exactLineSearch
example :
    IsExactLineSearchStepOnNonnegativeRay
      exercise42QuadraticObjective exercise42InitialPoint
      exercise42QuadraticInitialDirection exercise42QuadraticFirstStep := by
  apply _root_.exercise42QuadraticFirstStep_exactLineSearch <;> assumption

-- S-018-L86
#check @_root_.exercise42QuadraticFirstIterate_eq
example :
    exercise42QuadraticFirstIterate =
      exercise42InitialPoint +
        exercise42QuadraticFirstStep • exercise42QuadraticInitialDirection := by
  apply _root_.exercise42QuadraticFirstIterate_eq <;> assumption

-- S-018-L92
#check @_root_.exercise42QuadraticSecondGradient_hasGradientAt
example :
    HasGradientAt exercise42QuadraticObjective
      exercise42QuadraticSecondGradient exercise42QuadraticFirstIterate := by
  apply _root_.exercise42QuadraticSecondGradient_hasGradientAt <;> assumption

-- S-018-L99
#check @_root_.exercise42QuadraticFirstBeta_eq
example :
    exercise42QuadraticFirstBeta =
      fletcherReevesCoefficient
        exercise42QuadraticInitialGradient exercise42QuadraticSecondGradient := by
  apply _root_.exercise42QuadraticFirstBeta_eq <;> assumption

-- S-018-L105
#check @_root_.exercise42QuadraticSecondDirection_eq
example :
    exercise42QuadraticSecondDirection =
      -exercise42QuadraticSecondGradient +
        exercise42QuadraticFirstBeta • exercise42QuadraticInitialDirection := by
  apply _root_.exercise42QuadraticSecondDirection_eq <;> assumption

-- S-018-L111
#check @_root_.exercise42QuadraticSecondStep_exactLineSearch
example :
    IsExactLineSearchStepOnNonnegativeRay
      exercise42QuadraticObjective exercise42QuadraticFirstIterate
      exercise42QuadraticSecondDirection exercise42QuadraticSecondStep := by
  apply _root_.exercise42QuadraticSecondStep_exactLineSearch <;> assumption

-- S-018-L119
#check @_root_.quadraticFletcherReevesReachesMinimizerFromOrigin
example :
    exercise42QuadraticSecondIterate = exercise42QuadraticMinimizer ∧
      IsMinOn exercise42QuadraticObjective Set.univ exercise42QuadraticMinimizer := by
  apply _root_.quadraticFletcherReevesReachesMinimizerFromOrigin <;> assumption

#check (exercise42QuarticFletcherReevesMethod :
  ConjugateGradientIterativeScheme Point exercise42QuarticObjective)

-- S-018-L171
recall _root_.exercise42QuarticFletcherReeves_hasGradientAt (k : ℕ) :
    HasGradientAt exercise42QuarticObjective
      (exercise42QuarticFletcherReevesMethod.g k)
      (exercise42QuarticFletcherReevesMethod.x k)

-- S-018-L173
recall _root_.exercise42QuarticFletcherReevesDirection_zero :
    exercise42QuarticFletcherReevesMethod.d 0 =
      -exercise42QuarticFletcherReevesMethod.g 0

-- S-018-L176
recall _root_.exercise42QuarticFletcherReevesStep_exactLineSearch (k : ℕ)
    (hk : exercise42QuarticFletcherReevesMethod.g k ≠ 0) :
    IsExactLineSearchStepOnNonnegativeRay exercise42QuarticObjective
      (exercise42QuarticFletcherReevesMethod.x k)
      (exercise42QuarticFletcherReevesMethod.d k)
      (exercise42QuarticFletcherReevesMethod.α k)

-- S-018-L179
recall _root_.exercise42QuarticFletcherReevesIterate_succ (k : ℕ)
    (hk : exercise42QuarticFletcherReevesMethod.g k ≠ 0) :
    exercise42QuarticFletcherReevesMethod.x (k + 1) =
      exercise42QuarticFletcherReevesMethod.x k +
        exercise42QuarticFletcherReevesMethod.α k •
          exercise42QuarticFletcherReevesMethod.d k

-- S-018-L185
recall _root_.exercise42QuarticFletcherReevesDirection_succ (k : ℕ)
    (hk : exercise42QuarticFletcherReevesMethod.g k ≠ 0)
    (hkNext : exercise42QuarticFletcherReevesMethod.g (k + 1) ≠ 0) :
    exercise42QuarticFletcherReevesMethod.d (k + 1) =
      -exercise42QuarticFletcherReevesMethod.g (k + 1) +
        exercise42QuarticFletcherReevesMethod.β k •
          exercise42QuarticFletcherReevesMethod.d k

-- S-018-L194
#check @_root_.exercise42QuarticFletcherReevesGradient_zero
example :
    exercise42QuarticFletcherReevesMethod.g 0 = !₂[-(4 : ℝ), 0] := by
  apply _root_.exercise42QuarticFletcherReevesGradient_zero <;> assumption

-- S-018-L258
#check @_root_.quarticFletcherReevesConvergesFromOrigin
example :
    Tendsto exercise42QuarticFletcherReevesMethod atTop (𝓝 exercise42QuarticMinimizer) ∧
      IsMinOn exercise42QuarticObjective Set.univ exercise42QuarticMinimizer := by
  apply _root_.quarticFletcherReevesConvergesFromOrigin <;> assumption

end
