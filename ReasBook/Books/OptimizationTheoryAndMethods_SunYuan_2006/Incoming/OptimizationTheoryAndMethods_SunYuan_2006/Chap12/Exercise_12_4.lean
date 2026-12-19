/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import ReasLib.Optimization.Problems.WilsonHanPowell.Relaxation

open ReasLib.Optimization.WilsonHanPowellSubproblem.Relaxation
open ReasLib.Optimization.Constraints (mixedConstraintSet)

/- OptimizationTheoryAndMethods_SunYuan_2006:Chap12/Exercise_12_4.lean
The SQP relaxation adds a scalar `θ ∈ [0, 1]` to the direction `d`. Its
objective is `gᵀ d + (1 / 2) dᵀ B d + σ (1 - θ)^2`, and its linearized
constraint vector is `Aᵀ d + θ c`. The explicit bound `eqCount ≤ m` specifies
the split between equality and inequality constraints in the augmented model.
The exercise also asks to discuss the extreme case `θ(σ) = 0` for all `σ > 0`.
-/
#check (_root_.ReasLib.Optimization.WilsonHanPowellSubproblem.Relaxation.theta_le_of_isSolution :
  ∀ {n m : ℕ} (eqCount : ℕ) (hEqCount : eqCount ≤ m)
    (c : EuclideanSpace ℝ (Fin m)) (g : EuclideanSpace ℝ (Fin n))
    (A : Matrix (Fin n) (Fin m) ℝ) (B : Matrix (Fin n) (Fin n) ℝ)
    (d : ℝ → EuclideanSpace ℝ (Fin n)) (θ : ℝ → ℝ) {σ₁ σ₂ : ℝ},
    σ₁ ≤ σ₂ →
    (augment eqCount hEqCount c g A B σ₁).IsSolution (toDirection (d σ₁, θ σ₁)) →
    (augment eqCount hEqCount c g A B σ₂).IsSolution (toDirection (d σ₂, θ σ₂)) →
    θ σ₁ ≤ θ σ₂)

#check (_root_.ReasLib.Optimization.WilsonHanPowellSubproblem.Relaxation.augment_isSolution_iff :
  ∀ {n m : ℕ} (eqCount : ℕ) (hEqCount : eqCount ≤ m)
    (c : EuclideanSpace ℝ (Fin m)) (g : EuclideanSpace ℝ (Fin n))
    (A : Matrix (Fin n) (Fin m) ℝ) (B : Matrix (Fin n) (Fin n) ℝ)
    (σ : ℝ) (z : EuclideanSpace ℝ (Fin n) × ℝ),
    (augment eqCount hEqCount c g A B σ).IsSolution (toDirection z) ↔
      (z.2 ∈ Set.Icc (0 : ℝ) 1 ∧ constraintValue c A z.1 z.2 ∈ mixedConstraintSet eqCount) ∧
        IsMinOn (objective g B σ) (feasibleSet eqCount c A) z)
