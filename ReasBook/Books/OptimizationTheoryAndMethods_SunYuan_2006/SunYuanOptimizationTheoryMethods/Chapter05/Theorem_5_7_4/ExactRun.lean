/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter05.Algorithm_5_7_2

noncomputable section

section

variable {n : ℕ}

/-- A source-facing exact L-BFGS run for Theorem 5.7.4. This keeps the stagewise data of
Algorithm 5.7.2 at every iterate and avoids the positive-tolerance frozen-tail convention of the
auxiliary owner `LBFGSMethod`, which is unsuitable for the textbook convergence theorem. -/
structure ExactLBFGSMethod (f : EuclideanSpace ℝ (Fin n) → ℝ) where
  x0 : EuclideanSpace ℝ (Fin n)
  H0 : Matrix (Fin n) (Fin n) ℝ
  m : ℕ
  x : ℕ → EuclideanSpace ℝ (Fin n)
  g : ℕ → EuclideanSpace ℝ (Fin n)
  d : ℕ → EuclideanSpace ℝ (Fin n)
  α : ℕ → ℝ
  s : ℕ → EuclideanSpace ℝ (Fin n)
  y : ℕ → EuclideanSpace ℝ (Fin n)
  rho : ℝ
  sigma : ℝ
  wolfeParameters : WolfePowellParameters rho sigma
  x_zero : x 0 = x0
  H0_posDef : H0.PosDef
  hasGradientAt : ∀ k : ℕ, HasGradientAt f (g k) (x k)
  direction_eq :
    ∀ k : ℕ,
      d k =
        -LBFGS.twoLoop
          (LBFGS.initialMatrix H0 s y k).toEuclideanLin
          (g k)
          (LBFGS.historyWindow s y m k)
  stepSize_pos : ∀ k : ℕ, 0 < α k
  update :
    ∀ k : ℕ, x (k + 1) = x k + α k • d k
  armijo :
    ∀ k : ℕ,
      f (x k + α k • d k) ≤ f (x k) + rho * α k * inner ℝ (g k) (d k)
  curvature :
    ∀ k : ℕ,
      sigma * inner ℝ (g k) (d k) ≤ inner ℝ (g (k + 1)) (d k)
  step_eq :
    ∀ k : ℕ, s k = x (k + 1) - x k
  gradientDifference_eq :
    ∀ k : ℕ, y k = g (k + 1) - g k
  curvatureCondition :
    ∀ k : ℕ, satisfiesCurvatureCondition (s k) (y k)

/-- An exact L-BFGS run can be used as its iterate sequence `x`. -/
instance {f : EuclideanSpace ℝ (Fin n) → ℝ} :
    CoeFun (ExactLBFGSMethod f) (fun _ ↦ ℕ → EuclideanSpace ℝ (Fin n)) where
  coe A := A.x

/-- A chapter-level `LBFGSMethod` whose stopping test never triggers gives an exact L-BFGS run
in the sense used by Theorem 5.7.4. -/
def LBFGSMethod.toExactLBFGSMethod
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (A : LBFGSMethod n f)
    (hActive : ∀ k : ℕ, A.ε < ‖A.g k‖) :
    ExactLBFGSMethod f where
  x0 := A.x0
  H0 := A.H0
  m := A.m
  x := A.x
  g := A.g
  d := A.d
  α := A.α
  s := A.s
  y := A.y
  rho := A.rho
  sigma := A.sigma
  wolfeParameters := A.wolfeParameters
  x_zero := A.x_zero
  H0_posDef := A.H0_posDef
  hasGradientAt := A.hasGradientAt
  direction_eq := fun k ↦ A.direction_eq k (hActive k)
  stepSize_pos := fun k ↦ A.stepSize_pos k (hActive k)
  update := fun k ↦ A.update k (hActive k)
  armijo := fun k ↦ A.armijo k (hActive k)
  curvature := fun k ↦ A.curvature k (hActive k)
  step_eq := fun k ↦ A.step_eq k (hActive k)
  gradientDifference_eq := fun k ↦ A.gradientDifference_eq k (hActive k)
  curvatureCondition := fun k ↦ A.curvatureCondition k (hActive k)

@[simp] theorem LBFGSMethod.toExactLBFGSMethod_apply
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (A : LBFGSMethod n f)
    (hActive : ∀ k : ℕ, A.ε < ‖A.g k‖) (k : ℕ) :
    A.toExactLBFGSMethod hActive k = A k :=
  rfl

end
