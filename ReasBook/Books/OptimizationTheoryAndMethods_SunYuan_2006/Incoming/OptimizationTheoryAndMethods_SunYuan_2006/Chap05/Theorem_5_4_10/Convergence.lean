/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Incoming.OptimizationTheoryAndMethods_SunYuan_2006.Compat
import SunYuanOptimizationTheoryMethods.Chapter05.Theorem_5_4_10.Iteration
import ReasLib.Optimization.QuasiNewton.Iteration

universe u

/- OptimizationTheoryAndMethods_SunYuan_2006:Chap05/Theorem_5_4_10/Convergence.lean
For the prescribed starting pair in the small-start setting, the inverse-side convergence
proposition records existence and linear convergence of inverse quasi-Newton runs.
-/
#check (@_root_.InverseJacobianQuasiNewtonSmallStartConvergence.{u} :
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E],
    Set E → (E → E) → Set (E × (E →L[ℝ] E)) → JacobianUpdateFunction E →
      E → E → (E →L[ℝ] E) → Prop)

#check (@_root_.InverseJacobianQuasiNewtonSmallStartConvergence.toJacobian.{u} :
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {D : Set E} {F : E → E} {domU : Set (E × (E →L[ℝ] E))} {U : JacobianUpdateFunction E}
    {xStar x0 : E} {H0 : E →L[ℝ] E}
    (h : InverseJacobianQuasiNewtonSmallStartConvergence D F domU U xStar x0 H0)
    (h_invertible :
      ∀ A : InverseJacobianQuasiNewtonIteration D F domU U x0 H0, ∀ k : ℕ,
        (A.H k).IsInvertible),
    JacobianQuasiNewtonSmallStartConvergence D F (jacobianDomOfInverse domU)
      (jacobianUpdateOfInverse U) xStar x0 H0.inverse)

#check (@_root_.InverseJacobianQuasiNewtonSmallStartConvergence.nonempty_iteration.{u} :
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {D : Set E} {F : E → E} {domU : Set (E × (E →L[ℝ] E))}
    {U : JacobianUpdateFunction E} {xStar x0 : E} {H0 : E →L[ℝ] E}
    (h : InverseJacobianQuasiNewtonSmallStartConvergence D F domU U xStar x0 H0),
    Nonempty (InverseJacobianQuasiNewtonIteration D F domU U x0 H0))

#check (@_root_.InverseJacobianQuasiNewtonSmallStartConvergence.to_exists_and_forall.{u} :
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {D : Set E} {F : E → E} {domU : Set (E × (E →L[ℝ] E))}
    {U : JacobianUpdateFunction E} {xStar x0 : E} {H0 : E →L[ℝ] E}
    (h : InverseJacobianQuasiNewtonSmallStartConvergence D F domU U xStar x0 H0),
    Nonempty (InverseJacobianQuasiNewtonIteration D F domU U x0 H0) ∧
      ∀ A : InverseJacobianQuasiNewtonIteration D F domU U x0 H0,
        LinearlyConvergesTo A.x xStar)
