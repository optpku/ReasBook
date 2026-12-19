/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Incoming.OptimizationTheoryAndMethods_SunYuan_2006.Compat
import SunYuanOptimizationTheoryMethods.Chapter05.Theorem_5_4_9.Update
import SunYuanOptimizationTheoryMethods.Chapter05.Theorem_5_4_9.Convergence
import ReasLib.Optimization.QuasiNewton.Iteration

universe u

/- OptimizationTheoryAndMethods_SunYuan_2006:Chap05/Theorem_5_4_9/Iteration.lean
The Jacobian-side quasi-Newton trajectory records the step equation (5.4.38) and the
set-valued Jacobian update (5.4.39).
-/
#check (@_root_.JacobianQuasiNewtonIteration.{u} :
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E],
    Set E → (E → E) → Set (E × (E →L[ℝ] E)) → JacobianUpdateFunction E →
      E → (E →L[ℝ] E) → Type u)

#check (@_root_.JacobianQuasiNewtonSmallStartConvergence.{u} :
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E],
    Set E → (E → E) → Set (E × (E →L[ℝ] E)) → JacobianUpdateFunction E →
      E → E → (E →L[ℝ] E) → Prop)

#check (@_root_.JacobianQuasiNewtonSmallStartConvergence.nonempty_iteration.{u} :
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {D : Set E} {F : E → E} {domU : Set (E × (E →L[ℝ] E))}
    {U : JacobianUpdateFunction E} {xStar x0 : E} {B0 : E →L[ℝ] E},
    JacobianQuasiNewtonSmallStartConvergence D F domU U xStar x0 B0 →
      Nonempty (JacobianQuasiNewtonIteration D F domU U x0 B0))

#check (@_root_.JacobianQuasiNewtonSmallStartConvergence.to_exists_and_forall.{u} :
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {D : Set E} {F : E → E} {domU : Set (E × (E →L[ℝ] E))}
    {U : JacobianUpdateFunction E} {xStar x0 : E} {B0 : E →L[ℝ] E},
    JacobianQuasiNewtonSmallStartConvergence D F domU U xStar x0 B0 →
      Nonempty (JacobianQuasiNewtonIteration D F domU U x0 B0) ∧
        ∀ A : JacobianQuasiNewtonIteration D F domU U x0 B0,
          LinearlyConvergesTo A.x xStar)
