/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Incoming.OptimizationTheoryAndMethods_SunYuan_2006.Compat
import SunYuanOptimizationTheoryMethods.Chapter05.Theorem_5_4_10.Update
import SunYuanOptimizationTheoryMethods.Chapter05.Theorem_5_4_9.Iteration
import ReasLib.Optimization.QuasiNewton.Iteration

universe u

/- OptimizationTheoryAndMethods_SunYuan_2006:Chap05/Theorem_5_4_10/Iteration.lean
The inverse-Jacobian trajectory records the inverse step (5.4.62) and the set-valued
inverse update. The two conversions preserve the iterates and invert the approximations
at each stage.
-/
#check (@_root_.InverseJacobianQuasiNewtonIteration.{u} :
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E],
    Set E → (E → E) → Set (E × (E →L[ℝ] E)) → JacobianUpdateFunction E →
      E → (E →L[ℝ] E) → Type u)

#check (@_root_.JacobianQuasiNewtonIteration.inverse_inDom.{u} :
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {D : Set E} {F : E → E} {domU : Set (E × (E →L[ℝ] E))} {U : JacobianUpdateFunction E}
    {x0 : E} {B0 : E →L[ℝ] E}
    (A : JacobianQuasiNewtonIteration D F (jacobianDomOfInverse domU)
      (jacobianUpdateOfInverse U) x0 B0) (k : ℕ),
    (A.x k, (A.B k).inverse) ∈ domU)

#check (@_root_.JacobianQuasiNewtonIteration.inverse_step_eq.{u} :
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {D : Set E} {F : E → E} {domU : Set (E × (E →L[ℝ] E))} {U : JacobianUpdateFunction E}
    {x0 : E} {B0 : E →L[ℝ] E}
    (A : JacobianQuasiNewtonIteration D F (jacobianDomOfInverse domU)
      (jacobianUpdateOfInverse U) x0 B0) (k : ℕ),
    A.x (k + 1) = inverseQuasiNewtonNextIterate F (A.x k) ((A.B k).inverse))

#check (@_root_.JacobianQuasiNewtonIteration.inverse_update_mem.{u} :
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {D : Set E} {F : E → E} {domU : Set (E × (E →L[ℝ] E))} {U : JacobianUpdateFunction E}
    {x0 : E} {B0 : E →L[ℝ] E}
    (A : JacobianQuasiNewtonIteration D F (jacobianDomOfInverse domU)
      (jacobianUpdateOfInverse U) x0 B0) (k : ℕ),
    (A.B (k + 1)).inverse ∈ U (A.x k) ((A.B k).inverse))

#check (@_root_.JacobianQuasiNewtonIteration.inverse_stepSpec.{u} :
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {D : Set E} {F : E → E} {domU : Set (E × (E →L[ℝ] E))} {U : JacobianUpdateFunction E}
    {x0 : E} {B0 : E →L[ℝ] E}
    (A : JacobianQuasiNewtonIteration D F (jacobianDomOfInverse domU)
      (jacobianUpdateOfInverse U) x0 B0) (k : ℕ),
    A.x k ∈ D ∧
      (A.x k, (A.B k).inverse) ∈ domU ∧
      A.x (k + 1) = inverseQuasiNewtonNextIterate F (A.x k) ((A.B k).inverse) ∧
      (A.B (k + 1)).inverse ∈ U (A.x k) ((A.B k).inverse))

#check (@_root_.JacobianQuasiNewtonIteration.toInverseIteration.{u} :
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {D : Set E} {F : E → E} {domU : Set (E × (E →L[ℝ] E))} {U : JacobianUpdateFunction E}
    {x0 : E} {H0 : E →L[ℝ] E},
    JacobianQuasiNewtonIteration D F (jacobianDomOfInverse domU)
      (jacobianUpdateOfInverse U) x0 H0.inverse →
    InverseJacobianQuasiNewtonIteration D F domU U x0 H0)

#check (@_root_.InverseJacobianQuasiNewtonIteration.toJacobian.{u} :
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {D : Set E} {F : E → E} {domU : Set (E × (E →L[ℝ] E))} {U : JacobianUpdateFunction E}
    {x0 : E} {H0 : E →L[ℝ] E}
    (A : InverseJacobianQuasiNewtonIteration D F domU U x0 H0)
    (h_invertible : ∀ k : ℕ, (A.H k).IsInvertible),
    JacobianQuasiNewtonIteration D F (jacobianDomOfInverse domU)
      (jacobianUpdateOfInverse U) x0 H0.inverse)

#check (@_root_.InverseJacobianQuasiNewtonIteration.stepSpec.{u} :
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {D : Set E} {F : E → E} {domU : Set (E × (E →L[ℝ] E))} {U : JacobianUpdateFunction E}
    {x0 : E} {H0 : E →L[ℝ] E}
    (A : InverseJacobianQuasiNewtonIteration D F domU U x0 H0) (k : ℕ),
    A.x k ∈ D ∧
      (A.x k, A.H k) ∈ domU ∧
      A.x (k + 1) = inverseQuasiNewtonNextIterate F (A.x k) (A.H k) ∧
      A.H (k + 1) ∈ U (A.x k) (A.H k))
