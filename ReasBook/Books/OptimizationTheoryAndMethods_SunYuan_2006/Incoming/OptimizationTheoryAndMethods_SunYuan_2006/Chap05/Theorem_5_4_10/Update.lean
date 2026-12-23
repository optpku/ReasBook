/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Incoming.OptimizationTheoryAndMethods_SunYuan_2006.Compat
import SunYuanOptimizationTheoryMethods.Chapter05.Theorem_5_4_9.Update
import Mathlib.Topology.Algebra.Module.Equiv

import ReasLib.Optimization.QuasiNewton.JacobianUpdate

universe u

/- OptimizationTheoryAndMethods_SunYuan_2006:Chap05/Theorem_5_4_10/Update.lean
The inverse-Jacobian step in (5.4.62) uses the current inverse approximation `H` directly.
The additive bound (5.4.60) and the two-point error radius and σ-controlled bound (5.4.61)
describe the errors of the inverse approximations. Both bounds include the local admissibility
and update-existence conditions that make (5.4.62) well-defined. Inversion transports the
admissible domain and the set-valued update rule to Jacobian coordinates.
-/
#check (_root_.inverseQuasiNewtonNextIterate :
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : E → E) (x : E) (H : E →L[ℝ] E), E)

#check (_root_.inverseQuasiNewtonSigma :
  ∀ {E : Type u} [NormedAddCommGroup E] (x xNext xStar : E), ℝ)

#check (_root_.inverseQuasiNewtonNextIterate_eq_quasiNewtonNextIterate_inverse :
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : E → E) (x : E) (H : E →L[ℝ] E) (hH : H.IsInvertible),
    inverseQuasiNewtonNextIterate F x H = quasiNewtonNextIterate F x H.inverse)

#check (_root_.SupportsLocalWellDefinedInverseJacobianIteration :
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (U : JacobianUpdateFunction E) (F : E → E) (xStar : E)
    (Ainv : E →L[ℝ] E) (domU : Set (E × (E →L[ℝ] E))), Prop)

#check (_root_.SatisfiesInverseAdditiveLocalUpdateBound :
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (U : JacobianUpdateFunction E) (F : E → E) (xStar : E)
    (Ainv : E →L[ℝ] E) (domU : Set (E × (E →L[ℝ] E))) (γ : ℝ), Prop)

#check (_root_.SatisfiesInverseSigmaLocalUpdateBound :
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (U : JacobianUpdateFunction E) (F : E → E) (xStar : E)
    (Ainv : E →L[ℝ] E) (domU : Set (E × (E →L[ℝ] E))) (α₁ α₂ : ℝ), Prop)

#check (_root_.jacobianDomOfInverse :
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (domU : Set (E × (E →L[ℝ] E))), Set (E × (E →L[ℝ] E)))

#check (_root_.jacobianUpdateOfInverse :
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (U : JacobianUpdateFunction E), JacobianUpdateFunction E)
