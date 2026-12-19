/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Incoming.OptimizationTheoryAndMethods_SunYuan_2006.Compat
import SunYuanOptimizationTheoryMethods.Chapter05.Assumption_5_4_1
import ReasLib.Optimization.QuasiNewton.JacobianUpdate

universe u

/- OptimizationTheoryAndMethods_SunYuan_2006:Chap05/Theorem_5_4_9/Update.lean
Theorem 5.4.9 uses the set-valued Jacobian update rule in (5.4.39), the quasi-Newton step
in (5.4.38), and the local radius in (5.4.42). Local well-definedness for
(5.4.38)–(5.4.39) is part of both the additive bound (5.4.40) and the
σ-controlled bound (5.4.41).
-/
#check (_root_.JacobianUpdateFunction :
  ∀ (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E], Type u)

#check (_root_.quasiNewtonNextIterate :
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : E → E) (x : E) (B : E →L[ℝ] E), E)

#check (_root_.quasiNewtonSigma :
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : E → E) (xStar x : E) (B : E →L[ℝ] E), ℝ)

#check (_root_.SupportsLocalWellDefinedJacobianIteration :
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (U : JacobianUpdateFunction E) (F : E → E) (xStar : E)
    (DFstar : E →L[ℝ] E) (domU : Set (E × (E →L[ℝ] E))), Prop)

#check (_root_.SatisfiesAdditiveLocalUpdateBound :
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (U : JacobianUpdateFunction E) (F : E → E) (xStar : E)
    (DFstar : E →L[ℝ] E) (domU : Set (E × (E →L[ℝ] E))) (γ : ℝ), Prop)

#check (_root_.SatisfiesSigmaLocalUpdateBound :
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (U : JacobianUpdateFunction E) (F : E → E) (xStar : E)
    (DFstar : E →L[ℝ] E) (domU : Set (E × (E →L[ℝ] E))) (α1 α2 : ℝ), Prop)
