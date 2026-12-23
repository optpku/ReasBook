/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import ReasLib.Analysis.Convex.Conjugate
import ReasLib.Analysis.Convex.Conjugate.StrongDual

noncomputable section

open Module

universe u

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap06/Definition_6_1.lean
Definition 6.1 defines the Fenchel conjugate as the supremum of the dual pairing minus
the function value. Evaluating the algebraic dual along `innerₗ` gives the inner-product
specialization `fenchelDual`. The algebraic conjugate also enters
`fenchelSmoothApproximation` in Definition 6.2. Its construction uses only the real module
structure over an additive commutative monoid, while the continuous-dual specialization uses
the normed space structure.
-/
#check (@_root_.conjugate_function :
  ∀ {E : Type u} [AddCommMonoid E] [Module ℝ E], (E → EReal) → Dual ℝ E → EReal)

#check (@_root_.conjugate_function_apply :
  ∀ {E : Type u} [AddCommMonoid E] [Module ℝ E] (f : E → EReal) (s : Dual ℝ E),
    _root_.conjugate_function f s = ⨆ x : E, (s x : EReal) - f x)

#check (@_root_.strongFenchelConjugate :
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E], (E → ℝ) → StrongDual ℝ E → EReal)

#check (@_root_.strongFenchelConjugate_apply :
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : E → ℝ) (s : StrongDual ℝ E),
    _root_.strongFenchelConjugate f s = ⨆ x : E, (s x : EReal) - (f x : EReal))

variable {E : Type u} [AddCommMonoid E] [Module ℝ E]

/-- The Fenchel conjugate of an extended-real-valued function on the algebraic dual. -/
def fenchelConjugate (f : E → EReal) : Dual ℝ E → EReal :=
  _root_.conjugate_function f

/-- Evaluating the Fenchel conjugate recovers its defining supremum formula. -/
@[simp] theorem fenchelConjugate_apply (f : E → EReal) (s : Dual ℝ E) :
    fenchelConjugate f s = ⨆ x : E, (s x : EReal) - f x :=
  _root_.conjugate_function_apply f s
