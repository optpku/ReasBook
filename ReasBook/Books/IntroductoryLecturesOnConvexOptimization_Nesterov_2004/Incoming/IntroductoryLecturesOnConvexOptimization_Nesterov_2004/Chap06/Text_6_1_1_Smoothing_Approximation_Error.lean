/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap04.Definition_4_3_4
import ReasLib.Analysis.Convex.Conjugate.Smoothing

open Module
open LinearMap (BilinForm)
open LinearMap.BilinForm
open scoped BInducedNorm

universe u

variable {E : Type u} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]

/- Setting the smoothing parameter to zero gives the unsmoothed Fenchel supremum
over the finite domain of the conjugate. -/
#check (_root_.fenchelSmoothing_zero_apply :
  ∀ (B : BilinForm ℝ E) [Fact B.toQuadraticMap.PosDef]
    (f : E → EReal) (x : E),
    fenchelSmoothing B f 0 x =
      sSup ((fun s : Dual ℝ E ↦ (s x : EReal) - conjugate_function f s) ''
        finite_domain (conjugate_function f)))

/- The quadratic penalty is nonnegative and is at most μ L² / 2 on the finite
conjugate domain under the dual-norm bound. Comparing the supremums pointwise
gives the two bounds relative to the zero-penalty value. -/
#check (_root_.fenchelSmoothing_zero_bounds :
  ∀ (B : BilinForm ℝ E) [Fact B.toQuadraticMap.PosDef]
    (f : E → EReal) {μ L : NNReal} (x : E),
    (∀ s ∈ finite_domain (conjugate_function f), ‖s‖[B,*] ≤ L) →
    fenchelSmoothing B f 0 x ≥ fenchelSmoothing B f μ x ∧
      fenchelSmoothing B f μ x ≥
        fenchelSmoothing B f 0 x - ((μ * L ^ 2) / 2 : NNReal))

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap06/Text_6_1_1_Smoothing_Approximation_Error.lean
If the Fenchel supremum represents `f` at `x`, the zero-penalty endpoint equals
`f x`. Under the same dual-domain radius bound, the smoothed approximation
therefore lies between `f x - μ L² / 2` and `f x` in `EReal`. -/
#check (_root_.fenchelSmoothing_error_bounds :
  ∀ (B : BilinForm ℝ E) [Fact B.toQuadraticMap.PosDef]
    (f : E → EReal) {μ L : NNReal} (x : E),
    f x = fenchelSmoothing B f 0 x →
    (∀ s ∈ finite_domain (conjugate_function f), ‖s‖[B,*] ≤ L) →
    f x ≥ fenchelSmoothing B f μ x ∧
      fenchelSmoothing B f μ x ≥ f x - ((μ * L ^ 2) / 2 : NNReal))
