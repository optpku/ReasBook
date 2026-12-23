/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap03.Definition_3_1_1_2
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap04.Definition_4_3_4
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap06.Definition_6_1
import ReasLib.Analysis.Convex.Conjugate.Smoothing

open Module
open LinearMap (BilinForm)

universe u

variable {E : Type u} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap06/Definition_6_2.lean
Definition 6.2. The smooth approximation f_μ is attached to the primal function f through its
Fenchel conjugate f*. At x it is the supremum over algebraic covectors s with finite f*(s) of
⟪s, x⟫ - f*(s) - (μ / 2) ‖s‖[B,*]^2, where μ is nonnegative and the dual norm comes from the
positive-definite quadratic data of B. The supremum is extended-real, with value ⊥ for an empty
image and ⊤ for an unbounded-above image. When the supremum is attained on the finite domain,
taking its real value gives the textbook maximum formula. -/
#check (_root_.fenchelSmoothing :
  (B : BilinForm ℝ E) → [Fact B.toQuadraticMap.PosDef] → (E → EReal) → NNReal → E → EReal)

#check (_root_.fenchelSmoothingMaximand :
  (B : BilinForm ℝ E) → [Fact B.toQuadraticMap.PosDef] →
    (E → EReal) → NNReal → E → Dual ℝ E → EReal)

#check (_root_.fenchelSmoothingMaximand_eq_coe :
  ∀ (B : BilinForm ℝ E) [Fact B.toQuadraticMap.PosDef]
    (f : E → EReal) (μ : NNReal) (x : E) {s : Dual ℝ E},
    s ∈ finite_domain (conjugate_function f) →
    fenchelSmoothingMaximand B f μ x s =
      (((s x : ℝ) - (conjugate_function f s).toReal - ((μ : ℝ) / 2) * (B.dualNorm Fact.out s) ^ 2 : ℝ) :
        EReal))

#check (_root_.fenchelSmoothing_apply :
  ∀ (B : BilinForm ℝ E) [Fact B.toQuadraticMap.PosDef]
    (f : E → EReal) (μ : NNReal) (x : E),
    fenchelSmoothing B f μ x =
      sSup (fenchelSmoothingMaximand B f μ x '' finite_domain (conjugate_function f)))

#check (_root_.fenchelSmoothing_eq_maximand_of_isMaxOn :
  ∀ (B : BilinForm ℝ E) [Fact B.toQuadraticMap.PosDef]
    (f : E → EReal) (μ : NNReal) (x : E) {s : Dual ℝ E},
    s ∈ finite_domain (conjugate_function f) →
    IsMaxOn (fenchelSmoothingMaximand B f μ x) (finite_domain (conjugate_function f)) s →
    fenchelSmoothing B f μ x = fenchelSmoothingMaximand B f μ x s)

#check (_root_.fenchelSmoothing_eq_coe_of_isMaxOn :
  ∀ (B : BilinForm ℝ E) [Fact B.toQuadraticMap.PosDef]
    (f : E → EReal) (μ : NNReal) (x : E) {s : Dual ℝ E},
    s ∈ finite_domain (conjugate_function f) →
    IsMaxOn (fenchelSmoothingMaximand B f μ x) (finite_domain (conjugate_function f)) s →
    fenchelSmoothing B f μ x =
      (((s x : ℝ) - (conjugate_function f s).toReal - ((μ : ℝ) / 2) * (B.dualNorm Fact.out s) ^ 2 : ℝ) :
        EReal))

#check (_root_.fenchelSmoothing_toReal_eq_of_isMaxOn :
  ∀ (B : BilinForm ℝ E) [Fact B.toQuadraticMap.PosDef]
    (f : E → EReal) (μ : NNReal) (x : E) {s : Dual ℝ E},
    s ∈ finite_domain (conjugate_function f) →
    IsMaxOn (fenchelSmoothingMaximand B f μ x) (finite_domain (conjugate_function f)) s →
    (fenchelSmoothing B f μ x).toReal =
      (s x : ℝ) - (conjugate_function f s).toReal - ((μ : ℝ) / 2) * (B.dualNorm Fact.out s) ^ 2)
