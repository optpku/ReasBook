/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap03.Definition_3_1_1_2
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap03.Definition_3_9
import ReasLib.Analysis.Convex.SupportFunction.QuadraticLift

universe u

open SupportFunction (quadraticLift quadraticLiftL2 support_function_primal)

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap03/Remark_3_1_2_2.lean
For the textbook space `ℝⁿ`, take `E = EuclideanSpace ℝ (Fin n)`.
The positive-parameter and origin formulas also hold when `n = 0`.
The raw graph is transported by `WithLp.toLp 2` so that its support function uses
the product inner product. The finite-domain formulas use finiteness at both ends
of the extended-real line, as in the chapter's `dom`.
-/
#check (@_root_.SupportFunction.support_function_quadraticLift_apply :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E],
    ∀ (Q : Set E) (g : E) (γ : ℝ),
    support_function_primal (quadraticLiftL2 Q) (WithLp.toLp 2 (g, γ)) =
      sSup
        ((fun y : E ↦ (((inner ℝ g y) - (γ / 2) * ‖y‖ ^ 2 : ℝ) : EReal)) '' Q))

#check (@_root_.SupportFunction.quadraticLift :
  ∀ {E : Type u} [Norm E],
    Set E → Set (E × ℝ))

#check (@_root_.SupportFunction.quadraticLiftL2 :
  ∀ {E : Type u} [Norm E],
    Set E → Set (WithLp 2 (E × ℝ)))

#check (@_root_.SupportFunction.support_function_quadraticLift_univ_of_pos :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E],
    ∀ (g : E) {γ : ℝ}, 0 < γ →
    support_function_primal (quadraticLiftL2 (Set.univ : Set E)) (WithLp.toLp 2 (g, γ)) =
      ((((‖g‖ ^ 2) / (2 * γ) : ℝ) : EReal)))

#check (@_root_.SupportFunction.support_function_quadraticLift_univ_zero :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E],
    support_function_primal (quadraticLiftL2 (Set.univ : Set E)) (WithLp.toLp 2 ((0 : E), (0 : ℝ))) =
      (0 : EReal))

#check (@_root_.SupportFunction.support_function_quadraticLift_univ_of_neg :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Nontrivial E],
    ∀ (g : E) {γ : ℝ}, γ < 0 →
    support_function_primal (quadraticLiftL2 (Set.univ : Set E)) (WithLp.toLp 2 (g, γ)) =
      ⊤)

#check (@_root_.SupportFunction.support_function_quadraticLift_univ_zero_of_ne_zero :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E],
    ∀ {g : E}, g ≠ 0 →
    support_function_primal (quadraticLiftL2 (Set.univ : Set E)) (WithLp.toLp 2 (g, 0)) =
      ⊤)

#check (@_root_.SupportFunction.finite_domain_quadraticLift_univ :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Nontrivial E],
    WithLp.toLp 2 ⁻¹' (finite_domain (support_function_primal (quadraticLiftL2 (Set.univ : Set E)))) =
      {p : E × ℝ | 0 < p.2 ∨ (p.1 = 0 ∧ p.2 = 0)})

#check (@_root_.SupportFunction.mem_finite_domain_quadraticLift_univ_iff :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Nontrivial E],
    ∀ (g : E) (γ : ℝ),
    WithLp.toLp 2 (g, γ) ∈ finite_domain (support_function_primal (quadraticLiftL2 (Set.univ : Set E))) ↔
      0 < γ ∨ (g = 0 ∧ γ = 0))
