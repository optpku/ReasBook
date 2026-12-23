/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import ReasLib.Optimization.Duality.Minimax

open Module

universe u

variable {E : Type u} [AddCommGroup E] [Module ℝ E]

/-
The dual-form smoothing identities use the feasible subtype of `Q` for both indices.
The field `B` takes values in the algebraic dual. Reversing the displacement
from `w - v` to `v - w` negates the payoff in the extended reals.
-/
#check (_root_.ReasLib.Optimization.Duality.dual_payoff_eq_neg_reverse :
  ∀ (B : E → Dual ℝ E) (w v : E),
    ((B v (w - v) : ℝ) : EReal) = -((B v (v - w) : ℝ) : EReal))

#check (_root_.ReasLib.Optimization.Duality.dual_maximin_eq_neg_reverse_minimax :
  ∀ (Q : Set E) (B : E → Dual ℝ E),
    (⨆ v : Q, ⨅ w : Q, ((B v (w - v) : ℝ) : EReal)) =
      -⨅ v : Q, ⨆ w : Q, ((B v (v - w) : ℝ) : EReal))

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap06/Proposition_6_19.lean
Proposition 6.19. If the minimax and maximin of the dual payoff coincide,
their common value is the negative of the minimax of the reversed payoff.
-/
#check (_root_.ReasLib.Optimization.Duality.dual_minimax_eq_neg_reverse_minimax :
  ∀ (Q : Set E) (B : E → Dual ℝ E),
    (⨅ w : Q, ⨆ v : Q, ((B v (w - v) : ℝ) : EReal)) =
        (⨆ v : Q, ⨅ w : Q, ((B v (w - v) : ℝ) : EReal)) →
    (⨅ w : Q, ⨆ v : Q, ((B v (w - v) : ℝ) : EReal)) =
      -⨅ v : Q, ⨆ w : Q, ((B v (v - w) : ℝ) : EReal))
