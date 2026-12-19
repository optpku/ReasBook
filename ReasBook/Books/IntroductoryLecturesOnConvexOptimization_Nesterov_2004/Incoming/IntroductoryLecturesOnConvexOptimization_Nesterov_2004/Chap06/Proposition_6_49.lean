/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap02.Proposition_2_3
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap02.Theorem_2_30
import ReasLib.Analysis.Convex.StrongConvex.Perturbation

universe u

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap06/Proposition_6_49.lean
Proposition 6.49 is the strengthened variational inequality for a feasible minimizer of an affine
perturbation of a strongly convex objective. The affine term preserves the modulus, so quadratic
growth of the perturbed objective gives the inequality after expanding the inner-product difference.
-/
#check (_root_.StrongConvexOn.quadratic_growth_of_isMinOn_add_inner :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {Q : Set E} {Ψ : E → ℝ} {σΨ : ℝ} {g v_t x : E},
    StrongConvexOn Q σΨ Ψ →
    v_t ∈ Q →
    IsMinOn (fun y ↦ Ψ y + inner ℝ g y) Q v_t →
    x ∈ Q →
    Ψ x + inner ℝ g (x - v_t) ≥ Ψ v_t + (σΨ / 2) * ‖x - v_t‖ ^ (2 : ℕ))
