/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import ReasLib.Analysis.Seminorm.DualNorm

universe u

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap02/Definition_2_5.lean
In Euclidean space this is the textbook dual norm, the supremum of the inner product
over the primal unit ball. -/
#check (Seminorm.dualNorm :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (p : Seminorm ℝ E) [FiniteDimensional ℝ E] [p.IsNorm], E → ℝ)

#check (Seminorm.dualNorm_apply :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (p : Seminorm ℝ E) [FiniteDimensional ℝ E] [p.IsNorm], ∀ g : E,
    p.dualNorm g = sSup ((fun x : E ↦ inner ℝ g x) '' {x | p x ≤ 1}))

#check (Seminorm.exists_dualNorm_le_mul_norm :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (p : Seminorm ℝ E) [FiniteDimensional ℝ E] [p.IsNorm],
    ∃ C > 0, ∀ g : E, p.dualNorm g ≤ C * ‖g‖)

#check (Seminorm.inner_le_dualNorm_mul :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (p : Seminorm ℝ E) [FiniteDimensional ℝ E] [p.IsNorm], ∀ x g : E,
    inner ℝ g x ≤ p.dualNorm g * p x)
