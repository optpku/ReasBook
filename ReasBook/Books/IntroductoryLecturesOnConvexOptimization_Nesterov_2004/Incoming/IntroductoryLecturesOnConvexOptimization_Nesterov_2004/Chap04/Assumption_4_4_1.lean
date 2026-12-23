/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import ReasLib.Analysis.Calculus.FDeriv.Lipschitz

section

universe u

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap04/Assumption_4_4_1.lean
Assumption 4.4.1. A real-valued objective is differentiable on the uniquely differentiable
feasible set, and its canonical within Fréchet derivative is `L`-Lipschitz there. -/
#check (_root_.HasLipschitzDerivativeOnWith (E := E) (F := ℝ) :
  NNReal → Set E → (E → ℝ) → Prop)

end
