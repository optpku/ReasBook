/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import ReasLib.Optimization.Algorithms.LevelParameter

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap03/Definition_3_71.lean
Definition 3.71. The shared level-parameter objective is the scalar iteration-cap factor
`α ↦ α (1 - α)^2 (2 - α)`, equivalently `(1 - α)^2 (1 - (1 - α)^2)`, on `[0, 1]`.
The bounds `levelMethodIterationCap` in Theorem 3.3.1 and `completeDataInternalIterationBound`
in Lemma 3.3.9 use this same factor. Completing the square reduces maximality to the
nonnegativity of `((1 - α)^2 - 1 / 2)^2`. The parameter `1 / (2 + √2)` lies in `(0, 1)`
and attains the value `1 / 4`. The maximum on `[0, 1]` is expressed using `IsMaxOn`.
-/
#check (_root_.levelParameterObjective : ℝ → ℝ)

#check (_root_.optimalLevelParameter : ℝ)
#check (_root_.one_sub_optimalLevelParameter_eq :
  1 - _root_.optimalLevelParameter = Real.sqrt 2 / 2)
#check (_root_.levelParameterObjective_eq_quarter_sub_sq :
  ∀ α : ℝ, _root_.levelParameterObjective α = 1 / 4 - ((1 - α) ^ 2 - 1 / 2) ^ 2)
#check (_root_.levelParameterObjective_pos :
  ∀ {α : ℝ}, α ∈ Set.Ioo (0 : ℝ) 1 → 0 < _root_.levelParameterObjective α)
#check (_root_.optimalLevelParameterObjective_eq_quarter :
  _root_.levelParameterObjective _root_.optimalLevelParameter = 1 / 4)
#check (_root_.optimalLevelParameter_mem_Ioo :
  _root_.optimalLevelParameter ∈ Set.Ioo (0 : ℝ) 1)
#check (_root_.optimalLevelParameter_mem_Icc :
  _root_.optimalLevelParameter ∈ Set.Icc (0 : ℝ) 1)
#check (_root_.optimalLevelParameter_isMaxOn :
  IsMaxOn _root_.levelParameterObjective (Set.Icc (0 : ℝ) 1) _root_.optimalLevelParameter)
