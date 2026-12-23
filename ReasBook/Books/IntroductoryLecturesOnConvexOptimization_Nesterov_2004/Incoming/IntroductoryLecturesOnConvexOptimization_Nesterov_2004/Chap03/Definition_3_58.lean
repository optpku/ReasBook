/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap03.Definition_3_55
import ReasLib.Optimization.BestValue

universe u

variable {α : Type u}

section

variable {X : ℕ → α}
variable (values : α → ℝ) (k : ℕ)

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap03/Definition_3_58.lean
Definition 3.58 gives the best feasible objective value along the selected feasible sequence
`X` through step `k`. It is the minimum of the real objective values `values (X j)` for indices
zero through `k`, inclusive, specializing the sampled prefix of Definition 3.55. -/
#check (_root_.best_achieved_function_value values X k : ℝ)

/- The prefix minimum equals the indexed infimum of the sampled objective values. -/
#check (_root_.best_achieved_function_value_eq_iInf values X k :
  _root_.best_achieved_function_value values X k = (⨅ j : Fin (k + 1), values (X j)))

variable (j : Fin (k + 1))

/- Each of the first `k + 1` sampled feasible values bounds the prefix minimum from above. -/
#check (_root_.best_achieved_function_value_le_objective_value values X k (j : ℕ)
  (Finset.mem_range.mpr j.isLt) : _root_.best_achieved_function_value values X k ≤ values (X j))

end
