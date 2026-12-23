/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap03.Definition_3_1_5
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap03.Definition_3_1_7

import ReasLib.Analysis.Convex.Subdifferential.WithTopHomogeneity

open scoped WithTopConvexAnalysis

universe u

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap03/Theorem_3_1_21.lean
Theorem 3.1.21 gives Euler's identity for subgradients of an extended-valued function
whose finite real part is homogeneous on its effective domain. The homogeneity hypothesis
gives closure of that domain under nonnegative scaling and the corresponding scaling law
for `withTopRealPart f`. -/
#check (@_root_.WithTopConvexAnalysis.inner_eq_degree_mul_value_of_mem_subdifferential :
  ∀ {E : Type u} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : E → WithTop ℝ} {p : ℝ}
    (hhom : IsPositivelyHomogeneousOn p (dom f) (withTopRealPart f))
    {x g : E} (hg : g ∈ ∂ f(x)),
    inner ℝ g x = p * withTopRealPart f x)
