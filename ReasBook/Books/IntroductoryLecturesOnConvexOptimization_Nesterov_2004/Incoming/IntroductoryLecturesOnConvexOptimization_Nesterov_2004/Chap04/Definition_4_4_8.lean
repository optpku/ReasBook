/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import ReasLib.Data.Set.ZeroFiber

universe u v w

section

open scoped Manifold

variable (𝕜 : Type w) [NontriviallyNormedField 𝕜]
variable (E₁ : Type u) (E₂ : Type v)
variable [NormedAddCommGroup E₁] [NormedSpace 𝕜 E₁]
variable [NormedAddCommGroup E₂] [NormedSpace 𝕜 E₂]

set_option linter.hashCommand false in
/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap04/Definition_4_4_8.lean
Definition 4.4.8: the smooth nonlinear system `F(x) = 0` is given by a smooth map
`F : E₁ → E₂`. In the normed-space self models, the bundled smooth-map type is
`C^⊤⟮𝓘(𝕜, E₁), E₁; 𝓘(𝕜, E₂), E₂⟯`. The projection `ContMDiffMap.contMDiff` gives
manifold smoothness, which `contMDiff_iff_contDiff` identifies with `ContDiff` for these models. -/
#check (_root_.ContMDiffMap (𝓘(𝕜, E₁)) (𝓘(𝕜, E₂)) E₁ E₂ ⊤ : Type _)

end

section

variable {E₁ : Type u} {E₂ : Type v}
variable [Zero E₂]

/- The exact solution set is the preimage of `{0}`. Its membership characterization is the
equation `problem x = 0`, which requires only a zero in the codomain. -/
set_option linter.hashCommand false in
#check (_root_.SmoothNonlinearEquationProblem.solutionSet : (E₁ → E₂) → Set E₁)

set_option linter.hashCommand false in
#check (_root_.SmoothNonlinearEquationProblem.mem_solutionSet_iff :
  ∀ (problem : E₁ → E₂) (x : E₁),
    x ∈ _root_.SmoothNonlinearEquationProblem.solutionSet problem ↔ problem x = 0)

end
