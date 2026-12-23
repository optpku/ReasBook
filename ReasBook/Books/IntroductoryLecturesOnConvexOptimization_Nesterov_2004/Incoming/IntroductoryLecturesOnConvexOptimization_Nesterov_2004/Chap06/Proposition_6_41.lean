/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap03.Definition_3_1_5
import ReasLib.Analysis.Convex.Subdifferential.WithTop

open scoped WithTopConvexAnalysis

universe u

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap06/Proposition_6_41.lean
Proposition 6.41. At a feasible point `v ∈ Q` with finite `Ψ v`, the affine optimality
inequality `⟪s, x - v⟫ + Ψ x ≥ Ψ v` for every `x ∈ Q` puts `-s` in the constrained
subdifferential of `Ψ` at `v` relative to `Q`. Finiteness gives `v ∈ dom Ψ`, and the
affine inequality rearranges to the lower-support inequality in
`mem_constrainedSubdifferential_iff`. -/
#check (@_root_.neg_mem_constrainedSubdifferential_of_affine_optimality :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {Q : Set E} {Ψ : E → WithTop ℝ} {s v : E},
    v ∈ Q → Ψ v < ⊤ →
      (∀ ⦃x : E⦄, x ∈ Q →
        (((inner ℝ s (x - v) : ℝ) : WithTop ℝ) + Ψ x) ≥ Ψ v) →
      -s ∈ ∂[Q] Ψ(v))
