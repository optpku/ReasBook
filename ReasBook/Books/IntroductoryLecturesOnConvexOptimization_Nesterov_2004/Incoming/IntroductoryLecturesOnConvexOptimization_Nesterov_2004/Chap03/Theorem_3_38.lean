/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap03.Theorem_3_1_31
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap03.Theorem_3_44
import ReasLib.Analysis.Convex.Minimax.ActiveSubgradient

open scoped BigOperators WithTopConvexAnalysis

universe u v w

variable {E : Type u} {U : Type v} {ι : Type w}
variable [Fintype ι] [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap03/Theorem_3_38.lean
Theorem 3.38. Let the real objective `f` agree on `P`, after lifting to `WithTop ℝ`,
with the pointwise upper envelope of the slices of `Ψ` over `S`. At a minimizer
`xStar`, suppose a relative subgradient of `f` is orthogonal to each feasible
displacement and is a finite simplex-weighted sum of relative subgradients of
active slices. If one parameter `uBar ∈ S` dominates the weighted slice on all
of `P`, then `(xStar, uBar)` is a saddle point. The parameter type is arbitrary.

The weighted subgradient inequalities and orthogonality bound the weighted
slice below by `f xStar` throughout `P`. The dominating slice inherits this
bound. Every slice value at `xStar` is at most `f xStar` by the upper-envelope
identity, so the dominating slice attains its lower-envelope value there and
that value equals the primal optimum.
-/
#check (_root_.ReasLib.Analysis.Convex.exists_saddle_of_active_subgradients :
  ∀ {P : Set E} {S : Set U} {Ψ : E → U → ℝ} {f : E → ℝ}
    {xStar gStar : E}
    (hf_eq :
      ∀ ⦃x : E⦄, x ∈ P →
        (f x : WithTop ℝ) = pointwiseSupremumOn S (fun x' u ↦ (Ψ x' u : WithTop ℝ)) x)
    (hxStar_min : IsMinOn f P xStar)
    (hgStar_mem : gStar ∈ ∂[P] f(xStar))
    (horth : ∀ ⦃x : E⦄, x ∈ P → inner ℝ gStar (x - xStar) = 0)
    (weights : StdSimplex ℝ ι)
    (u : ι → U) (g : ι → E)
    (hu_active :
      ∀ i : ι,
        u i ∈ activePointwiseSupremumOnIndices S
          (fun x u ↦ (Ψ x u : WithTop ℝ)) xStar)
    (hg_mem :
      ∀ i : ι, g i ∈ ∂[P] ((fun x ↦ Ψ x (u i)) : E → ℝ) (xStar))
    (hgStar_repr : gStar = ∑ i, weights.weights i • g i)
    (haggregate :
      ∃ uBar ∈ S,
        ∀ ⦃x : E⦄, x ∈ P →
          ∑ i, weights.weights i * Ψ x (u i) ≤ Ψ x uBar),
    ∃ uBar ∈ S, IsSaddlePointOn P S Ψ xStar uBar)
