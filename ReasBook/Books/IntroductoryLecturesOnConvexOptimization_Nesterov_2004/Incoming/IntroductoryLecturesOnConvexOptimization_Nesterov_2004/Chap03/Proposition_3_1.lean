/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Mathlib.Analysis.Convex.Jensen
import Mathlib.Order.ConditionallyCompleteLattice.Finset
import ReasLib.Analysis.Convex.ConvexHull

universe u v w

section

variable {𝕜 : Type u} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
variable {E : Type v} [AddCommGroup E] [Module 𝕜 E]
variable {β : Type w} [ConditionallyCompleteLinearOrder β] [AddCommGroup β]
  [IsOrderedAddMonoid β] [Module 𝕜 β] [IsStrictOrderedModule 𝕜 β]

/- Proposition 3.1 lies in the convex-analysis domain of finite convex-hull maximum principles on
ordered scalar modules.

Sampled owner-style declarations:
- `ConvexOn.le_sup_of_mem_convexHull`
- `ConvexOn.exists_ge_of_mem_convexHull`
- `Finset.sup'_eq_csSup_image`

Best owner abstraction:
- `ConvexOn.le_sup_of_mem_convexHull`

Primitive data:
- a finite nonempty vertex set `t : Finset E`
- an ordered scalar `𝕜` and ordered codomain `β`
- a convex function `hf : ConvexOn 𝕜 C f`
- the source-faithful inclusion `(t : Set E) ⊆ C`

Derived API:
- the equality between the supremum of `f` on `convexHull 𝕜 (t : Set E)` and the supremum of `f`
  on the vertex set `(t : Set E)`
- the finite-maximum reformulation through `t.sup' ht f`

Source/core/bridge triage:
- source-facing: the simplex maximum principle from the textbook proposition
- core/canonical: `ConvexOn.le_sup_of_mem_convexHull`
- bridge/view: `Finset.sup'_eq_csSup_image`, which identifies the supremum on the finite vertex set
  with the finite maximum

The owner theorem is already organized around a finite vertex set, so this file uses the same
primitive data instead of introducing a parallel family-index API. The source-facing content is the
equality of the convex-hull supremum with the vertex supremum, while the ambient scalar and codomain
now remain at the canonical generality already supported by the owner theorem. -/

/- Proposition 3.1: if a `β`-valued convex function is defined on a set containing a finite
nonempty vertex set `t`, then its supremum on `convexHull 𝕜 (t : Set E)` equals its supremum on
the vertex set itself. Since `t` is finite and nonempty, this is exactly the finite-maximum
statement behind the textbook real-valued simplex maximum principle; specializing `𝕜 = β = ℝ`
recovers the usual formulation. -/
/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap03/Proposition_3_1.lean -/
#check (ConvexOn.sSup_image_convexHull_eq_sSup_image_vertices :
    ∀ (t : Finset E), t.Nonempty → ∀ {C : Set E} {f : E → β}, ConvexOn 𝕜 C f →
      (t : Set E) ⊆ C →
      sSup (f '' convexHull 𝕜 (t : Set E)) = sSup (f '' (t : Set E)))

end
