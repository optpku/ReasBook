/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import ReasLib.Analysis.Convex.WithTopFunction

universe u

/- Definition 3.3 is the chapter's `WithTop`-valued convex-analysis bridge.

Sampled owner-style declarations:
- mathlib `WithTop.untop₀`
- mathlib `ConvexOn`
- mathlib `StrictConvexOn`
- mathlib `ConcaveOn`

Best owner abstraction:
- primitive bridge data: `withTopEffectiveDomain`, `withTopToEReal`, `withTopRealPart`,
  `constrainedSublevelSet`, `constrainedEpigraph`, and the source-facing owner
  `WithTopConvexAnalysis.effectiveEpigraph`
- core/canonical convexity owners:
  `ConvexOn ℝ (dom f) (withTopRealPart f)`,
  `StrictConvexOn ℝ (dom f) (withTopRealPart f)`, and
  `ConcaveOn ℝ (dom f) (withTopRealPart f)`

Primitive data:
- the finite-value domain `dom f`
- the canonical `EReal` image `withTopToEReal`
- the finite real representative `withTopRealPart f`
- the constrained real sublevel set `constrainedSublevelSet Q f β`
- the constrained epigraph `constrainedEpigraph Q f`
- the effective epigraph owner `WithTopConvexAnalysis.effectiveEpigraph f`

Derived API:
- `mem_withTopEffectiveDomain_iff`
- `withTopToEReal`
- `coe_withTopRealPart`
- `withTopRealPart_eq_untop`
- `withTopRealPart_le_iff`
- `le_withTopRealPart_iff`
- `mem_constrainedSublevelSet_iff`
- `mem_constrainedEpigraph_iff`
- `WithTopConvexAnalysis.mem_effectiveEpigraph_iff`
- `WithTopConvexAnalysis.effectiveEpigraph_eq_epigraph_withTopRealPart`
- `constrainedEpigraph_eq_prod_univ_inter_of_subset`

Source/core/bridge triage:
- source-facing: the chapter's `WithTop`-valued convexity vocabulary from Definition 3.3
- core/canonical: mathlib `ConvexOn`, `StrictConvexOn`, `ConcaveOn`
- bridge/view: `withTopEffectiveDomain`, `withTopRealPart`, `constrainedEpigraph`, and
  `WithTopConvexAnalysis.effectiveEpigraph`

The textbook states these notions on `ℝⁿ`, but the bridge data itself does not use any Euclidean
structure. This file therefore keeps the same semantics while exposing the owner bridge on an
arbitrary domain type, with the textbook notation `dom f` on the theorem surface, while the three
convexity clauses are checked directly from the canonical mathlib owners instead of being
repackaged as new predicate names.
-/

open scoped WithTopConvexAnalysis

section Convexity

variable {X : Type u} [AddCommMonoid X] [Module ℝ X]
variable (f : X → WithTop ℝ)

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap03/Definition_3_3.lean
Definition 3.3 (1), generalized from the textbook `ℝⁿ` setting: an `ℝ ∪ {+∞}`-valued
function is convex when its effective domain is convex and its finite-value part satisfies the
Jensen inequality there. -/
#check (_root_.ConvexOn ℝ (dom f) (withTopRealPart f) : Prop)

/- Definition 3.3 (2), generalized from the textbook `ℝⁿ` setting: an `ℝ ∪ {+∞}`-valued
function is strictly convex when its effective domain is convex and its finite-value part
satisfies the strict Jensen inequality there. -/
#check (_root_.StrictConvexOn ℝ (dom f) (withTopRealPart f) : Prop)

/- Definition 3.3 (3), generalized from the textbook `ℝⁿ` setting: an `ℝ ∪ {+∞}`-valued
function is concave when its finite-value part is concave on the same effective domain. -/
#check (_root_.ConcaveOn ℝ (dom f) (withTopRealPart f) : Prop)

end Convexity
