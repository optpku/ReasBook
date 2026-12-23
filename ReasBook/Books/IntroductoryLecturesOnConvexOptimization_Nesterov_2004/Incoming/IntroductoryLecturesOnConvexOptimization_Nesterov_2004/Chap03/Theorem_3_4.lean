/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap03.Definition_3_3
import ReasLib.Analysis.Convex.WithTopFunction

universe u

open scoped WithTopConvexAnalysis

/- Theorem 3.4 lies in the chapter's `WithTop` convex-sublevel-set domain.

Primary domain:
- convex sublevel sets for `WithTop ℝ`-valued functions on an `ℝ`-module.

Relevant owner-style declarations sampled before refinement:
- mathlib `ConvexOn.convex_le`
- mathlib `ConvexOn.convex_lt`
- chapter `withTopRealPart` in `Definition_3_3`
- chapter `constrainedSublevelSet` in `Definition_3_3`

Best owner abstraction:
- core/canonical: `ConvexOn.convex_le`, specialized to
  `ConvexOn ℝ (dom f) (withTopRealPart f)`

Primitive data:
- `dom f`
- `withTopRealPart f`

Derived API:
- `constrainedSublevelSet (dom f) f β`
- the bridge `withTopRealPart_le_iff`
- the source-facing convexity theorem below

Source/core/bridge triage:
- source-facing: `constrainedSublevelSet (dom f) f β`
- core/canonical: `ConvexOn.convex_le`
- bridge/view: `constrainedSublevelSet_dom_eq`, identifying the chapter sublevel-set owner with
  the owner surface `{x ∈ dom f | withTopRealPart f x ≤ β}`

The textbook states the result on `ℝⁿ`. The shared theorem works on any `ℝ`-module by identifying
the constrained sublevel set with the real representative's sublevel set on the effective domain
and applying `ConvexOn.convex_le`.
-/

#check (_root_.constrainedSublevelSet_dom_eq :
  ∀ {X : Type u} (f : X → WithTop ℝ) (β : ℝ),
    constrainedSublevelSet (dom f) f β = {x ∈ dom f | withTopRealPart f x ≤ β})

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap03/Theorem_3_4.lean
Theorem 3.4. Convexity of the finite real representative on the effective domain implies
convexity of the constrained sublevel set at every real level.
-/
#check (_root_.ConvexOn.convex_constrainedSublevelSet :
  ∀ {X : Type u} [AddCommMonoid X] [Module ℝ X] {f : X → WithTop ℝ},
    ConvexOn ℝ (dom f) (withTopRealPart f) → ∀ β : ℝ,
      Convex ℝ (constrainedSublevelSet (dom f) f β))
