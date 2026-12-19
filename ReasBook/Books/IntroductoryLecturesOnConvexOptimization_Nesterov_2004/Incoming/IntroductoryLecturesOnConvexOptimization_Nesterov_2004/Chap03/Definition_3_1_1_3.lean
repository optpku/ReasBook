/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap03.Definition_3_1_1_2
import ReasLib.Analysis.Convex.FiniteEpigraph

-- Declarations for this item will be appended below by the statement pipeline.

universe u

noncomputable section

open scoped ConvexAnalysis

/-
Definition 3.1.1.3 is the chapter's `EReal`-valued convex-analysis bridge.

Primary domain:
- finite-value domains and finite real parts of `EReal`-valued functions, together with their
  canonical convexity owners.

Relevant owner-style declarations sampled before refinement:
- mathlib `ConvexOn` in `Mathlib/Analysis/Convex/Function`
- mathlib `StrictConvexOn` in `Mathlib/Analysis/Convex/Function`
- mathlib `ConcaveOn` in `Mathlib/Analysis/Convex/Function`
- chapter `Nesterov.extendedRealEffectiveDomain` in `Definition_3_1_1_2`, exposed on the theorem surface
  by the textbook notation `dom f`
- mathlib `EReal.coe_toReal` in `Mathlib/Data/EReal/Basic`, the finite-value identification used
  in the bridge comparison lemmas

Best owner abstraction:
- the imported owner `Nesterov.extendedRealEffectiveDomain` together with the derived bridge
  `extendedRealRealPart` and the source-facing epigraph owner `effectiveEpigraph`
- core/canonical convexity owners:
  `ConvexOn ℝ (dom f) (extendedRealRealPart f)`,
  `StrictConvexOn ℝ (dom f) (extendedRealRealPart f)`, and
  `ConcaveOn ℝ (dom f) (extendedRealRealPart f)`.

Primitive data:
- the imported effective domain `dom f`
- the finite real part `extendedRealRealPart f`
- the effective epigraph `effectiveEpigraph f`, defined directly as the real epigraph owner over
  `dom f`

Derived API:
- `extendedRealRealPart_eq_toReal`
- `coe_extendedRealRealPart`
- the order-translation lemmas for `extendedRealRealPart` on `dom f`
- `mem_effectiveEpigraph_iff`, which restores the textbook `f x ≤ t` membership reading
- `effectiveEpigraph_eq_epigraph_extendedRealRealPart`

Source/core/bridge triage:
- source-facing: the three specialized convexity predicates recalled below
- core/canonical: mathlib `ConvexOn`, `StrictConvexOn`, and `ConcaveOn`
- bridge/view: `extendedRealRealPart`, `effectiveEpigraph`, and their comparison lemmas

The textbook states these notions on `ℝⁿ`, but this derived bridge still uses no Euclidean
structure beyond the imported domain owner. This file therefore keeps the arbitrary-domain owner
style and records only the finite-real-part bridge plus the three canonical convexity recalls.
-/

#check (_root_.extendedRealRealPart : ∀ {X : Type u}, (X → EReal) → X → ℝ)

#check (_root_.effectiveEpigraph : ∀ {X : Type u}, (X → EReal) → Set (X × ℝ))

#check (_root_.extendedRealRealPart_eq_toReal : ∀ {X : Type u} {f : X → EReal} {x : X},
  extendedRealRealPart f x = (f x).toReal)

#check (_root_.coe_extendedRealRealPart : ∀ {X : Type u} {f : X → EReal} {x : X}
  (_hx : x ∈ dom f), ((extendedRealRealPart f x : ℝ) : EReal) = f x)

#check (_root_.extendedRealRealPart_le_iff : ∀ {X : Type u} {f : X → EReal} {x : X}
  (_hx : x ∈ dom f) {r : ℝ}, extendedRealRealPart f x ≤ r ↔ f x ≤ (r : EReal))

#check (_root_.le_extendedRealRealPart_iff : ∀ {X : Type u} {f : X → EReal} {x : X}
  (_hx : x ∈ dom f) {r : ℝ}, r ≤ extendedRealRealPart f x ↔ (r : EReal) ≤ f x)

#check (_root_.mem_effectiveEpigraph_iff : ∀ {X : Type u} {f : X → EReal} {p : X × ℝ},
  p ∈ effectiveEpigraph f ↔ p.1 ∈ dom f ∧ f p.1 ≤ p.2)

#check (_root_.effectiveEpigraph_eq_epigraph_extendedRealRealPart :
  ∀ {X : Type u} (f : X → EReal),
    effectiveEpigraph f = {p : X × ℝ | p.1 ∈ dom f ∧ extendedRealRealPart f p.1 ≤ p.2})

section Convexity

variable {X : Type u} [AddCommMonoid X] [Module ℝ X]

variable (f : X → EReal)

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap03/Definition_3_1_1_3.lean
Definition 3.1.1.3 (1): an `EReal`-valued function is convex when its finite real part is convex
on its effective domain. The chapter owner surface is the specialized mathlib predicate below.
-/
#check (ConvexOn ℝ (dom f) (extendedRealRealPart f) : Prop)

/- Definition 3.1.1.3 (2): an `EReal`-valued function is strictly convex when its finite real part
is strictly convex on the same effective domain. -/
#check (StrictConvexOn ℝ (dom f) (extendedRealRealPart f) : Prop)

/- Definition 3.1.1.3 (3): an `EReal`-valued function is concave when its finite real part is
concave on the same effective domain. -/
#check (ConcaveOn ℝ (dom f) (extendedRealRealPart f) : Prop)

end Convexity

end
