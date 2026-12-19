/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap03.Definition_3_1_1_3
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap03.Theorem_3_1_5_2
import ReasLib.Analysis.Convex.Conjugate.WithTopEpigraph
import ReasLib.Analysis.Convex.Conjugate.WithTopSubdifferential

noncomputable section

open scoped ConvexAnalysis WithTopConvexAnalysis

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/- Text 6.1.1 lies in the chapter's Fenchel-conjugacy / effective-epigraph domain.

Primary domain:
- the source-facing Fenchel dual `f⋆`, its effective domain `dom (f⋆)`, and its effective
  epigraph `effectiveEpigraph (f⋆)` on a real inner-product space.

Mandatory domain-style sampling before refinement:
- `fenchelDual` and the notation `f⋆` in `Chap03/Definition_3_1_2_1`, the source-facing Fenchel
  dual owner on real inner-product spaces;
- `subdifferential` and the notation `∂ f(x)` in `Chap03/Definition_3_1_5`, the chapter owner for
  extended-valued subgradients;
- `effectiveEpigraph` and `extendedRealRealPart` in `Chap03/Definition_3_1_1_3`, the chapter
  owners for the `EReal` effective epigraph and finite real part;
- `subdifferential_subset_dom_fenchelDual` in `Chap03/Theorem_3_1_5_2`, the canonical
  subdifferential-to-dual-domain bridge already used downstream in later Fenchel files.

Best owner abstraction:
- core/canonical: the chapter owner stack `f⋆`, `dom (f⋆)`, and `effectiveEpigraph (f⋆)`;
- bridge/view: `IsClosed (effectiveEpigraph (f⋆))`, `Convex ℝ (effectiveEpigraph (f⋆))`, and the
  domain corollary derived from `subdifferential_subset_dom_fenchelDual`.

Primitive data:
- `f : E → WithTop ℝ`;
- the point `x : E` for the subdifferential-domain inclusion.

Derived API in this file:
- the source-facing theorem that `effectiveEpigraph (f⋆)` is closed and convex;
- the domain nonemptiness corollary from a nonempty subdifferential.

Source/core/bridge triage:
- source-facing: the textbook claims about the effective epigraph of the Fenchel dual and the
  finiteness of the dual at subgradients;
- core/canonical: `f⋆`, `dom (f⋆)`, and the chapter owner stack around `effectiveEpigraph`;
- bridge/view: `effectiveEpigraph (f⋆)` and the subdifferential-domain inclusion.

The previous version kept an extra local companion for the owner-level convexity surface of `f⋆`.
That surface already belongs upstream in the Chapter 3 Fenchel stack, so this file now keeps only
the source-facing closed-convex epigraph statement together with the domain consequence needed in
later Chapter 5/6 Fenchel files.
-/

-- Proof sketch: a Fenchel conjugate is convex on its effective domain, and Theorem 3.1.1.2
-- converts that owner-level convexity into convexity of the effective epigraph; closedness is the
-- standard epigraph closedness property of conjugates.
/- If `f` has empty effective domain, its Fenchel dual is identically `⊥`. -/
#check (_root_.fenchelDual_eq_bot_of_not_dom_nonempty :
  ∀ {f : E → WithTop ℝ}, ¬ (dom f).Nonempty → ∀ s : E, (f⋆) s = ⊥)

/- When the primal domain is nonempty, epigraph membership is equivalent to all support
halfspace inequalities. The nonempty domain excludes a bottom-valued dual. -/
#check (_root_.mem_effectiveEpigraph_fenchelDual_iff_forall_support_le :
  ∀ {f : E → WithTop ℝ}, (dom f).Nonempty → ∀ {p : E × ℝ},
    p ∈ effectiveEpigraph (f⋆) ↔
      ∀ x : E, (inner ℝ p.1 x : EReal) - withTopToEReal (f x) ≤ p.2)

/- Each support halfspace is closed and convex: it is an affine epigraph at finite primal
values, and the whole space at infinite primal values. -/
#check (_root_.fenchelDual_support_halfspace_closed_convex :
  ∀ {f : E → WithTop ℝ} (x : E),
    IsClosed {p : E × ℝ | (inner ℝ p.1 x : EReal) - withTopToEReal (f x) ≤ p.2} ∧
      Convex ℝ {p : E × ℝ | (inner ℝ p.1 x : EReal) - withTopToEReal (f x) ≤ p.2})

/- With nonempty primal domain, the effective epigraph is the intersection of the support
halfspaces. -/
#check (_root_.effectiveEpigraph_fenchelDual_eq_iInter_support_halfspaces :
  ∀ {f : E → WithTop ℝ}, (dom f).Nonempty →
    effectiveEpigraph (f⋆) =
      ⋂ x : E, {p : E × ℝ | (inner ℝ p.1 x : EReal) - withTopToEReal (f x) ≤ p.2})

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap06/Text_6_1_1_Conjugate_Closedness_and_Domain_Nonemptiness.lean
Text 6.1.1: the Fenchel dual has a closed and convex effective epigraph. For a nonempty
primal domain this follows by intersecting the closed convex support halfspaces; for an empty
primal domain the dual is identically bottom and its effective epigraph is empty.
-/
#check (_root_.fenchelDual_effectiveEpigraph_closed_convex :
  ∀ (f : E → WithTop ℝ),
    IsClosed (effectiveEpigraph (f⋆)) ∧ Convex ℝ (effectiveEpigraph (f⋆)))

-- The owner-level `ConvexOn` surface for `f⋆` is already the canonical Chapter 3 API, so this
-- file does not keep a second local theorem for it.

/- If some subdifferential of `f` is nonempty, the effective domain of its Fenchel dual is
nonempty: choose a subgradient and apply the subdifferential-to-domain inclusion.
The chapter's EReal `dom` excludes both infinities, exactly as `finite_domain` does by
`mem_finite_domain_iff` and `mem_extendedRealEffectiveDomain_iff`. Thus the canonical finite-domain
statement below preserves the original domain convention and its nonemptiness conclusion. -/
#check (_root_.finite_domain_fenchelDual_nonempty :
  ∀ {f : E → WithTop ℝ} {x : E}, (∂ f(x)).Nonempty → (finite_domain (f⋆)).Nonempty)

end
