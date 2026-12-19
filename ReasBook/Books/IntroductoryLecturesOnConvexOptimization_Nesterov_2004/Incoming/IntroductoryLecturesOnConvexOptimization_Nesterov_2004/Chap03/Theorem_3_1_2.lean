/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat

/- Theorem 3.1.2 characterizes convexity on a set by convexity of the ordinary epigraph.

Primary domain:
- convexity of the epigraph of a real-valued function on a convexity domain, with the textbook
  specialization `s ⊆ ℝⁿ`.

Sampled owner-style declarations:
- mathlib `ConvexOn`;
- mathlib `ConvexOn.convex_epigraph`;
- mathlib `convexOn_iff_convex_epigraph`;
- the chapter bridge `convexOn_iff_convex_effective_epigraph` in `Theorem_3_3`, which handles the
  `WithTop ℝ`-valued effective-epigraph variant by reducing to the same owner theorem.

Best owner abstraction:
- `convexOn_iff_convex_epigraph`.

Primitive data:
- a partially ordered semiring `𝕜`, ambient additive commutative monoid `E` with a scalar
  action, and codomain ordered additive module `β` in the owner theorem;
- in the textbook specialization, `𝕜 = ℝ`, `E = EuclideanSpace ℝ (Fin n)`, and `β = ℝ`.

Derived API:
- convexity of the epigraph `{p : E × β | p.1 ∈ s ∧ f p.1 ≤ p.2}`;
- the one-direction owner theorem `ConvexOn.convex_epigraph`.

Source/core/bridge triage:
- source-facing: the Euclidean textbook epigraph characterization of convexity;
- core/canonical: mathlib `convexOn_iff_convex_epigraph`;
- bridge/view: the check below gives the generic statement, which specializes to the Euclidean case.

The previous declaration `convexOn_iff_convex_epigraph_euclidean` was an exact-interface duplicate
of the mathlib owner theorem. The textbook Euclidean statement is an immediate specialization of
the canonical theorem checked below.
-/

section

variable {𝕜 E β : Type*}
  [Semiring 𝕜] [PartialOrder 𝕜] [AddCommMonoid E] [SMul 𝕜 E]
  [AddCommMonoid β] [PartialOrder β] [IsOrderedAddMonoid β] [Module 𝕜 β] [PosSMulMono 𝕜 β]
  {s : Set E} {f : E → β}

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap03/Theorem_3_1_2.lean -/
#check (_root_.convexOn_iff_convex_epigraph :
  ConvexOn 𝕜 s f ↔ Convex 𝕜 {p : E × β | p.1 ∈ s ∧ f p.1 ≤ p.2})

end
