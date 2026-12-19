/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import ReasLib.Analysis.Convex.Subdifferential.WithTopHomogeneity

-- Declarations for this item will be appended below by the statement pipeline.

open scoped WithTopConvexAnalysis

/- Theorem 3.26 is a check of Euler's identity in the chapter's extended-valued
homogeneous-subdifferential domain.

Primary domain:
- convex analysis of `ℝ ∪ {+∞}`-valued functions on real inner-product spaces, with effective
  domains, subgradients, and positive homogeneity on cones.

Relevant owner-style declarations sampled before refinement:
- `dom` and `withTopRealPart` in `Definition_3_3`, the chapter reference for the
  effective-domain real part;
- `subdifferential` and the notation `∂ f(x)` in `Definition_3_1_5`, the chapter reference for
  subgradients;
- `IsPositivelyHomogeneousOn` in `Definition_3_1_7`, the chapter reference for positive homogeneity;
- `WithTopConvexAnalysis.inner_eq_degree_mul_value_of_mem_subdifferential`, the shared Euler identity;
- the inner-product evaluation `inner ℝ g x`, the canonical pairing available in the current
  ambient real inner-product-space owner.

Best owner abstraction:
- `WithTopConvexAnalysis.inner_eq_degree_mul_value_of_mem_subdifferential` on the owner data
  `IsPositivelyHomogeneousOn p (dom f) (withTopRealPart f)` and `g ∈ ∂ f(x)`.

Primitive data:
- an extended-valued function `f : E → WithTop ℝ`;
- a degree `p : ℝ`;
- the owner homogeneity hypothesis `IsPositivelyHomogeneousOn p (dom f) (withTopRealPart f)`;
- a subgradient witness `hg : g ∈ ∂ f(x)`.

Derived API:
- the Euler identity `inner ℝ g x = p * withTopRealPart f x`, already provided upstream by
  `WithTopConvexAnalysis.inner_eq_degree_mul_value_of_mem_subdifferential`.

Source/core/bridge triage:
- source-facing: the numbered Euler identity for homogeneous extended-valued functions;
- core/canonical: `WithTopConvexAnalysis.inner_eq_degree_mul_value_of_mem_subdifferential`;
- bridge/view: this numbered restatement, expressed using `dom f`,
  `withTopRealPart f`, `∂ f(x)`, and `IsPositivelyHomogeneousOn`.

The textbook states the result for convex functions on `ℝ^n` and assumes subdifferentiability at
every point of `dom f`, but the actual identity only uses the chosen subgradient witness
`g ∈ ∂ f(x)` together with homogeneity on the effective domain. The public statement therefore
keeps the source meaning while removing those redundant global assumptions and the unnecessary
coordinate specialization. This file checks the shared Euler identity at the chapter's
normed-space specialization.
-/

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap03/Theorem_3_26.lean
Theorem 3.26: if an `ℝ ∪ {+∞}`-valued function is homogeneous of degree `p` on its effective
domain, then every subgradient at `x` pairs with `x` to give `p` times the finite real part of the
function value at `x`.
-/
#check (@_root_.WithTopConvexAnalysis.inner_eq_degree_mul_value_of_mem_subdifferential E _ _ :
  ∀ {f : E → WithTop ℝ} {p : ℝ}
    (hhom : IsPositivelyHomogeneousOn p (dom f) (withTopRealPart f))
    {x g : E} (hg : g ∈ ∂ f(x)),
    inner ℝ g x = p * withTopRealPart f x)
