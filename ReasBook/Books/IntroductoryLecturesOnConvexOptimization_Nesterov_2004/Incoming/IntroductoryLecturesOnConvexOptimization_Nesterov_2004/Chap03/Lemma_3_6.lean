/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap03.Definition_3_1_5
import ReasLib.Analysis.Convex.Subdifferential.WithTopRegularity

open scoped WithTopConvexAnalysis

universe u

/-
Lemma 3.6 lies in the chapter's extended-valued constrained-subdifferential domain.

Sampled owner-style declarations:
- `∂[Q] f(x)` / `constrainedSubdifferential` in `Definition_3_1_5`, the source-facing local
  subgradient owner;
- `mem_constrainedSubdifferential_iff` in `Definition_3_1_5`, the atomic membership bridge;
- `withTopRealPart` in `Definition_3_3`, the canonical finite-valued representative on the
  effective domain;
- `ClosedConvexOn` in `Definition_3_1_1_5`, a downstream bridge that packages convexity,
  lower-semicontinuity, and finiteness into epigraph language when extra closedness is available.

Best owner abstraction:
- the constrained-subdifferential owner `∂[Q] f(x)` together with the canonical conclusion
  surfaces `ConvexOn ℝ Q (withTopRealPart f)` and
  `LowerSemicontinuousOn (withTopRealPart f) Q`.

Primitive data:
- the feasible set `Q`;
- the `WithTop ℝ`-valued objective `f`;
- pointwise nonemptiness of `∂[Q] f(x)` on `Q`;
- convexity of `Q`, needed only for the convexity conclusion.

Derived API:
- `convexOn_of_constrainedSubdifferential_nonempty`;
- `lowerSemicontinuousOn_of_constrainedSubdifferential_nonempty`.

Source/core/bridge triage:
- source-facing: Lemma 3.6's convexity and lower-semicontinuity consequences;
- core/canonical: `constrainedSubdifferential`, `mem_constrainedSubdifferential_iff`, and
  `withTopRealPart`;
- bridge/view: downstream repackaging into `ClosedConvexOn`.

The owner abstraction here is the constrained subdifferential itself, not a wrapper around its
epigraph consequences. Since the lower-semicontinuity proof uses only the supporting affine
minorant at each base point, convexity of `Q` is redundant for that second theorem and is removed
from its public API; only the convexity theorem keeps the convexity hypothesis.
-/

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap03/Lemma_3_6.lean
Lemma 3.6 (1). On a convex feasible set, nonempty constrained subdifferentials at every
point imply convexity of the real representative. The textbook works in `ℝⁿ`, and the
result holds in real inner-product spaces. -/
#check (@_root_.convexOn_of_constrainedSubdifferential_nonempty :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (Q : Set E) (f : E → WithTop ℝ),
    Convex ℝ Q → (∀ x ∈ Q, (∂[Q] f(x)).Nonempty) → ConvexOn ℝ Q (withTopRealPart f))

/- Lemma 3.6 (2). The real representative is lower semicontinuous on the feasible set
when constrained subdifferentials are nonempty throughout it. -/
#check (@_root_.lowerSemicontinuousOn_of_constrainedSubdifferential_nonempty :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (Q : Set E) (f : E → WithTop ℝ),
    (∀ x ∈ Q, (∂[Q] f(x)).Nonempty) → LowerSemicontinuousOn (withTopRealPart f) Q)

#check (@_root_.mem_dom_of_constrainedSubdifferential_nonempty :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (Q : Set E) (f : E → WithTop ℝ),
    (∀ x ∈ Q, (∂[Q] f(x)).Nonempty) → ∀ {x : E}, x ∈ Q → x ∈ dom f)

#check (@_root_.withTopRealPart_le_of_mem_constrainedSubdifferential :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (Q : Set E) (f : E → WithTop ℝ) {x y g : E},
    g ∈ ∂[Q] f(x) → y ∈ Q → y ∈ dom f →
      withTopRealPart f x + inner ℝ g (y - x) ≤ withTopRealPart f y)

#check (@_root_.lowerSemicontinuousWithinAt_of_mem_constrainedSubdifferential :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (Q : Set E) (f : E → WithTop ℝ),
    (∀ x ∈ Q, (∂[Q] f(x)).Nonempty) → ∀ {x g : E}, x ∈ Q → g ∈ ∂[Q] f(x) →
      LowerSemicontinuousWithinAt (withTopRealPart f) Q x)
