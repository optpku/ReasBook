/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Example_5_1_2
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Theorem_5_1_1
import ReasLib.Analysis.Convex.SelfConcordance.Quadratic

noncomputable section

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

namespace IsSelfConcordantOnWith

/- Corollary 5.1.2 lies in the Chapter 5 self-concordance / affine-quadratic perturbation domain.

Sampled owner declarations in this domain:
* `IsSelfConcordantOnWith` from `Definition_5_1_1`, the chapter owner predicate;
* `IsSelfConcordantOnWith.add` from `Theorem_5_1_1`, the owner-level additive calculus theorem;
* `quadraticAffineObjective` from `Example_5_1_2`, the source-facing affine-quadratic owner;
* `quadraticAffineObjective_isSelfConcordantOnWith_zero` from `Example_5_1_2`, the canonical
  zero-self-concordance witness for that owner.

Best owner abstraction:
* `IsSelfConcordantOnWith` together with its additive calculus API.

Primitive data:
* the owner witness `hf : IsSelfConcordantOnWith dom Mf f`;
* the affine-quadratic perturbation data `α`, `a`, and `A`;
* the positivity witness `hA : A.IsPositive`.

Derived API:
* the self-concordance of `quadraticAffineObjective α a A` on `Set.univ` with constant `0`;
* the perturbation corollary below, obtained by the owner theorem `IsSelfConcordantOnWith.add`.

Source/core/bridge triage:
* source-facing: the textbook quadratic-affine perturbation corollary;
* core/canonical: `IsSelfConcordantOnWith.add`;
* bridge/view: the specialization supplied by
  `quadraticAffineObjective_isSelfConcordantOnWith_zero`.

The chapter uses line derivatives. The equivalence with the diagonal Fréchet derivative
formulation transports the shared quadratic-affine perturbation theorem to this setting. -/

-- Proof sketch: `quadraticAffineObjective α a A` is self-concordant on `Set.univ` with constant
-- `0` by Example 5.1.2. Apply the owner method `IsSelfConcordantOnWith.add` to this
-- quadratic-affine term and `f`; the intersection domain simplifies to `dom`, and the resulting
-- constant simplifies from `max 0 Mf` to `Mf`.
/-- Corollary 5.1.2: if `f` is self-concordant on an open convex domain `dom ⊆ E` with
self-concordance constant `M_f`, then the quadratic-affine perturbation
`φ(x) = α + ⟪a, x⟫ + (1 / 2) ⟪Ax, x⟫ + f(x)` is self-concordant on `dom` with the same
self-concordance constant `M_f` whenever `A` is positive semidefinite. -/
theorem add_quadraticAffineObjective
    {dom : Set E} {Mf : NNReal} {f : E → ℝ}
    (hf : IsSelfConcordantOnWith dom Mf f)
    (α : ℝ) (a : E) (A : E →L[ℝ] E) (hA : A.IsPositive) :
    IsSelfConcordantOnWith dom Mf (quadraticAffineObjective α a A + f) := by
  exact IsSelfConcordantOnWith.iff_canonical.mpr
    (ConvexAnalysis.IsSelfConcordantOnWith.add_quadraticAffineObjective
      (IsSelfConcordantOnWith.iff_canonical.mp hf) α a A hA)

end IsSelfConcordantOnWith

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap05/Corollary_5_1_2.lean
Corollary 5.1.2 in the diagonal Fréchet derivative formulation. -/
#check (@_root_.ConvexAnalysis.IsSelfConcordantOnWith.add_quadraticAffineObjective :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {dom : Set E} {Mf : NNReal} {f : E → ℝ}
    (hf : ConvexAnalysis.IsSelfConcordantOnWith dom Mf f)
    (α : ℝ) (a : E) (A : E →L[ℝ] E) (hA : A.IsPositive),
    ConvexAnalysis.IsSelfConcordantOnWith dom Mf (quadraticAffineObjective α a A + f))

end
