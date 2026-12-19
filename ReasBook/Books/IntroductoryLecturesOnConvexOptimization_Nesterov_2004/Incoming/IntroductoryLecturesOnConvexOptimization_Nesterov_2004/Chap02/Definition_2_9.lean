/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import ReasLib.Optimization.FirstOrderSpan

open scoped Gradient

/-
Primary domain: abstract first-order iterative methods on a real Hilbert space, together with the
span restriction used in lower-complexity arguments.

Relevant owner-style declarations sampled before refining:
* `ConvexC1SeminormSmooth.contDiff` in `Theorem_2_5`, the chapter's canonical recovery of the
  `C¹` regularity carried by a smooth convex objective owner;
* `IsStrongConvexSmoothObjective.contDiff` in `Definition_2_17`, the analogous `C¹` recovery in
  the strongly convex smooth regime;
* `gradient_eq_zero_of_not_differentiableAt` in mathlib, showing that quantifying a gradient-based
  condition over arbitrary `f : E → ℝ` would otherwise import the implementation-specific
  zero-totalization of `∇`;
* `AffineSubspace.mk'` and `AffineSubspace.mem_mk'` in mathlib, the canonical owner of an affine
  translate `x₀ + V`.

Layer triage:
* source-facing: the predicate `SatisfiesSpanCondition` on a first-order iterate family
  `(E → ℝ) → E → ℕ → E`;
* core/canonical: the iterate family itself, together with the canonical `ContDiff ℝ 1`
  smooth-objective hypothesis and `AffineSubspace.mk' x₀ V` for the affine search space;
* bridge/view: the vector-form companion theorem `satisfiesSpanCondition_iff`.

Primitive data:
* the iterate family `x_k(f, x₀)`.

Derived API:
* the affine search space `gradientSpanSearchSpace method f x₀ k`;
* the zeroth-iterate law `x₀ = x₀` on `C¹` objectives;
* the span-condition predicate on the iterate family, sampled only on `C¹` objectives;
* the companion vector-form restatement obtained from `AffineSubspace.mem_mk'`.
-/

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

#check (_root_.gradientSpanSearchSpace :
  ((E → ℝ) → E → ℕ → E) → (E → ℝ) → E → ℕ → AffineSubspace ℝ E)

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap02/Definition_2_9.lean
A first-order iterate family satisfies the span condition when on every C¹ objective it starts
at the prescribed initial point and stays in the translates of the spans of the earlier gradients.
-/
#check (_root_.SatisfiesSpanCondition : ((E → ℝ) → E → ℕ → E) → Prop)

section

variable {method : (E → ℝ) → E → ℕ → E}

#check (_root_.SatisfiesSpanCondition.zero_eq :
  SatisfiesSpanCondition method → ∀ (f : E → ℝ), ContDiff ℝ 1 f →
    ∀ (x0 : E), method f x0 0 = x0)

#check (_root_.SatisfiesSpanCondition.sub_mem_span :
  SatisfiesSpanCondition method → ∀ (f : E → ℝ), ContDiff ℝ 1 f →
    ∀ (x0 : E) (k : ℕ), method f x0 k - x0 ∈
      Submodule.span ℝ (Set.range fun i : Fin k ↦ ∇ f (method f x0 i)))

end

#check (_root_.satisfiesSpanCondition_iff :
  ∀ (method : (E → ℝ) → E → ℕ → E), SatisfiesSpanCondition method ↔
    ∀ (f : E → ℝ), ContDiff ℝ 1 f → ∀ (x0 : E) (k : ℕ),
      method f x0 k - x0 ∈
        Submodule.span ℝ (Set.range fun i : Fin k ↦ ∇ f (method f x0 i)))
