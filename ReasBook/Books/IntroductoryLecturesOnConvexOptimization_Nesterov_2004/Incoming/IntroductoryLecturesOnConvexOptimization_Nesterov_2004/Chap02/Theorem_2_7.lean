/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import ReasLib.Optimization.StageBounds

universe u v

/- Primary domain: stage-restricted lower-complexity comparisons. The source theorem is used for
first-order arguments on `ℝⁿ`, but its statement only depends on the underlying stage sets and the
order structure of the objective values.

Relevant owner-style declarations sampled before refining:
* `Set.EqOn` in mathlib `Data.Set.Function`, the canonical owner notion of agreement on a set;
* `lowerBounds` in mathlib `Order.Bounds.Defs`, the canonical owner notion of a lower bound for an
  image set;
* `IsLeast` in mathlib `Order.Bounds.Defs`, the attained-minimum companion notion whose second
  field recovers the lower-bound data actually used here;
* `SatisfiesSpanCondition` in `Definition_2_9`, showing that linear-algebraic stage constraints
  belong upstream in the owner hypothesis that produces the stage sets, rather than in this
  comparison lemma itself;
* `coordinateSubspace` in `Text_2_13` / `Definition_2_12`, the chapter's canonical example of a
  concrete stage family whose underlying sets can later be passed to this theorem.

Best owner abstraction:
* source-facing: a family of stage sets `𝓛 : ℕ → Set E` and a family of ordered-valued
  objectives `f`;
* core/canonical: agreement on a stage set via `(𝓛 k).EqOn ...` and lower bounds via
  `fStar k ∈ lowerBounds (f k '' 𝓛 k)`;
* bridge/view: the chapter specialization from concrete coordinate subspaces or spans to their
  underlying sets.

Source/core/bridge triage:
* source-facing: Theorem 2.7's comparison of `f_p (x_k)` with the stage minimum value `f_k^*`
  over a prescribed feasible stage;
* core/canonical: the owner pair `EqOn` plus `lowerBounds` on the stage image set;
* bridge/view: specializing the generic set theorem to the chapter's concrete Euclidean stage
  subspaces.

Primitive data:
* the stage sets `𝓛`,
* the objective family `f`,
* the iterate family `x`,
* the lower-bound values `fStar`.

Derived API:
* if `x k ∈ 𝓛 k`, `f p` agrees with `f k` on `𝓛 k`, and `fStar k` is a lower bound for `f k`
  on `𝓛 k`, then `f p (x k) ≥ fStar k`;
* the attained-minimum source statement is then a thin companion obtained by projecting the
  lower-bound field from `IsLeast`.
-/

#check (_root_.StageBounds.lower_bound_le_terminal_value :
  ∀ {E : Type u} {β : Type v} [Preorder β]
    (p : ℕ) (𝓛 : ℕ → Set E) (f : ℕ → E → β) (x : ℕ → E) (fStar : ℕ → β),
    (∀ ⦃k : ℕ⦄, k ≤ p → x k ∈ 𝓛 k) →
    (∀ ⦃k : ℕ⦄, k ≤ p → (𝓛 k).EqOn (f p) (f k)) →
    (∀ ⦃k : ℕ⦄, k ≤ p → fStar k ∈ lowerBounds (f k '' 𝓛 k)) →
    ∀ {k : ℕ}, k ≤ p → f p (x k) ≥ fStar k)

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap02/Theorem_2_7.lean
Theorem 2.7 compares the terminal objective at a feasible iterate with the attained stage minimum.
-/
#check (_root_.StageBounds.minimum_le_terminal_value :
  ∀ {E : Type u} {β : Type v} [Preorder β]
    (p : ℕ) (𝓛 : ℕ → Set E) (f : ℕ → E → β) (x : ℕ → E) (fStar : ℕ → β),
    (∀ ⦃k : ℕ⦄, k ≤ p → x k ∈ 𝓛 k) →
    (∀ ⦃k : ℕ⦄, k ≤ p → (𝓛 k).EqOn (f p) (f k)) →
    (∀ ⦃k : ℕ⦄, k ≤ p → IsLeast (f k '' 𝓛 k) (fStar k)) →
    ∀ {k : ℕ}, k ≤ p → f p (x k) ≥ fStar k)
