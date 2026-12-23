/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import ReasLib.Optimization.Algorithms.RegularizedNewton.Backtracking

universe u

namespace CubicRegularizationBacktracking

#check (_root_.CubicRegularizationBacktracking.acceptingExponents :
  ∀ {X : Type u}, (X → ℝ) → (ℝ → X → X) → (ℝ → X → ℝ) → X → ℝ → Set ℕ)

#check (_root_.CubicRegularizationBacktracking.mem_acceptingExponents_iff :
  ∀ {X : Type u} (f : X → ℝ) (stepMap : ℝ → X → X) (modelValue : ℝ → X → ℝ)
    (xk : X) (Mk : ℝ) (i : ℕ),
    i ∈ acceptingExponents f stepMap modelValue xk Mk ↔
      f (stepMap ((2 : ℝ) ^ i * Mk) xk) ≤ modelValue ((2 : ℝ) ^ i * Mk) xk)

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap04/Definition_4_1_17.lean

Definition 4.1.17 lies in the cubic-regularization backtracking domain.

Relevant declarations sampled before refining:
* `RegularizedNewton.acceptingParameters` and
  `RegularizedNewton.mem_acceptingParameters_iff` in `Definition_4_1_16`, the canonical owner
  of the acceptance condition for a trial regularization parameter;
* `GeneralIterativeScheme.IsAnalyticalComplexity` in `Chap01/Definition_1_2_11`, which keeps the
  source-facing least stage directly as an `IsLeast` owner;
* `stopIndexAt` / `stopIndexAt_isLeast` in `Chap02/Algorithm_2_11`, the project's local
  `Nat.find` pattern for first accepted indices;
* `Nat.isLeast_find` in mathlib, the standard least-natural-number API.

Best owner abstraction:
* source-facing: the set of accepted backtracking exponents `i` for which `2^i M_k` is an
  accepting parameter, together with its least element `i_k`;
* core/canonical: `RegularizedNewton.acceptingParameters f stepMap modelValue xk` and
  `IsLeast (acceptingExponents ...) iₖ`;
* bridge/view: `mem_acceptingExponents_iff`.

Primitive data:
* the current regularization estimate `M_k`;
* existence of an accepted backtracking exponent.

Derived API:
* minimality and acceptance of the chosen exponent;
* failure of all smaller exponents;
* the accepted regularization, next iterate, and next regularization;
* the witness-free bridge `IsNextRegularization` for downstream trajectory statements.

The interval condition `M_k ∈ [L₀, 2L]` remains theorem-level auxiliary data downstream, rather
than primitive owner data for the intrinsic update objects themselves. -/
#check (_root_.CubicRegularizationBacktracking.index :
  ∀ {X : Type u} (f : X → ℝ) (stepMap : ℝ → X → X) (modelValue : ℝ → X → ℝ)
    (xk : X) (Mk : ℝ), (acceptingExponents f stepMap modelValue xk Mk).Nonempty → ℕ)

#check (_root_.CubicRegularizationBacktracking.index_isLeast :
  ∀ {X : Type u} (f : X → ℝ) (stepMap : ℝ → X → X) (modelValue : ℝ → X → ℝ)
    (xk : X) (Mk : ℝ) (hAccepts : (acceptingExponents f stepMap modelValue xk Mk).Nonempty),
    IsLeast (acceptingExponents f stepMap modelValue xk Mk)
      (index f stepMap modelValue xk Mk hAccepts))

#check (_root_.CubicRegularizationBacktracking.index_mem_acceptingExponents :
  ∀ {X : Type u} (f : X → ℝ) (stepMap : ℝ → X → X) (modelValue : ℝ → X → ℝ)
    (xk : X) (Mk : ℝ) (hAccepts : (acceptingExponents f stepMap modelValue xk Mk).Nonempty),
    index f stepMap modelValue xk Mk hAccepts ∈ acceptingExponents f stepMap modelValue xk Mk)

#check (_root_.CubicRegularizationBacktracking.acceptedRegularization :
  ∀ {X : Type u} (f : X → ℝ) (stepMap : ℝ → X → X) (modelValue : ℝ → X → ℝ)
    (xk : X) (Mk : ℝ), (acceptingExponents f stepMap modelValue xk Mk).Nonempty → ℝ)

#check (_root_.CubicRegularizationBacktracking.nextIterate :
  ∀ {X : Type u} (f : X → ℝ) (stepMap : ℝ → X → X) (modelValue : ℝ → X → ℝ)
    (xk : X) (Mk : ℝ), (acceptingExponents f stepMap modelValue xk Mk).Nonempty → X)

#check (_root_.CubicRegularizationBacktracking.nextRegularization :
  ∀ {X : Type u} (f : X → ℝ) (stepMap : ℝ → X → X) (modelValue : ℝ → X → ℝ)
    (xk : X) (Mk L0 : ℝ), (acceptingExponents f stepMap modelValue xk Mk).Nonempty → ℝ)

#check (_root_.CubicRegularizationBacktracking.nextRegularization_eq :
  ∀ {X : Type u} (f : X → ℝ) (stepMap : ℝ → X → X) (modelValue : ℝ → X → ℝ)
    (xk : X) (Mk L0 : ℝ)
    (hAccepts hAccepts' : (acceptingExponents f stepMap modelValue xk Mk).Nonempty),
    nextRegularization f stepMap modelValue xk Mk L0 hAccepts =
      nextRegularization f stepMap modelValue xk Mk L0 hAccepts')

#check (_root_.CubicRegularizationBacktracking.IsNextRegularization :
  ∀ {X : Type u}, (X → ℝ) → (ℝ → X → X) → (ℝ → X → ℝ) → X → ℝ → ℝ → ℝ → Prop)

#check (_root_.CubicRegularizationBacktracking.IsNextRegularization.eq :
  ∀ {X : Type u} (f : X → ℝ) (stepMap : ℝ → X → X) (modelValue : ℝ → X → ℝ)
    (xk : X) (Mk : ℝ) {L0 Mk' : ℝ},
    IsNextRegularization f stepMap modelValue xk Mk L0 Mk' →
    ∀ hAccepts : (acceptingExponents f stepMap modelValue xk Mk).Nonempty,
      Mk' = nextRegularization f stepMap modelValue xk Mk L0 hAccepts)

#check (_root_.CubicRegularizationBacktracking.objective_nextIterate_le_modelValue :
  ∀ {X : Type u} (f : X → ℝ) (stepMap : ℝ → X → X) (modelValue : ℝ → X → ℝ)
    (xk : X) (Mk : ℝ) (hAccepts : (acceptingExponents f stepMap modelValue xk Mk).Nonempty),
    f (nextIterate f stepMap modelValue xk Mk hAccepts) ≤
      modelValue (acceptedRegularization f stepMap modelValue xk Mk hAccepts) xk)

#check (_root_.CubicRegularizationBacktracking.not_mem_acceptingExponents_of_lt_index :
  ∀ {X : Type u} (f : X → ℝ) (stepMap : ℝ → X → X) (modelValue : ℝ → X → ℝ)
    (xk : X) (Mk : ℝ) (hAccepts : (acceptingExponents f stepMap modelValue xk Mk).Nonempty)
    {j : ℕ}, j < index f stepMap modelValue xk Mk hAccepts →
      j ∉ acceptingExponents f stepMap modelValue xk Mk)

#check (_root_.CubicRegularizationBacktracking.le_nextRegularization :
  ∀ {X : Type u} (f : X → ℝ) (stepMap : ℝ → X → X) (modelValue : ℝ → X → ℝ)
    (xk : X) (Mk L0 : ℝ) (hAccepts : (acceptingExponents f stepMap modelValue xk Mk).Nonempty),
    L0 ≤ nextRegularization f stepMap modelValue xk Mk L0 hAccepts)

end CubicRegularizationBacktracking
