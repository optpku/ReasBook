/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap03.Lemma_3_1_12

open scoped Pointwise Topology WithTopConvexAnalysis

universe u

/- Lemma 3.12 lies in the chapter's weighted-sum / subdifferential calculus for closed convex
`WithTop ℝ`-valued functions on the intrinsic ambient spaces already used by the chapter owners.

Relevant sampled declarations in this domain:
- `withTopEffectiveDomain_nonneg_weighted_add_eq_inter_of_pos` from `Lemma_3_1_12`
- `ClosedConvexFunction.nonneg_weighted_add` from `Lemma_3_1_12`
- `interior_effectiveDomain_nonneg_weighted_add_eq_of_pos` from `Lemma_3_1_12`
- `subdifferential_nonneg_weighted_add_eq_of_pos` from `Lemma_3_1_12`
- `withTopEffectiveDomain` from `Definition_3_3`
- `ClosedConvexFunction` from `Definition_3_1_1_5`
- `subdifferential` from `Definition_3_1_5`

Best owner abstraction:
- the canonical pointwise weighted sum
  `((α₁ : WithTop ℝ) • f₁ + (α₂ : WithTop ℝ) • f₂)`
- the ambient effective-domain, closed-convex, and subdifferential notions remain owned by the
  earlier chapter files sampled above
- the checks below use the weighted-sum theorems stated directly on the pointwise sum

Primitive data:
- none in this check-only file; the imported owner surface already carries the only primitive
  mathematical inputs, namely the scalars `α₁`, `α₂` and the summands `f₁`, `f₂`

Derived API:
- `withTopEffectiveDomain_nonneg_weighted_add_eq_inter_of_pos`
- `ClosedConvexFunction.nonneg_weighted_add`
- `interior_effectiveDomain_nonneg_weighted_add_eq_of_pos`
- `subdifferential_nonneg_weighted_add_eq_of_pos`

Source/core/bridge triage:
- source-facing: the three weighted-sum consequences in Lemma 3.12, now stated on the canonical
  pointwise weighted sum
- core/canonical: `withTopEffectiveDomain`, `ClosedConvexFunction`, `subdifferential`
- bridge/view: the positive-weight effective-domain identity and these checks

The pointwise weighted sum of two closed convex functions is closed convex for nonnegative
weights. A zero weight contributes the zero function everywhere, even where its summand
takes the value `⊤`. The effective-domain, interior, and subdifferential formulas below
require both weights to be strictly positive. -/

#check (_root_.withTopEffectiveDomain_nonneg_weighted_add_eq_inter_of_pos :
  ∀ {X : Type u} {f₁ f₂ : X → WithTop ℝ} {α₁ α₂ : ℝ},
    0 < α₁ → 0 < α₂ →
      dom ((α₁ : WithTop ℝ) • f₁ + (α₂ : WithTop ℝ) • f₂) = dom f₁ ∩ dom f₂)

#check (_root_.ClosedConvexFunction.nonneg_weighted_add :
  ∀ {X : Type u} [TopologicalSpace X] [AddCommMonoid X] [Module ℝ X] {α₁ α₂ : ℝ}
    {f₁ f₂ : X → WithTop ℝ},
    ClosedConvexFunction f₁ → ClosedConvexFunction f₂ → 0 ≤ α₁ → 0 ≤ α₂ →
      ClosedConvexFunction ((α₁ : WithTop ℝ) • f₁ + (α₂ : WithTop ℝ) • f₂))

#check (_root_.interior_effectiveDomain_nonneg_weighted_add_eq_of_pos :
  ∀ {X : Type u} {f₁ f₂ : X → WithTop ℝ} {α₁ α₂ : ℝ} [TopologicalSpace X],
    0 < α₁ → 0 < α₂ →
      interior (dom ((α₁ : WithTop ℝ) • f₁ + (α₂ : WithTop ℝ) • f₂)) =
        interior (dom f₁) ∩ interior (dom f₂))

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap03/Lemma_3_12.lean
Nesterov, Lemma 3.12. -/
#check (_root_.subdifferential_nonneg_weighted_add_eq_of_pos :
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    {f₁ f₂ : V → WithTop ℝ} {α₁ α₂ : ℝ},
    ClosedConvexFunction f₁ → ClosedConvexFunction f₂ → 0 < α₁ → 0 < α₂ →
    ∀ {x : V}, x ∈ interior (dom ((α₁ : WithTop ℝ) • f₁ + (α₂ : WithTop ℝ) • f₂)) →
      ∂ (((α₁ : WithTop ℝ) • f₁ + (α₂ : WithTop ℝ) • f₂))(x) =
        α₁ • ∂ f₁(x) + α₂ • ∂ f₂(x))
