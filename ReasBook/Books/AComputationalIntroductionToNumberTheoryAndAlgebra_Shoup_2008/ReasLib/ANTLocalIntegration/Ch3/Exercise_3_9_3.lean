/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch3.Definition_3_9_1
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch3.Definition_3_9_1_WellBehaved

/-!
# Exercise 3.9.3 (= source Exercise 3.42): well-behaved implies strictly increasing

The source's §3.5 "Faster integer arithmetic" runs its comparison of the competing multiplication
algorithms under the standing hypothesis that the multiplication cost `M` is a *well-behaved
complexity function*: `M` maps positive integers to positive real numbers, and there is a constant
`γ ≥ 1` with `1 ≤ M (a + b) / (M a + M b) ≤ γ` for all positive integers `a`, `b`
(`Ch3/Definition_3_9_1_WellBehaved.lean`).

Source Exercise 3.42 asks to show that such an `M` is strictly increasing. This file states that
exercise on its own objects and quantifiers:

* `WellBehavedComplexity.strictMonoOn_pos` — the strict increase on the source's positive integers,
  in the canonical `StrictMonoOn` surface;
* `WellBehavedComplexity.monotoneOn_pos` — the order-theoretic non-strict normal form the
  later running-time comparisons consume;
* `WellBehavedComplexity.lt_of_lt` — the source's pointwise argument form `M a < M b` for
  `0 < a` and `a < b`, the apply companion of the two order-theoretic clauses;
* `WellBehavedComplexity.strictMonoOn_pos_of_isWellBehaved` — the same exercise read through the
  source-faithful alias `isWellBehaved`.

The reusable owner `WellBehavedComplexity.WellBehaved`, the canonical theorem
`WellBehavedComplexity.strictMonoOn_pos` and its `monotoneOn_pos`/`lt_of_lt` companions live in
`Ch3/Definition_3_9_1_WellBehaved.lean` and are restated here as the exercise's labeled `#check`
entry. The one declaration this file adds is the source's own wording through the alias
`WellBehavedComplexity.isWellBehaved`; its body is `sorry`, since the STATEMENT stage supplies
statements only.
-/

public section

namespace WellBehavedComplexity

-- Exercise 3.9.3 (1)/(2) (source Exercise 3.42): the textbook exercise restates that a
-- well-behaved complexity function is strictly increasing. Its objects are the reusable owner
-- `WellBehavedComplexity.WellBehaved` of the §3.5 hypothesis and the canonical order-theoretic
-- surface `StrictMonoOn M {n : ℕ | 0 < n}`; the exercise's clauses are the existing statements
-- checked below, and its own wording is supplied by `strictMonoOn_pos_of_isWellBehaved`.
#check WellBehavedComplexity.WellBehaved
#check WellBehavedComplexity.strictMonoOn_pos
#check WellBehavedComplexity.monotoneOn_pos
#check WellBehavedComplexity.lt_of_lt
#check StrictMonoOn
#check MonotoneOn

/-- Exercise 3.9.3 (source spelling) (source Exercise 3.42): the exercise's own wording — a
well-behaved complexity function is strictly increasing — read through the source-facing alias
`WellBehavedComplexity.isWellBehaved`. -/
theorem strictMonoOn_pos_of_isWellBehaved {M : ℕ → ℝ} (h : isWellBehaved M) :
    StrictMonoOn M {n : ℕ | 0 < n} :=
  sorry

end WellBehavedComplexity

-- Canonical anchors for this exercise: the reusable owner of the §3.5 hypothesis, its constant and
-- ratio API, the exercise's statements, and the chapter's `len` notation.
#check WellBehavedComplexity.WellBehaved
#check WellBehavedComplexity.isWellBehaved
#check WellBehavedComplexity.chosenGamma
#check WellBehavedComplexity.ratio_le_gamma
#check WellBehavedComplexity.strictMonoOn_pos
#check WellBehavedComplexity.monotoneOn_pos
#check WellBehavedComplexity.lt_of_lt
#check StrictMonoOn
#check MonotoneOn
#check Nat.size

end
