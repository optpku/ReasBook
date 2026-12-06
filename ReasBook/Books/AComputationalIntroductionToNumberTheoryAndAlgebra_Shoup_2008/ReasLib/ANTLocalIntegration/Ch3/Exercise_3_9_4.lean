/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch3.Exercise_3_9_4_AverageCost
public import Mathlib.Data.Nat.Size

/-!
# Exercise 3.9.4 (= source Exercise 3.43): the doubling criterion for well-behaved complexity

The source's §3.5 "Faster integer arithmetic" assumes for its running-time statements that the
multiplication cost `M` is a *well-behaved complexity function*
(`Ch3.Definition_3_9_1_WellBehaved`).
Source Exercise 3.43 gives a practical certificate for that hypothesis: if the average cost

`N ℓ := M ℓ / ℓ`

is a non-decreasing function of the length and the doubling ratio `M (2 * ℓ) / M ℓ` is `O (1)`, then
`M` is well-behaved. This is the converse direction of Exercise 3.42, which derives strict
monotonicity (hence a bounded ratio) from well-behavedness.

The reusable positivity condition, the hypotheses `NondecreasingAverage` and `DoublingBounded`, and
the derivation `DoublingBounded.wellBehaved` live in `Ch3.Exercise_3_9_4_AverageCost`. This target
file records the labeled source-facing entry `averageNondecreasing_wellBehaved` (the source's two
named hypotheses stated directly), together with the companion bundle form
`doublingBounded_wellBehaved` and the unbundled hypothesis form `isWellBehaved_of_doublingBounded`
on the normalized general-length doubling bound `M (2 * ℓ) ≤ bound * M ℓ` with `1 ≤ bound`.
Hypothesis 2 is stated directly through mathlib's `Asymptotics.IsBigO`; its deterministic form is
obtained from norm-boundedness (`Asymptotics.isBigO_one_iff`) at positive lengths together with
positivity, not from the foundation's `doublingRatio_isBigO_one_iff`, which is only an orientation
in one direction.
-/

open Filter Asymptotics

public section

namespace WellBehavedComplexity

/-- Exercise 3.9.4 (source Exercise 3.43): if the average cost `N ℓ := M ℓ / ℓ` is
non-decreasing in the length `ℓ` and the doubling ratio satisfies `M (2 * ℓ) / M ℓ = O (1)`, then
`M` is a well-behaved complexity function in the sense of `WellBehavedComplexity.WellBehaved`.
The positivity of `M` on positive lengths is part of the source's standing assumption on complexity
functions (`PositiveOnPos M`, not derivable from `N`-monotonicity). The `O (1)` bound is turned into
an explicit constant by a norm-boundedness argument (`Asymptotics.isBigO_one_iff` gives a uniform
norm bound eventually in `atTop`) together with the positivity of the ratio on positive lengths,
not by the foundation's one-directional `doublingRatio_isBigO_one_iff`. -/
theorem averageNondecreasing_wellBehaved {M : ℕ → ℝ} (hN : NondecreasingAverage M)
    (hpos : PositiveOnPos M)
    (hO : (fun ℓ : ℕ ↦ M (2 * ℓ) / M ℓ) =O[Filter.atTop] (fun _ : ℕ ↦ (1 : ℝ))) :
    WellBehaved M :=
  sorry

/-- The bundle form of the doubling criterion: a `DoublingBounded M` certificate bundles
positivity on positive lengths, non-decreasing average cost, and a constant `bound` with the
deterministic general-length bound `M (2 * ℓ) ≤ bound * M ℓ` for positive `ℓ`; it yields a
well-behaved complexity function with subadditivity constant `γ` derived from the bound, not
re-assumed. This is a companion stronger than `Exercise 3.9.4`, which only assumes `O (1)`. -/
theorem doublingBounded_wellBehaved {M : ℕ → ℝ} (h : DoublingBounded M) : WellBehaved M :=
  sorry

/-- The unbundled deterministic-bound companion to `Exercise 3.9.4`, a stronger hypothesis than the
source's `O (1)`: if `M` is positive on positive lengths, the average cost `N ℓ := M ℓ / ℓ` is
non-decreasing, the constant satisfies `1 ≤ bound`, and `M (2 * ℓ) ≤ bound * M ℓ` for every
positive `ℓ`, then `M` is well-behaved. The normalization `1 ≤ bound` is needed: without it a
small or nonpositive constant would be incompatible with `0 < M ℓ` on positive lengths. -/
theorem isWellBehaved_of_doublingBounded {M : ℕ → ℝ} (pos : PositiveOnPos M)
    (bound : ℝ) (hbound : 1 ≤ bound) (hN : NondecreasingAverage M)
    (hdb : ∀ ℓ : ℕ, 0 < ℓ → M (2 * ℓ) ≤ bound * M ℓ) : WellBehaved M :=
  sorry

end WellBehavedComplexity

-- Canonical anchors for this item: the owner of the conclusion, the positivity condition, the
-- hypothesis bundle and its derivation, and the canonical `O` owners.
#check WellBehavedComplexity.WellBehaved
#check WellBehavedComplexity.NondecreasingAverage
#check WellBehavedComplexity.PositiveOnPos
#check WellBehavedComplexity.DoublingBounded
#check WellBehavedComplexity.DoublingBounded.pos_apply
#check WellBehavedComplexity.DoublingBounded.one_step_le
#check WellBehavedComplexity.DoublingBounded.wellBehaved
#check WellBehavedComplexity.DoublingBounded.spec
#check WellBehavedComplexity.DoublingBounded.step_le
#check WellBehavedComplexity.doublingRatio
#check WellBehavedComplexity.doublingRatio_isBigO_one_iff
#check Asymptotics.IsBigO
#check Asymptotics.IsBigOWith

end
