/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.IntRAM

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch3.Definition_3_9_1_WellBehaved
public import Mathlib.Data.Nat.Size

/-!
# Definition 3.9.2: the well-behaved complexity function hypothesis (restated)

The source's §3.5 "Faster integer arithmetic" introduces its standing hypothesis on the cost of
integer multiplication. The exercises of §3.5–§3.6 "explore the relationship between integer
multiplication and related problems", and for that they assume "that we have an algorithm that
multiplies two integers of length at most `ℓ` in time at most `M (ℓ)`, and "it is convenient (and
reasonable) to assume that `M` is a well-behaved complexity function". By this the source means that
`M` maps positive integers to positive real numbers, and that for some constant `γ ≥ 1` and all
positive integers `a` and `b`,

`1 ≤ M (a + b) / (M a + M b) ≤ γ`.

This item is the same mathematical definition as Definition 3.9.1, met a second time as the
preamble of the faster-arithmetic exercises; it does not introduce a new root owner. The reusable
formalized-math owner is `WellBehavedComplexity.WellBehaved` (a `Prop`-valued owner for the
proof-irrelevant *whether* content, with the data-carrying `WellBehavedComplexity.WithGamma` and the
choice-based projection `WellBehavedComplexity.chosenGamma` when the constant must be named). This
target therefore records the labeled source-facing entry as a canonical `#check` reuse together with
thin atomic bridges that read the source's own objects:

1. the two-sided ratio inequality `1 ≤ M (a + b) / (M a + M b)` (lower bound),
2. the two-sided ratio inequality `M (a + b) / (M a + M b) ≤ γ` at the chosen constant (upper bound),
3. the cost surface `M (len n)` in terms of the chapter's `len = Nat.size`.

The source's further preamble, "we assume that we have an algorithm that multiplies two integers of
length at most `ℓ` in time at most `M (ℓ)`", is prose that sets up the exercises rather than a
mathematical definition, so it is not reified here as a cost-certificate owner; the chapter's cost
statements are the ratio and `M (len n)` surfaces above.

The source's display is genuinely two-sided and both halves are real conditions of the definition:
the lower bound `M a + M b ≤ M (a + b)` rules out bounded functions such as `M ≡ 1`, and the upper
bound carries the growth information. The owner therefore stores positivity, the lower-bound clause
(`WellBehavedComplexity.WellBehaved.add_mono`), and the constant `γ ≥ 1` with the upper bound. The
normalization `γ ≥ 1` itself is a redundancy (it follows at `a = b` from the upper bound, see
`WellBehavedComplexity.one_le_gamma`), so it is recorded only as companion API rather than
duplicated as an independent assumption.
-/

public section

namespace WellBehavedComplexity

/-- Definition 3.9.2 (1) (the §3.5 standing hypothesis, canonical reuse): the source's *well-behaved
complexity function* is exactly the existing reusable owner `WellBehavedComplexity.WellBehaved`. The
source's display `1 ≤ M (a + b) / (M a + M b) ≤ γ` together with positivity on the positive integers
is the owner's three conditions: positivity, the lower-bound clause `M a + M b ≤ M (a + b)`, and the
existence of a constant `γ ≥ 1` bounding the ratio above. The source's normalization `γ ≥ 1` is
already part of the owner's `exists_gamma` field. This `_iff` records that two-sided reading of the
source text against the existing owner rather than introducing a second owner. -/
theorem wellBehavedComplexityFunction_iff_owner (M : ℕ → ℝ) :
    (∀ a : ℕ, 0 < a → 0 < M a) ∧
        (∀ a b : ℕ, 0 < a → 0 < b → M a + M b ≤ M (a + b)) ∧
          (∃ γ : ℝ, 1 ≤ γ ∧ ∀ a b : ℕ, 0 < a → 0 < b → M (a + b) ≤ γ * (M a + M b)) ↔
      WellBehavedComplexity.WellBehaved M :=
  sorry

/-- Definition 3.9.2 (2) (lower ratio bound, on the source's objects): for a well-behaved complexity
function `M` and all positive integers `a`, `b`, the source's inequality
`1 ≤ M (a + b) / (M a + M b)` holds. This is the lower half of the source's two-sided display; it is
a genuine consequence of the owner's lower-bound clause `M a + M b ≤ M (a + b)` together with its
positivity, and it is available on the owner as `WellBehavedComplexity.one_le_ratio`. -/
theorem one_le_ratio_of_wellBehaved {M : ℕ → ℝ} (h : WellBehavedComplexity.WellBehaved M)
    {a b : ℕ} (ha : 0 < a) (hb : 0 < b) : 1 ≤ M (a + b) / (M a + M b) :=
  sorry

/-- Definition 3.9.2 (3) (upper ratio bound, on the source's objects): for a well-behaved complexity
function `M` the source's inequality `M (a + b) / (M a + M b) ≤ γ` holds at the chosen constant
`γ = WellBehavedComplexity.chosenGamma M h`, for all positive integers `a`, `b`. This is the
informative half of the source's definition, at the named constant; it is available on the owner as
`WellBehavedComplexity.ratio_le_gamma`. -/
theorem ratio_le_chosenGamma_of_wellBehaved {M : ℕ → ℝ}
    (h : WellBehavedComplexity.WellBehaved M) {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    M (a + b) / (M a + M b) ≤ WellBehavedComplexity.chosenGamma M h :=
  sorry

/-- Definition 3.9.2 (4) (chapter cost surface, positive integers only): in the chapter's `len`
notation the length of a positive integer `n` is its bit length `n.size`, and for a well-behaved `M`
the assumed multiplication cost of `n` is nonnegative, `0 ≤ M (len n) = M n.size`. This records the
source's habitual `M (len n)` cost at a fixed `M`. The positivity side condition is necessary: the
source's `M` is only constrained on positive integers, while `Nat.size 0 = 0`, so the owner says
nothing about `M 0`; for `0 < n` we have `0 < n.size` (`Nat.size_pos.mpr hn`), whence `0 < M n.size`
by `WellBehavedComplexity.pos_apply`. -/
theorem cost_nonneg_of_wellBehaved {M : ℕ → ℝ} (h : WellBehavedComplexity.WellBehaved M) {n : ℕ}
    (hn : 0 < n) : 0 ≤ M n.size :=
  sorry


/-- The two formulations express the same positive superadditive cost and
uniform upper ratio. -/
theorem wellBehaved_iff_RAM (M : ℕ → ℝ) :
    WellBehaved M ↔ ANTLocal.IntRAM.WellBehaved M := by
  sorry

/-- The standing hypotheses for the faster arithmetic exercises. -/
def HasWellBehavedMultiplication (M : ℕ → ℝ) : Prop :=
  WellBehaved M ∧ ANTLocal.IntRAM.MultiplicationTimeBound M

end WellBehavedComplexity

-- Canonical anchors for this item: the reusable owner and its data-carrying and choice-based
-- forms, the source's two ratio halves, and the chapter's `len = Nat.size` reading.
#check WellBehavedComplexity.WellBehaved
#check WellBehavedComplexity.WithGamma
#check WellBehavedComplexity.chosenGamma
#check WellBehavedComplexity.pos_apply
#check WellBehavedComplexity.one_le_ratio
#check WellBehavedComplexity.ratio_le_gamma
#check WellBehavedComplexity.ratio_bounds
#check WellBehavedComplexity.spec
#check WellBehavedComplexity.powerLaw
#check Nat.size
#check Nat.size_pos

end
