/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.Nat.Size
public import Mathlib.Data.Nat.Basic
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Cost data for computing one decimal digit of `s / t` (Exercise 4.9.3)

This module is the reusable foundation for `Ch4/Exercise_4_9_3.lean` (source Exercise 4.20, §4.6.3
"Applications to symbolic algebra"): given integers `s, t, k` with `0 ≤ s < t` and `k > 0`, the
`k`-th digit of the decimal expansion of `s / t` can be computed in time
`O (len k · len t ^ 2)`.

The digit value itself already has canonical owners in the repository:
`digits s t i = ⌊10 ^ i * s / t⌋ % 10` (`Ch4.Remark_4_7_1_Digits`) and the iterative owner
`DigitExpansion.aliceZ s t i` together with its identity `DigitExpansion.aliceZ_eq_digit`
(`Ch4.Algorithm_4_7_1_Iteration`). Those are reused, not re-owned.

What is genuinely new is the *cost* of extracting a single digit. As elsewhere in the chapter, `len`
is the bit length `Nat.size`. Following the chapter's cost-oracle pattern
(`Ch3.Exercise_3_9_13_ConversionCost`, `Ch3.Exercise_3_7_18_ReductionCost`,
`Ch4.Exercise_4_1_7_Machine`), the assumed digit-extraction algorithm together with its operation
count and its per-instance budget is bundled as the data-carrying structure `DigitCost`; the explicit
right-hand side `O (len k · len t ^ 2)` is the concrete `ℕ`-valued `digitCostBound`. Everything is
concrete `ℕ` data with only the `Prop`-valued budget and asymptote deferred; no `Classical.choice`
and no `sorryAx` appears on the non-`Prop` data side.
-/

open Filter Asymptotics

open scoped Topology

@[expose] public section

namespace DigitExpansion

/-- The explicit right-hand side of the source's `O (len k · len t ^ 2)` running-time estimate for
the `k`-th decimal digit of `s / t`: the `ℕ`-valued owner `Nat.size k * Nat.size t ^ 2`, where
`Nat.size` is the chapter's `len` (bit length). This is deterministic data usable without any cost
oracle. -/
def digitCostBound (k t : ℕ) : ℕ :=
  Nat.size k * Nat.size t ^ 2

/-- Defining equation of the cost bound: `digitCostBound k t = Nat.size k * Nat.size t ^ 2`, i.e. the
source's `len k · len t ^ 2` written with the repository's `len` owner `Nat.size`. -/
theorem digitCostBound_eq (k t : ℕ) : digitCostBound k t = Nat.size k * Nat.size t ^ 2 :=
  rfl

/-- A digit-extraction algorithm of the source's type: given `k` and `t` it stores an explicit
operation count `digitSteps k t : ℕ` (real data, not an existence witness) and the trusted budget
that this count is dominated by the source's `O (len k · len t ^ 2)` right-hand side
`digitCostBound k t`. This is the algorithm whose running time Exercise 4.9.3 bounds, made nameable
so that the claim can be stated about it and later reused. -/
structure DigitCost where
  /-- The digit-extraction algorithm's operation count at `(k, t)`: the number of elementary
  operations the algorithm performs to produce the `k`-th digit of `s / t`. -/
  digitSteps : ℕ → ℕ → ℕ
  /-- The source's running-time budget for the algorithm: at every `(k, t)` the stored count is
  dominated by `digitCostBound k t = len k · len t ^ 2`. -/
  steps_le_bound : ∀ k t : ℕ, digitSteps k t ≤ digitCostBound k t

/-- Companion constructor for `DigitCost` from the source's raw data: a concrete operation count
`steps : ℕ → ℕ → ℕ` together with its running-time budget. This is the visible meaningful `def` that
builds the structure from real data; it registers no instance. -/
def DigitCost.ofSteps (steps : ℕ → ℕ → ℕ) (steps_le_bound : ∀ k t : ℕ, steps k t ≤ digitCostBound k t) :
    DigitCost where
  digitSteps := steps
  steps_le_bound := steps_le_bound

/-- The defining content of a `DigitCost` algorithm, exhibiting the stored operation count together
with the source's running-time budget: a single `(k, t)`-indexed count `D.digitSteps` is dominated by
`digitCostBound k t = len k · len t ^ 2` at every pair. This is the source-semantic `_spec` companion
for `DigitCost`. -/
theorem DigitCost.spec (D : DigitCost) :
    ∀ k t : ℕ, D.digitSteps k t ≤ digitCostBound k t :=
  sorry

/-- The operation count of a digit-extraction algorithm `D` at `(k, t)` is dominated by
`digitCostBound k t = len k · len t ^ 2`, the running-time clause of the source's claim read as a
named projection. -/
theorem DigitCost.digitSteps_le_bound (D : DigitCost) (k t : ℕ) :
    D.digitSteps k t ≤ digitCostBound k t :=
  sorry

/-- The non-`Prop` operation count of the digit-extraction algorithm `D`: its stored step function
`D.digitSteps` exposed as a standalone `ℕ`-valued function of `(k, t)`. This is concrete data (the
value is the oracle's field), not an existence witness. -/
def DigitCost.digitStepCount (D : DigitCost) (k t : ℕ) : ℕ :=
  D.digitSteps k t

/-- Defining equation of the algorithm's operation count: `D.digitStepCount k t` is the oracle's
stored step function at `(k, t)`. -/
theorem DigitCost.digitStepCount_eq (D : DigitCost) (k t : ℕ) :
    D.digitStepCount k t = D.digitSteps k t :=
  rfl

/-- The source's `O (len k · len t ^ 2)` estimate read through mathlib's canonical
`Asymptotics.IsBigO`: the bound `digitCostBound k t = len k · len t ^ 2` is `O` of `k · t ^ 2` as the
pair `(k, t) → ∞`, both sides cast into `ℝ`. This is the canonical-form companion that lets
downstream items consume the cost bound as an asymptotic statement in the chapter's `=O[atTop]`
style. -/
theorem DigitCost.digitCostBound_isBigO :
    (fun p : ℕ × ℕ ↦ ((digitCostBound p.1 p.2 : ℕ) : ℝ)) =O[atTop]
      (fun p : ℕ × ℕ ↦ ((p.1 * p.2 ^ 2 : ℕ) : ℝ)) :=
  sorry

end DigitExpansion

end
