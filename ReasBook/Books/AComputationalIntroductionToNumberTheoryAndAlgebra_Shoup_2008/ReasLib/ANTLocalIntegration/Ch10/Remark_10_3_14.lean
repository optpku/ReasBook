/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch10.Proposition_10_3_15_ProbCompositeRPBit
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Remark 10.3.14: known explicit bounds on `γ′(ℓ, k)`

Source (Shoup, §10.3.3, Remark 10.3.14, quoting Theorem 10.6 and a table): the function
`γ′(ℓ, k)`, the probability that Algorithm `RP′` with the `k`-round Miller–Rabin test outputs a
composite, has been studied a good deal. The explicit bound
`γ′(ℓ, 1) ≤ ℓ² · √(4^(2−ℓ))` is known for all `ℓ ≥ 2`, and upper bounds for specific `(ℓ, k)` have
been computed, recorded in a table of lower bounds for `−log₂(γ′(ℓ, k))` at
`ℓ = 200, 300, 400, 500, 600` and `k = 1, …, 5`.

The failure datum `Ch10.probCompositeRPBit l k = γ′(ℓ, k)` is owned by
`Ch10.Proposition_10_3_15_ProbCompositeRPBit`. The table is an explicit list of integer data
together with the meaning of its entries as lower bounds on `−log₂(γ′(ℓ, k))` when
`γ′(ℓ, k)` is positive.
-/

@[expose] public section

namespace Ch10

/-- Remark 10.3.14, explicit bound (Theorem 10.6): for all `ℓ ≥ 2`, the single-round failure
probability `γ′(ℓ, 1)` of Algorithm `RP′` satisfies `γ′(ℓ, 1) ≤ ℓ² · √(4^(2−ℓ))`. -/
theorem probCompositeRPBit_one_le (l : ℕ) (hl : 2 ≤ l) :
    probCompositeRPBit l 1 ≤ (l : ℝ) ^ 2 * (4 : ℝ) ^ (2 - Real.sqrt (l : ℝ)) := sorry

/-- The table of Remark 10.3.14: the computed lower bounds for `−log₂(γ′(ℓ, k))`, as triples
`(ℓ, k, v)` with `v ≤ −log₂(γ′(ℓ, k))` at `ℓ = 200, 300, 400, 500, 600` and `k = 1, …, 5`. -/
def probCompositeRPBitLogTable : List (ℕ × ℕ × ℕ) :=
  [(200, 1, 11), (300, 1, 19), (400, 1, 37), (500, 1, 56), (600, 1, 75),
   (200, 2, 25), (300, 2, 33), (400, 2, 46), (500, 2, 63), (600, 2, 82),
   (200, 3, 34), (300, 3, 44), (400, 3, 55), (500, 3, 70), (600, 3, 88),
   (200, 4, 41), (300, 4, 53), (400, 4, 63), (500, 4, 78), (600, 4, 95),
   (200, 5, 47), (300, 5, 60), (400, 5, 72), (500, 5, 85), (600, 5, 102)]

/-- Meaning of the table of Remark 10.3.14: when `γ′(ℓ, k)` is positive, each tabulated value `v`
bounds `−log₂(γ′(ℓ, k))` from below, i.e. `γ′(ℓ, k) ≤ 2^(-v)`. -/
theorem probCompositeRPBit_log_table_lowerBound {l k v : ℕ}
    (h : (l, k, v) ∈ probCompositeRPBitLogTable) (hpos : 0 < probCompositeRPBit l k) :
    (v : ℝ) ≤ -Real.logb 2 (probCompositeRPBit l k) := sorry

end Ch10

end
