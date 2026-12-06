/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch4.Assumption_4_4_1_Bound
public import Mathlib.Data.Nat.Size
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Order.Filter.Prod
public import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Direct-multiplication operation counts of §4.4

The source (Shoup, §4.4, formula (4.1)) computes the `m × m` product `C := AB` with `m ^ 3`
multiplications of numbers of length at most `ℓ` and, in the source's asymptotic accounting,
`m ^ 3` additions of numbers of length at most `len(M')`, where
`M' := Matrix.Bound m M = M ^ 2 * m`.
The exact addition count of the entry rule `c_{rt} = ∑ s, a_{rs} b_{st}` is `m - 1` additions per
entry, i.e. `m ^ 2 * (m - 1)` in total; this is at most `m ^ 3` and agrees with the source's
`m ^ 3` up to lower-order terms. The counts and the resulting operation-level cost are explicit
computable `ℕ` data, kept total in `m`, `M`, and `ℓ`.

The operation-level model `Matrix.DirectCost.operationCost m ℓ` of equation (4.2) charges the
`m ^ 3` multiplications at `ℓ ^ 2` each and the `m ^ 3` additions at the source bound
`ℓ + ℓ + len(m)` for `len(M')`; `cost_le_operationCost` ties the exact datum `cost m M ℓ` to it
in the source regime, and `operationCost_isBigO` is equation (4.2) itself.
-/

open Filter Asymptotics

open scoped Topology

public section

namespace Matrix
namespace DirectCost

/-- The number of long-integer multiplications of the direct product algorithm: one
multiplication `a_{rs} b_{st}` for each of the `m × m` entries and each of the `m` summation
indices, i.e. `m ^ 3`. Data-valued (`ℕ`), not a proposition. -/
def mulCount (m : ℕ) : ℕ :=
  m ^ 3

/-- The exact number of long-integer additions of the direct product algorithm: summing `m`
terms needs `m - 1` additions for each of the `m ^ 2` entries, i.e. `m ^ 2 * (m - 1)` additions.
Data-valued (`ℕ`), not a proposition. -/
def addCount (m : ℕ) : ℕ :=
  m ^ 2 * (m - 1)

/-- The operation-level cost of forming `C := AB` by formula (4.1): `m ^ 3` multiplications of
`ℓ`-bit numbers (cost `ℓ ^ 2` each) plus the exact `addCount m = m ^ 2 * (m - 1)` additions of
numbers of length at most `len(M') = Nat.size (Bound m M).natAbs` (cost `len(M')` each).
Data-valued (`ℕ`), not a proposition. -/
def cost (m : ℕ) (M : ℤ) (ℓ : ℕ) : ℕ :=
  mulCount m * ℓ ^ 2 + addCount m * Nat.size (Bound m M).natAbs

/-- Defining equation of the multiplication count: `mulCount m = m ^ 3`. -/
theorem mulCount_eq (m : ℕ) : mulCount m = m ^ 3 :=
  sorry

/-- Defining equation of the addition count: `addCount m = m ^ 2 * (m - 1)`. -/
theorem addCount_eq (m : ℕ) : addCount m = m ^ 2 * (m - 1) :=
  sorry

/-- The exact addition count is at most the source's `m ^ 3` additions: `addCount m ≤ m ^ 3`. -/
theorem addCount_le (m : ℕ) : addCount m ≤ m ^ 3 :=
  sorry

/-- Defining equation of the cost datum, exposing the formula
`m ^ 3 * ℓ ^ 2 + m ^ 2 * (m - 1) * len(M')` with `M' := Bound m M`. -/
theorem cost_eq (m : ℕ) (M : ℤ) (ℓ : ℕ) :
    cost m M ℓ = m ^ 3 * ℓ ^ 2 + m ^ 2 * (m - 1) * Nat.size (Bound m M).natAbs :=
  sorry

/-- The operation-level model of the direct product algorithm in the dimension `m` and the bit
length `ℓ` of the entries: the `m ^ 3` multiplications of the source, charged `ℓ ^ 2` each, plus
`m ^ 3` additions charged at the source bound `len(M') ≤ ℓ + ℓ + len(m)`. Data-valued (`ℕ`);
this is the cost whose big-`O` is equation (4.2). -/
def operationCost (m ℓ : ℕ) : ℕ :=
  mulCount m * ℓ ^ 2 + mulCount m * (ℓ + ℓ + Nat.size m)

/-- Defining equation of the operation-level model:
`operationCost m ℓ = m ^ 3 * ℓ ^ 2 + m ^ 3 * (ℓ + ℓ + len(m))`. -/
theorem operationCost_eq (m ℓ : ℕ) :
    operationCost m ℓ = m ^ 3 * ℓ ^ 2 + m ^ 3 * (ℓ + ℓ + Nat.size m) :=
  sorry

/-- Bridge of Exercise 4.4.2: in the source regime `0 < m`, `0 < M`, `2 ≤ M`, `m ≤ M`, with
`ℓ := len(M)`, the exact operation-level cost `cost m M ℓ` (exact additions charged at `len(M')`)
is at most the model `operationCost m ℓ` of equation (4.2). -/
theorem cost_le_operationCost {m : ℕ} {M : ℤ} {ℓ : ℕ}
    (hm : 0 < m) (hM : 0 < M) (hM2 : 2 ≤ M) (hmM : (m : ℤ) ≤ M)
    (hℓ : ℓ = lenBound M) :
    cost m M ℓ ≤ operationCost m ℓ :=
  sorry

/-- Equation (4.2) in the source regime: with `M` fixed (`2 ≤ M`) and `ℓ := lenBound M`,
the operation-level cost of the direct matrix product satisfies
`operationCost m ℓ = O(m ^ 3 ℓ ^ 2)` as `m` grows under `m ≤ M`. This uses the source's
`len(M') ≤ 2ℓ + len(m)`, which is `O(ℓ)` precisely in this regime; it is false with `M` fixed
as `m` grows beyond `M`. -/
theorem operationCost_isBigO {M : ℤ} (hM : 2 ≤ M) :
    (fun m : ℕ ↦ ((operationCost m (lenBound M) : ℕ) : ℝ)) =O[
        atTop ⊓ 𝓟 {m : ℕ | (m : ℤ) ≤ M}]
      (fun m : ℕ ↦ ((m ^ 3 * (lenBound M) ^ 2 : ℕ) : ℝ)) :=
  sorry

end DirectCost
end Matrix
