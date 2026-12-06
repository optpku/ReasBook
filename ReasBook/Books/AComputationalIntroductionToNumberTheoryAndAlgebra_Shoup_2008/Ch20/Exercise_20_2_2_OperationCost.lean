/-
Authors: Yankun Wang
-/

module

public import Mathlib.Analysis.Asymptotics.Defs

/-!
# Operation costs for successive `q`-th powering

Reusable cost data for `Ch20/Exercise_20_2_2.lean` (source Exercise 20.2.2, §20.2 of Shoup,
*A Computational Introduction to Number Theory and Algebra*). With `q = #F` and
`ℓ = deg f`, and `F ⊆ E = F[X]/(f)` of degree `ℓ`:

- successive `q`-th powering determines the degree `k` and computes the conjugates
  `α, α^q, …, α^(q^(k-1))` using `O(k · len q)` operations in `E`;
- each operation in `E` costs `O(ℓ²)` operations in `F`, hence the whole computation uses
  `O(k · ℓ² · len q)` operations in `F`.

`poweringCost`, `rangeCost`, `sourcePoweringCost` and `sourceConjugateCost` are the concrete
natural-number operation counts; their `IsBigO` companion theorems are the proof
obligations. The length of an integer is `Nat.size` (bit length with `Nat.size 0 = 0`).
-/

public section

open Filter Asymptotics

namespace MinpolyFrobenius

/-- The number of operations in `E` used by the scan itself: one application of the `q`-th
powering at each of the `k` steps, each costing `eCost q` operations in `E`. -/
def poweringCost (eCost : ℕ → ℕ) (q k : ℕ) : ℕ :=
  k * eCost q

/-- The setup cost of the source's scan before the loop, namely `baseCost` operations in `E`. -/
def rangeCost (baseCost : ℕ) : ℕ :=
  baseCost

/-- The source's operation bound `k · len q` in `E`, with `len q = Nat.size q`. -/
def sourcePoweringCost (q k : ℕ) : ℕ :=
  k * q.size

/-- The source's operation bound `k · ℓ² · len q` in `F`: each of the `k` steps performs the
`q`-th powering operation in `E`, at cost `ℓ²` operations in `F`, and `len q = Nat.size q`
bounds the length of the exponent `q`. -/
def sourceConjugateCost (ell q k : ℕ) : ℕ :=
  k * ell ^ 2 * q.size

/-- The `E`-level cost of the scan with concrete `k` powering steps and setup cost `baseCost`:
the setup plus `k` applications of a `q`-th powering, each costing `eCost q` operations in `E`. -/
def scanCost (eCost : ℕ → ℕ) (baseCost q k : ℕ) : ℕ :=
  rangeCost baseCost + poweringCost eCost q k

/-- The `F`-level cost of the scan: every operation in `E` costs at most `ell ^ 2` operations in
`F` for an extension `E/F` of degree at most `ell`. -/
def convertCost (ell : ℕ) (costE : ℕ) : ℕ :=
  ell ^ 2 * costE

/-- The total `F`-level cost of the scan, the conversion of its concrete `E`-level count. -/
def totalCost (ell : ℕ) (eCost : ℕ → ℕ) (baseCost q k : ℕ) : ℕ :=
  convertCost ell (scanCost eCost baseCost q k)

/-- The defining formula of `scanCost`. -/
theorem scanCost_eq (eCost : ℕ → ℕ) (baseCost q k : ℕ) :
    scanCost eCost baseCost q k = baseCost + k * eCost q :=
  sorry

/-- The defining formula of `convertCost`. -/
theorem convertCost_eq (ell costE : ℕ) : convertCost ell costE = ell ^ 2 * costE :=
  sorry

/-- The defining formula of `totalCost`: `ell ^ 2 * (baseCost + k * eCost q)`. -/
theorem totalCost_eq (ell : ℕ) (eCost : ℕ → ℕ) (baseCost q k : ℕ) :
    totalCost ell eCost baseCost q k = ell ^ 2 * (baseCost + k * eCost q) :=
  sorry

/-- The `E`-level scan cost with one operation per powering step is bounded by
`(baseCost + k) · len q` for `q ≥ 1`. -/
theorem scanCost_le_of_eCost (baseCost q k : ℕ) (hq : 0 < q) :
    scanCost (fun _ ↦ 1) baseCost q k ≤ (baseCost + k) * q.size :=
  sorry

/-- The total `F`-level cost of the scan is `O(k · ell² · len q)` for a fixed finite field size
`q`, extension degree bound `ell ≥ 1`, and per-powering cost `eCost q ≤ C · len q`. -/
theorem totalCost_isBigO (ell q : ℕ) (eCost : ℕ → ℕ) (baseCost : ℕ) (C : ℕ) (ell_pos : 0 < ell)
    (hcost : eCost q ≤ C * q.size) :
    (fun k : ℕ ↦ (totalCost ell eCost baseCost q k : ℝ)) =O[atTop]
      (fun k : ℕ ↦ (k : ℝ) * (ell : ℝ) ^ 2 * (q.size : ℝ)) :=
  sorry

/-- The total `F`-level cost of the scan is `O(k · ell² · len q)` for a finite field of varying
size `q`, an extension degree bound `0 < ell n`, and a per-powering cost
`eCost n ≤ C · len (q n)`. -/
theorem totalCost_uniform_isBigO (ell q eCost k : ℕ → ℕ) (baseCost : ℕ → ℕ) (C : ℕ)
    (ell_pos : ∀ n : ℕ, 0 < ell n) (hcost : ∀ n : ℕ, eCost n ≤ C * (q n).size) :
    (fun n : ℕ ↦ (totalCost (ell n) (eCost n) (baseCost n) (q n) (k n) : ℝ)) =O[atTop]
      (fun n : ℕ ↦ (k n : ℝ) * (ell n : ℝ) ^ 2 * ((q n).size : ℝ)) :=
  sorry

/-- The defining formula of `poweringCost`: `k` applications of a `q`-th powering. -/
theorem poweringCost_eq (eCost : ℕ → ℕ) (q k : ℕ) : poweringCost eCost q k = k * eCost q :=
  sorry

/-- The defining formula of `rangeCost`. -/
theorem rangeCost_eq (baseCost : ℕ) : rangeCost baseCost = baseCost :=
  sorry

/-- The defining formula of `sourcePoweringCost`. -/
theorem sourcePoweringCost_eq (q k : ℕ) : sourcePoweringCost q k = k * q.size :=
  sorry

/-- The defining formula of `sourceConjugateCost`. -/
theorem sourceConjugateCost_eq (ell q k : ℕ) :
    sourceConjugateCost ell q k = k * ell ^ 2 * q.size :=
  sorry

/-- The per-step scan cost is `O(eCost q)` as the length `k` grows. -/
theorem poweringCost_isBigO (eCost : ℕ → ℕ) (q : ℕ) :
    (fun k : ℕ ↦ (poweringCost eCost q k : ℝ)) =O[atTop] (fun k : ℕ ↦ (eCost q : ℝ)) :=
  sorry

/-- The setup cost `rangeCost baseCost` is bounded by a constant. -/
theorem rangeCost_isBigO (baseCost : ℕ) :
    (fun _ : ℕ ↦ (rangeCost baseCost : ℝ)) =O[atTop] (fun _ : ℕ ↦ (1 : ℝ)) :=
  sorry

/-- The source's `E`-level count `k · len q` is `O(k · len q)`. -/
theorem sourcePoweringCost_isBigO (q : ℕ) :
    (fun k : ℕ ↦ (sourcePoweringCost q k : ℝ)) =O[atTop]
      (fun k : ℕ ↦ (k : ℝ) * (q.size : ℝ)) :=
  sorry

/-- The source's `F`-level count `k · ℓ² · len q` is `O(k · ℓ² · len q)`. -/
theorem sourceConjugateCost_isBigO (ell q : ℕ) :
    (fun k : ℕ ↦ (sourceConjugateCost ell q k : ℝ)) =O[atTop]
      (fun k : ℕ ↦ (k : ℝ) * (ell : ℝ) ^ 2 * (q.size : ℝ)) :=
  sorry

/-- The total `E`-level cost of the scan, the setup `baseCost` plus `k` powerings of cost `1`
each, is `O(k · len q)` for `q ≥ 1`. -/
theorem extCost_isBigO (baseCost q : ℕ) (hq : 0 < q) :
    (fun k : ℕ ↦ ((rangeCost baseCost + poweringCost (fun _ ↦ 1) q k : ℕ) : ℝ)) =O[atTop]
      (fun k : ℕ ↦ (k : ℝ) * (q.size : ℝ)) :=
  sorry

end MinpolyFrobenius

end
