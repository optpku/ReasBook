/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch3.Definition_3_2_3
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Int.Interval

@[expose] public section

/-!
# Exercise 3.2.12: transferring `f = O(g)` to the partial sums

The source (Exercise 3.12) lets `f` and `g` be functions defined on the integers `k`, `k + 1`, …,
with `g` eventually positive. For `n ≥ k` it sets

`F n := ∑_{i = k}^{n} f i` and `G n := ∑_{i = k}^{n} g i`.

It then asks to show that if `f = O(g)` and `G` is eventually positive, then `F = O(G)`. As in
Definition 3.2.3, `f = O(g)` is the canonical mathlib relation `f =O[atTop] g`. The sums are the
`Finset.Icc k n` partial sums; the source only defines `F` and `G` for `n ≥ k`, and the
convention `Finset.Icc k n = ∅` for `n < k` extends both to all `n` without affecting the
`atTop` conclusion. The eventual-positivity hypotheses are the chapter's
`Asymptotics.EventuallyPositive`.

The main labeled entry `Asymptotics.partialSumIsBigO` states the exercise. Its companion
`Asymptotics.partialSumIsBigO_spec` records the same conclusion in the source's own tail reading,
`|F n| ≤ c * G n` for some `c > 0` and all sufficiently large `n`, obtained from the canonical
bridge `Asymptotics.isBigO_atTop_iff_tail` of `Ch3.Definition_3_2_2`.
-/

open Asymptotics Filter Finset

namespace Asymptotics

public section

/-- Exercise 3.2.12 (1): let `f` and `g` be functions on the indices `k`, `k + 1`, …, with `g`
eventually positive, and write the partial sums `F n = ∑ i ∈ Finset.Icc k n, f i` and
`G n = ∑ i ∈ Finset.Icc k n, g i`. If `f =O[atTop] g` and `G` is eventually positive, then
`F =O[atTop] G`. -/
theorem partialSumIsBigO {f g : ℕ → ℝ} {k : ℕ}
    (hgpos : EventuallyPositive atTop g) (hfg : f =O[atTop] g)
    (hGpos : EventuallyPositive atTop fun n ↦ ∑ i ∈ Finset.Icc k n, g i) :
    (fun n ↦ ∑ i ∈ Finset.Icc k n, f i) =O[atTop] fun n ↦ ∑ i ∈ Finset.Icc k n, g i :=
  sorry

/-- Exercise 3.2.12 (2): under the hypotheses of the exercise on `f`, `g`, `F`, and `G`, the
big-O conclusion `F =O[atTop] G` expands into the source's tail condition: there are `c > 0` and
`n₀` with `|F n| ≤ c * G n` for all `n ≥ n₀`. This is the conclusion of the main statement read
through the canonical bridge `isBigO_atTop_iff_tail`, applied to the eventually positive `G`. -/
theorem partialSumIsBigO_spec {f g : ℕ → ℝ} {k : ℕ}
    (hgpos : EventuallyPositive atTop g) (hfg : f =O[atTop] g)
    (hGpos : EventuallyPositive atTop fun n ↦ ∑ i ∈ Finset.Icc k n, g i) :
    ∃ c, 0 < c ∧ ∃ n₀, ∀ n, n₀ ≤ n →
      |∑ i ∈ Finset.Icc k n, f i| ≤ c * ∑ i ∈ Finset.Icc k n, g i :=
  (isBigO_atTop_iff_tail (fun n ↦ ∑ i ∈ Finset.Icc k n, f i)
    (fun n ↦ ∑ i ∈ Finset.Icc k n, g i) hGpos).mp
    (partialSumIsBigO hgpos hfg hGpos)

/-- The source permits any integer start index k. -/
theorem partialSumIsBigO_int {f g : ℤ → ℝ} {k : ℤ}
    (hgpos : EventuallyPositive atTop g) (hfg : f =O[atTop] g)
    (hGpos : EventuallyPositive atTop fun n ↦ ∑ i ∈ Finset.Icc k n, g i) :
    (fun n ↦ ∑ i ∈ Finset.Icc k n, f i) =O[atTop] fun n ↦ ∑ i ∈ Finset.Icc k n, g i :=
  sorry

end

end Asymptotics
