/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch3.Definition_3_2_1_Eventually
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Int.Interval

/-!
# Exercise 3.2.14: transferring `f ~ g` to the partial sums

The source (Exercise 3.14) lets `f` and `g` be functions defined on the integers `k`, `k + 1`, …,
both eventually positive. For `n ≥ k` it sets

`F n := ∑_{i = k}^{n} f i` and `G n := ∑_{i = k}^{n} g i`.

It then asks to show that if `f ∼ g` and `G n → ∞` as `n → ∞`, then `F ∼ G`. The chapter's `∼` is
the canonical mathlib asymptotic equivalence along `atTop`, `f ~[atTop] g`, and the sums are the
`Finset.Icc k n` partial sums (empty whenever `n < k`, harmless for the `atTop` conclusion).
The eventual-positivity hypotheses are the chapter's `Asymptotics.EventuallyPositive`, and
`G n → ∞` is `Tendsto G atTop atTop`.

The main labeled entry `Asymptotics.partialSum_isEquivalent_partialSum` states the exercise. Its
companion `Asymptotics.partialSum_isEquivalent_partialSum_ratio` exposes the source's literal §3.1
reading `F n / G n → 1` through mathlib's `Asymptotics.isEquivalent_iff_tendsto_one`.

This is the discrete analogue of the sibling `Ch3/Exercise_3_2_15.lean`, which transfers `f ~ g` to
the indefinite integrals `F` and `G` under the same hypotheses.
-/

open Asymptotics Filter Finset
open scoped Topology

public section

/-- Exercise 3.2.14 (1): let `f` and `g` be functions on the indices `k`, `k + 1`, …, with both `f` and
`g` eventually positive. For each `n` write the partial sums `F n = ∑ i ∈ Finset.Icc k n, f i` and
`G n = ∑ i ∈ Finset.Icc k n, g i`. If `f ~[atTop] g` and `G n → ∞` as `n → ∞`, then `F ~[atTop] G`,
i.e. `(fun n ↦ ∑ i ∈ Finset.Icc k n, f i) ~[atTop] fun n ↦ ∑ i ∈ Finset.Icc k n, g i`. -/
theorem partialSum_isEquivalent_partialSum {f g : ℕ → ℝ} {k : ℕ}
    (hfpos : EventuallyPositive atTop f) (hgpos : EventuallyPositive atTop g)
    (hfg : f ~[atTop] g)
    (hGtop : Tendsto (fun n ↦ ∑ i ∈ Finset.Icc k n, g i) atTop atTop) :
    (fun n ↦ ∑ i ∈ Finset.Icc k n, f i) ~[atTop] fun n ↦ ∑ i ∈ Finset.Icc k n, g i :=
  sorry

/-- Exercise 3.2.14 (2): the source's literal §3.1 reading of `F ∼ G`, namely that the
quotient of the partial sums `F n / G n` tends to `1` as `n → ∞`. This is the
`Asymptotics.isEquivalent_iff_tendsto_one` form of the main statement; the eventual non-vanishing of
`G`, which that lemma requires, is supplied by the hypotheses and deferred to the proof stage. -/
theorem partialSum_isEquivalent_partialSum_ratio {f g : ℕ → ℝ} {k : ℕ}
    (hfpos : EventuallyPositive atTop f) (hgpos : EventuallyPositive atTop g)
    (hfg : f ~[atTop] g)
    (hGtop : Tendsto (fun n ↦ ∑ i ∈ Finset.Icc k n, g i) atTop atTop) :
    Tendsto (fun n ↦ (∑ i ∈ Finset.Icc k n, f i) / (∑ i ∈ Finset.Icc k n, g i)) atTop (𝓝 1) :=
  sorry

/-- The source permits any integer start index k. -/
theorem partialSum_isEquivalent_partialSum_int {f g : ℤ → ℝ} {k : ℤ}
    (hfpos : EventuallyPositive atTop f) (hgpos : EventuallyPositive atTop g)
    (hfg : f ~[atTop] g)
    (hGtop : Tendsto (fun n ↦ ∑ i ∈ Finset.Icc k n, g i) atTop atTop) :
    (fun n ↦ ∑ i ∈ Finset.Icc k n, f i) ~[atTop] fun n ↦ ∑ i ∈ Finset.Icc k n, g i :=
  sorry

end


-- Exercise 3.2.14: the canonical owners reused by the statements above, recorded as anchors. The
-- source's `f ∼ g` is `Asymptotics.IsEquivalent` at `atTop`; the eventual-positivity hypotheses are
-- `Asymptotics.EventuallyPositive`; the discrete accumulation step transferring `=o` to the partial
-- sums is `Asymptotics.IsLittleO.sum_range`; and the ratio reading `F n / G n → 1` is
-- `Asymptotics.isEquivalent_iff_tendsto_one`.
#check Asymptotics.IsEquivalent
#check Asymptotics.EventuallyPositive
#check Asymptotics.IsLittleO.sum_range
#check Asymptotics.isEquivalent_iff_tendsto_one
