/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch5.Conjecture_5_9_2_DicksonOmega
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch5.Conjecture_5_9_2_SingularSeries
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Conjecture 5.9.2: Dickson's conjecture

Shoup, *A Computational Introduction to Number Theory and Algebra*, §5.5.5 ("Sophie Germain
primes"), Conjecture 5.25 (item label "Conjecture 5.9.2"): let `(a_1, b_1), …, (a_k, b_k)` be
distinct pairs of integers with each `a_i > 0`. Let `P(x)` be the number of positive integers
`m ≤ x` for which `a_i * m + b_i` are simultaneously prime for `i = 1, …, k`, and for each prime
`p` let `ω(p)` be the number of `m ∈ {0, …, p - 1}` with `∏_i (a_i * m + b_i) ≡ 0 (mod p)`. If
`ω(p) < p` for every prime `p`, then `P(x) ∼ D * x / (log x)^k`, where
`D := ∏_p (1 - ω(p) / p) / (1 - 1 / p)^k` is the product over all primes `p`.

The source's finite list of pairs is reindexed by `Fin k` as `a : Fin k → ℕ` and `b : Fin k → ℤ`;
positivity `0 < a_i` and distinctness of the pairs are the hypotheses `hpos` and `hdist`, and the
integer `a_i > 0` is read on `ℕ` since it is positive. The count `P(x)` is `Nat.dicksonCounting`,
the local factor `ω(p)` is `Nat.dicksonOmega` (`Ch5.Conjecture_5_9_2_DicksonOmega`), and the
constant `D` is `Nat.dicksonSingularSeries` (`Ch5.Conjecture_5_9_2_SingularSeries`); "m up to x"
follows the chapter's real-indexed floor convention `m ≤ ⌊x⌋₊`.

This statement is an unproven conjecture, not a theorem of the source; its proof body is deferred.
-/

namespace Nat

open Filter
open scoped Asymptotics Topology

@[expose] public section

/-- The count `P(x)` of Dickson's conjecture (Conjecture 5.9.2): the number of positive integers
`m` up to `x` such that all the linear forms `a_i * m + b_i` are simultaneously prime. Following
the chapter's real-indexed convention, `m` ranges over the positive naturals `m ≤ ⌊x⌋₊`. -/
noncomputable def dicksonCounting {k : ℕ} (a : Fin k → ℕ) (b : Fin k → ℤ) (x : ℝ) : ℕ :=
  ((Finset.range (⌊x⌋₊ + 1)).filter
    fun m : ℕ ↦ 0 < m ∧ ∀ i, Nat.Prime (((a i : ℤ) * (m : ℤ) + b i).toNat)).card

/-- Source-prose bridge for `Nat.dicksonCounting`: `P(x)` is exactly the number of positive integers
`m ≤ x` for which every `a_i * m + b_i` is prime, recovering the source description of `P(x)` from
its `Finset.card` definition. -/
theorem dicksonCounting_eq_card {k : ℕ} (a : Fin k → ℕ) (b : Fin k → ℤ) (x : ℝ) :
    dicksonCounting a b x =
      ((Finset.range (⌊x⌋₊ + 1)).filter
        fun m : ℕ ↦ 0 < m ∧ ∀ i, Nat.Prime (((a i : ℤ) * (m : ℤ) + b i).toNat)).card :=
  sorry

/-- Conjecture 5.9.2 (Shoup, Conjecture 5.25, Dickson's conjecture): for a family of linear forms
`a_i * m + b_i` with `a_i > 0` and distinct pairs `(a_i, b_i)`, if the local factor `ω(p)` of
`Ch5.Conjecture_5_9_2_DicksonOmega` satisfies `ω(p) < p` for every prime `p`, then the count `P(x)`
of positive integers `m ≤ x` with all `a_i * m + b_i` prime is asymptotically equivalent to
`D * x / (log x)^k`, where `D` is the singular series `Nat.dicksonSingularSeries`. -/
def dicksonConjecture : Prop :=
  ∀ (k : ℕ) (a : Fin k → ℕ) (b : Fin k → ℤ),
    (∀ i, 0 < a i) → Function.Injective (fun i ↦ (a i, b i)) →
    (∀ p, Nat.Prime p → dicksonOmega a b p < p) →
    Asymptotics.IsEquivalent atTop
      (fun x : ℝ ↦ (dicksonCounting a b x : ℝ))
      (fun x : ℝ ↦ dicksonSingularSeries a b * x / Real.log x ^ k)


/-- Bridge view of Conjecture 5.9.2: the asymptotic equivalence `P(x) ∼ D * x / (log x)^k` is
equivalent to the ratio limit `P(x) / (D * x / (log x)^k) → 1`, the form used in the source's
heuristic discussion. The eventual-nonvanishing side condition of
`Asymptotics.isEquivalent_iff_tendsto_one` is deferred, so equality with the ratio form is asserted
under the explicit hypothesis that the limiting shape `D * x / (log x)^k` is eventually nonzero. -/
theorem dicksonConjecture_iff_tendsto_ratio {k : ℕ} (a : Fin k → ℕ) (b : Fin k → ℤ)
    (hden : ∀ᶠ x : ℝ in atTop, dicksonSingularSeries a b * x / Real.log x ^ k ≠ 0) :
    Asymptotics.IsEquivalent atTop
        (fun x : ℝ ↦ (dicksonCounting a b x : ℝ))
        (fun x : ℝ ↦ dicksonSingularSeries a b * x / Real.log x ^ k) ↔
      Tendsto (fun x : ℝ ↦ (dicksonCounting a b x : ℝ) /
        (dicksonSingularSeries a b * x / Real.log x ^ k)) atTop (𝓝 1) :=
  sorry

end

end Nat
