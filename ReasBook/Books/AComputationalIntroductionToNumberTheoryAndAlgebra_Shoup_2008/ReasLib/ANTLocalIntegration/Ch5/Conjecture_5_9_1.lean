/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch5.Conjecture_5_9_1_SophieGermainConstant
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Conjecture 5.9.1: the asymptotic count of Sophie Germain primes

Shoup, *A Computational Introduction to Number Theory and Algebra*, §5.5.5 ("Sophie Germain
primes"), Conjecture 5.24 (item label "Conjecture 5.9.1"): `π*(x) ∼ C * x / (log x)^2`, where
`π*(x)` counts the Sophie Germain primes up to `x` and
`C = 2 * ∏_{p prime, p > 2} p * (p - 2) / (p - 1)^2 ≈ 1.32032`, the product over all primes
`p > 2`.

The count `π*(x)` is the chapter's real-indexed owner `Nat.sophieGermainCountingReal`
(`Ch5.Notation_5_9_1_SophieGermainCounting`), read under the floor convention `⌊x⌋₊`, and the
constant `C` is `Nat.sophieGermainConstant` (`Ch5.Conjecture_5_9_1_SophieGermainConstant`). This is
the `k = 1` case of Dickson's conjecture (Conjecture 5.9.2) applied to the single form `2 * m + 1`.

This statement is an unproven conjecture, not a theorem of the source; its proof body is deferred.
-/

namespace Nat

open Filter
open scoped Asymptotics Topology

@[expose] public section

/-- Conjecture 5.9.1 (Shoup, Conjecture 5.24): the real-indexed Sophie Germain prime count
`π*(x) = Nat.sophieGermainCountingReal x` satisfies `π*(x) ∼ C * x / (log x)^2`, where
`C = Nat.sophieGermainConstant = 2 * ∏_{p > 2} p * (p - 2) / (p - 1)^2` is the product over all
primes `p > 2`. -/
def sophieGermain_isEquivalent : Prop :=
    Asymptotics.IsEquivalent atTop
      (fun x : ℝ ↦ (sophieGermainCountingReal x : ℝ))
      (fun x : ℝ ↦ sophieGermainConstant * x / Real.log x ^ 2)

/-- Source-prose bridge view of Conjecture 5.9.1: `π*(x) ∼ C * x / (log x)^2` is equivalent to the
ratio limit `π*(x) / (C * x / (log x)^2) → 1`, the form `π*(x) / (C * x / (log x)^2) → 1` used in
the source's heuristic discussion. The eventual-nonvanishing side condition of
`Asymptotics.isEquivalent_iff_tendsto_one` is explicit. -/
theorem sophieGermain_isEquivalent_iff_tendsto_ratio
    (hC : ∀ᶠ x : ℝ in atTop, sophieGermainConstant * x / Real.log x ^ 2 ≠ 0) :
    Asymptotics.IsEquivalent atTop
        (fun x : ℝ ↦ (sophieGermainCountingReal x : ℝ))
        (fun x : ℝ ↦ sophieGermainConstant * x / Real.log x ^ 2) ↔
      Tendsto (fun x : ℝ ↦ (sophieGermainCountingReal x : ℝ) /
        (sophieGermainConstant * x / Real.log x ^ 2)) atTop (𝓝 1) :=
  sorry

end

end Nat
