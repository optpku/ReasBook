/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch10.Proposition_10_3_4_ProductBridge
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch5.Theorem_5_3_4
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Decay of the rough probability σ(m, s) (Proposition 10.3.4, estimate (10.9))

Source (Shoup, §10.3): "Assuming for the time being that the approximation in (10.8) is
sufficiently accurate, then using Mertens' theorem (Theorem 5.13), we may deduce that
σ(m, s) = O(1 / log s)" — estimate (10.9).

The data are canonical owners already: σ is `Ch10.roughProbability`, the heuristic product
`∏_{p ≤ s} (1 - 1/p)` of (10.8) is `Ch10.sievePrediction`, and Mertens' theorem is
`Ch5.Theorem_5_3_4` for the canonical product `Nat.prodOneSubPrimeReciprocal`. The bridges
`primeProduct_eq_sievePrediction` and `primeProduct_eq_prodOneSubPrimeReciprocal_nat` (in
`Ch10.Proposition_10_3_4_ProductBridge`) evaluate the real-cutoff product `Ch10.primeProduct` at a
natural cutoff and connect the (10.8) owner to the Mertens owner.

The source states (10.9) conditionally on the accuracy of (10.8). Here `m` is the growth variable
(the sampling bound) and the cutoff is a function `s m` of it, so the hypothesis is the source's
σ(m, s) with `s` tied to `m`. "Sufficiently accurate" is formalized as the constant-factor identity
`σ(m, s m) = C * ∏_{p ≤ s m} (1 - 1/p)` with `0 < C` for all `m ≥ 2`, read through the existing
owner `sievePrediction`. Composing this identity with Mertens' theorem along `s m → ∞` gives
(10.9). The relative-error reading `σ = (1 + ε) * ∏_{p ≤ s m} (1 - 1/p)` with `ε m → 0` and
eventually `|ε m| ≤ 1` is a label-free companion, closed through a one-sided bound.
-/

@[expose] public section

open Filter Asymptotics

open scoped Asymptotics

namespace Ch10

/-- Proposition 10.3.4, estimate (10.9): assuming the approximation (10.8) is sufficiently
accurate — here, the constant-factor identity `σ(m, s m) = C * sievePrediction (s m)` for the (10.8)
product `sievePrediction (s m) = ∏_{p ≤ s m} (1 - 1/p)`, some accuracy constant `C > 0`, and all
`m ≥ 2`, as the growth variable `m → ∞`, with the cutoff `s m → ∞` tied to `m` — Mertens' theorem
(Theorem 5.3.4) yields the normalized estimate `σ(m, s m) / C = O(1 / log (s m))`: the accuracy
identity only pins σ up to the factor `C`, while the source's product is comparable to
`Θ(1 / log (s m))`, so the unnormalized asymptotic is claimed for `σ / C` (up to the fixed constant
`C` this is exactly the source claim (10.9)). -/
theorem roughProbability_isBigO_one_div_log (s : ℕ → ℕ) {C : ℝ} (hC : 0 < C)
    (hs : Tendsto (fun m : ℕ ↦ (s m : ℝ)) atTop atTop)
    (happrox : ∀ m : ℕ, 2 ≤ m →
      roughProbability m (s m) = C * sievePrediction (s m)) :
    (fun m : ℕ ↦ roughProbability m (s m) / C) =O[atTop]
      (fun m : ℕ ↦ 1 / Real.log ((s m : ℝ))) :=
  sorry

/-- Pointwise constant-factor bound implied by the relative-error reading of (10.8): if
`σ(m, s m) = (1 + ε m) * ∏_{p ≤ s m} (1 - 1/p)` for `m ≥ 2` with `|ε m| ≤ 1` eventually, then
eventually `σ(m, s m) ≤ 2 * sievePrediction (s m)`, using `0 ≤ sievePrediction (s m)`. -/
theorem roughProbability_le_mul_sievePrediction_of_relativeError (s : ℕ → ℕ) (ε : ℕ → ℝ)
    (hεbdd : ∀ᶠ m : ℕ in atTop, |ε m| ≤ 1)
    (happrox : ∀ m : ℕ, 2 ≤ m →
      roughProbability m (s m) = (1 + ε m) * sievePrediction (s m)) :
    ∀ᶠ m : ℕ in atTop, roughProbability m (s m) ≤ 2 * sievePrediction (s m) :=
  sorry

/-- Relative-error form of the hypothesis (10.8): if `σ(m, s m)` equals
`(1 + ε m) * ∏_{p ≤ s m} (1 - 1/p)` for `m ≥ 2` with a relative error that is eventually
bounded (`|ε m| ≤ 1` eventually, so that `1 + ε` keeps `O`-estimates), and the cutoff `s m → ∞`,
then `σ(m, s m) = O(1 / log (s m))` by Mertens' theorem. -/
theorem roughProbability_isBigO_one_div_log_of_relativeError (s : ℕ → ℕ) (ε : ℕ → ℝ)
    (hs : Tendsto (fun m : ℕ ↦ (s m : ℝ)) atTop atTop)
    (hεbdd : ∀ᶠ m : ℕ in atTop, |ε m| ≤ 1)
    (happrox : ∀ m : ℕ, 2 ≤ m →
      roughProbability m (s m) = (1 + ε m) * sievePrediction (s m)) :
    (fun m : ℕ ↦ roughProbability m (s m)) =O[atTop]
      (fun m : ℕ ↦ 1 / Real.log ((s m : ℝ))) :=
  sorry

end Ch10

end
