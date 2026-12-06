/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch5.Theorem_5_5_1
public import Mathlib.NumberTheory.Chebyshev

/-!
# Example 5.10.1: the prime number theorem

Source (Shoup, §5.6 "Notes", Example 5.10.1): the prime number theorem was conjectured by Gauss in
1791 and proven independently in 1896 by Hadamard and de la Vallée Poussin; a proof may be found in
the book by Hardy and Wright. The concrete mathematical content of the item is the theorem itself,
`π(x) ∼ x / log x`, stated here over the chapter's real-indexed prime count
`Nat.primeCountingReal x = Nat.primeCounting ⌊x⌋₊`; the historical provenance is kept as
commentary. The chapter's asymptotic vocabulary is mathlib's `Asymptotics.IsEquivalent` with
its scoped notation `~[atTop]` (`Ch5.Notation_5_1_1`), and its right-hand side `x / log x` is named
once as `Nat.expectedPrimeCount` so that the statement and its bridges do not respell it.

Mathlib carries only one-sided (Chebyshev) bounds for `π`
(`Chebyshev.eventually_primeCounting_le`, `Chebyshev.pi_ge`); the asymptotic equality itself is not
available in-tree, so it is introduced here as a source-faithful `Prop`-valued statement. The
Chebyshev `θ` bridge `Chebyshev.theta_isEquivalent` is the standard equivalent phrasing
`θ(x) ∼ x` over mathlib's `Chebyshev.theta`. No proof is written in this stage; every theorem
body is `:= sorry`.
-/

@[expose] public section

open Filter
open scoped Asymptotics Topology

namespace Nat

/-- The expected count `x / log x` of primes up to `x`, the right-hand side of the prime number
theorem. Naming it once gives the canonical owner of the asymptotic target so that the prime number
theorem and its bridges state the same object instead of respelling `x / Real.log x`. -/
noncomputable def expectedPrimeCount (x : ℝ) : ℝ := x / Real.log x

/-- The defining unfolding of `Nat.expectedPrimeCount`: the expected prime count is the quotient
`x / log x`, the normal form for rewriting the right-hand side of the prime number theorem. -/
theorem expectedPrimeCount_def (x : ℝ) : expectedPrimeCount x = x / Real.log x :=
  sorry

#check Nat.primeCountingReal_isEquivalent

/-- The ratio form of Example 5.10.1: the prime number theorem says the ratio
`π(x) / (x / log x)` tends to `1`, the prose limit reading of `π(x) ∼ x / log x`. This exposes
the limit of the quotient through mathlib's `Asymptotics.IsEquivalent`; the quotient is written
pointwise to keep the statement well-typed at `x = 1`, where `log 1 = 0` makes
`Nat.expectedPrimeCount 1` vanish (the eventual-nonvanishing side condition is deferred to the
proof stage). -/
theorem primeCountingReal_tendsto_ratio :
    Tendsto (fun x : ℝ ↦ (primeCountingReal x : ℝ) / (x / Real.log x)) atTop (𝓝 1) :=
  sorry

/-- The equivalence between the two readings of Example 5.10.1: the asymptotic equivalence
`π(x) ∼ x / log x` holds exactly when the ratio `π(x) / (x / log x)` tends to `1`. This is the
source's "asymptotically equal" reading placed on the same footing as the ratio limit, via mathlib's
`Asymptotics.isEquivalent_iff_tendsto_one`; as in the ratio lemma the quotient is written pointwise
and the eventual-nonvanishing side condition is deferred. -/
theorem primeCountingReal_isEquivalent_iff_tendsto_ratio :
    ((fun x : ℝ ↦ (primeCountingReal x : ℝ)) ~[atTop] expectedPrimeCount) ↔
      Tendsto (fun x : ℝ ↦ (primeCountingReal x : ℝ) / (x / Real.log x)) atTop (𝓝 1) :=
  sorry

end Nat

namespace Chebyshev

/-- The equivalent form of Example 5.10.1 in Chebyshev's `θ`: the prime number theorem is
equivalent to `θ(x) ∼ x`, where `θ` is mathlib's `Chebyshev.theta`, the sum of `log p` over the
primes `p ≤ x`. This lets later items reuse the `Chebyshev.theta` owner instead of the prime
count, the standard PNT-equivalent phrasing recorded in the source's discussion. -/
theorem theta_isEquivalent : Chebyshev.theta ~[atTop] (fun x : ℝ ↦ x) :=
  sorry

end Chebyshev
