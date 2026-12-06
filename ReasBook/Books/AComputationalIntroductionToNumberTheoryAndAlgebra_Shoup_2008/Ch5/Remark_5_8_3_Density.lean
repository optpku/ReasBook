/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch5.Theorem_5_8_2_PrimeCount
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch5.Notation_5_1_1
public import Mathlib.Data.Nat.Totient
public import Mathlib.Topology.Order.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# The density of the primes in one residue class

Shoup, §5.5.4 ("Primes in arithmetic progressions"), the remark following Theorem 5.20: for a fixed
modulus `d`, the primes are distributed in roughly equal measure among the `φ(d)` residue classes
`[a]_d` with `gcd(a, d) = 1`. This module owns the precise form of that claim, the
`φ(d)`-normalized density

  `π(x; d, a) / π(x) → 1 / φ(d)`  as `x → ∞`,

specialized to a single residue class `a` coprime to `d`. The count `π(x; d, a)` is the concrete
owner `Nat.primesInAP` (`Ch5.Theorem_5_8_2_PrimeCount`) and the total count `π(x)` is
`Nat.primeCountingReal` (`Ch5.Notation_5_1_1`), so this statement is the ratio companion of the
absolute asymptotic `Nat.primesInAP_isEquivalent` (Theorem 5.21, `Ch5.Theorem_5_8_2`) rather than a
restatement of it.

The domain convention is the chapter's canonical `ℕ`-residue surface: `d : ℕ` with `0 < d`, and
`a : ℕ` with `a.Coprime d`. No canonical mathlib owner of this equidistribution statement exists,
so it is introduced here.
-/

namespace Nat

@[expose] public section

open Filter
open scoped Topology
open scoped Asymptotics

/-- The density of the primes in a single residue class (Shoup §5.5.4): for a fixed modulus `d > 0`
and a residue `a` coprime to `d`, the fraction `π(x; d, a) / π(x)` of the primes up to `x` lying in
the class `p ≡ a (mod d)` tends to `1 / φ(d)` as `x → ∞`. This is the precise reading of "the
primes are distributed in roughly equal measure among the `φ(d)` different residue classes `[a]_d`
with `gcd(a, d) = 1`". -/
theorem primesInAP_fraction_tendsto_inv_totient {d : ℕ} (hd : 0 < d) {a : ℕ} (ha : a.Coprime d) :
    Tendsto (fun x : ℝ ↦ (primesInAP x d a : ℝ) / (primeCountingReal x : ℝ)) atTop
      (𝓝 ((d.totient : ℝ)⁻¹)) :=
  sorry

/-- Remark 5.8.3, ratio form (Shoup §5.5.4): with the modulus fixed, cancelling the common
asymptotic of Theorem 5.21 shows that the fraction of primes up to `x` in the class `p ≡ a (mod d)`
behaves like `x / (φ(d) log x)`; equivalently, for each of the `φ(d)` coprime residue classes the
ratio `π(x; d, a) / π(x)` recovers the uniform share `1 / φ(d)`. This is the source-facing bridge
from the absolute asymptotic `Nat.primesInAP_isEquivalent` to the density limit of
`Nat.primesInAP_fraction_tendsto_inv_totient`. -/
theorem primesInAP_fraction_isEquivalent {d : ℕ} (hd : 0 < d) {a : ℕ} (ha : a.Coprime d) :
    (fun x : ℝ ↦ (primesInAP x d a : ℝ) / (primeCountingReal x : ℝ)) ~[atTop]
      (fun x : ℝ ↦ x / ((d.totient : ℝ) * Real.log x)) :=
  sorry

end

end Nat
