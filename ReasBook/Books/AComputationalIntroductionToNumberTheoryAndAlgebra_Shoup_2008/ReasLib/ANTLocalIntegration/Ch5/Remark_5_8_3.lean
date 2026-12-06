/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch5.Remark_5_8_3_Density
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch5.Theorem_5_8_2
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch5.Definition_5_8_1_ResidueClass
public import Mathlib.NumberTheory.LSeries.PrimesInAP
public import Mathlib.Topology.Order.Basic

/-!
# Remark 5.8.3: equidistribution of the primes among the coprime residue classes

Shoup, *A Computational Introduction to Number Theory and Algebra*, §5.5.4 ("Primes in arithmetic
progressions"), the remark between Theorem 5.20 (Dirichlet) and Theorem 5.21: beyond *whether* an
arithmetic progression contains infinitely many primes, one can ask about their *density*. For a
fixed value of `d`, the primes are distributed in roughly equal measure among the `φ(d)` different
residue classes `[a]_d` with `gcd(a, d) = 1` — and, the source adds, this is in fact the case.

"Roughly equal measure" for the fixed modulus `d` is the density statement
`π(x; d, a) / π(x) → 1 / φ(d)` as `x → ∞`, the `φ(d)`-normalization of Theorem 5.21
(`π(x; d, a) ∼ x / (φ(d) log x)`, the absolute asymptotic `Nat.primesInAP_isEquivalent` of
`Ch5.Theorem_5_8_2`). The reusable owner of that density limit is
`Nat.primesInAP_fraction_tendsto_inv_totient`, owned by the flat sibling module
`Ch5.Remark_5_8_3_Density`; this source-facing file records the labeled entry and the equivalent
ratio form in the asymptotic vocabulary of §5.1.

The reading of the source's residue class `[a]_d` as the arithmetic progressions of Definition 5.8.1
is the bridge `Int.mem_arithmeticProgression_iff_modEq`; the reused canonical owners
(`Nat.primesInAP`, `Nat.primesInAP_isEquivalent`, `Nat.primeCountingReal`, `Nat.totient`, and
Dirichlet's infinitude `Nat.infinite_setOf_prime_and_modEq`) are recorded in the `#check` block
below so downstream items see the exact vocabulary.
-/

-- Remark 5.8.3: the count `π(x; d, a)` (Theorem 5.21 surface), the total count `π(x)`, the
-- φ(d)-normalization, Dirichlet's infinitude (non-vacuity of the count as `x → ∞`), and the
-- residue-class `[a]_d` of the source as the progressions of Definition 5.8.1.
#check @Nat.primesInAP
#check @Nat.primesInAP_isEquivalent
#check @Nat.primeCountingReal
#check @Nat.totient
#check @Nat.infinite_setOf_prime_and_modEq
#check @Int.mem_arithmeticProgression_iff_modEq

namespace Nat

public section

open Filter
open scoped Asymptotics
open scoped Topology

/-- Remark 5.8.3 (Shoup §5.5.4): the density of the primes in a single residue class. For a fixed
modulus `d > 0` and a residue `a` coprime to `d`, the fraction `π(x; d, a) / π(x)` of the primes up
to `x` lying in the class `p ≡ a (mod d)` tends to `1 / φ(d)` as `x → ∞`. This is the precise
reading of "the primes are distributed in roughly equal measure among the `φ(d)` different residue
classes `[a]_d` with `gcd(a, d) = 1`", and is the `φ(d)`-normalization of the absolute asymptotic
`Nat.primesInAP_isEquivalent` of Theorem 5.21. -/
theorem primesInAP_density_tendsto_inv_totient {d : ℕ} (hd : 0 < d) {a : ℕ} (ha : a.Coprime d) :
    Tendsto (fun x : ℝ ↦ (primesInAP x d a : ℝ) / (primeCountingReal x : ℝ)) atTop
      (𝓝 ((d.totient : ℝ)⁻¹)) :=
  sorry

end

end Nat
