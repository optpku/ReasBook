/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch5.Remark_5_8_3
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch5.Conjecture_5_8_1
public import Mathlib.NumberTheory.PrimeCounting

/-!
# Example 5.8.1: the fixed-modulus case and the limit of Theorem 5.21

Shoup, *A Computational Introduction to Number Theory and Algebra*, §5.5.4 ("Primes in arithmetic
progressions"), Example: Theorem 5.21 is only applicable when the modulus `d` and the residue `a`
are fixed as `x → ∞`. For instance, roughly half of the primes up to `x` are `≡ 1 (mod 4)` and
roughly half are `≡ 3 (mod 4)`. Once `d → ∞` — say one wants to count primes `p ≡ 1 (mod d)` up to
`d ^ 3` — Theorem 5.21 gives no uniform control, and one needs the (GRH-conditional) error bound of
`Ch5.Conjecture_5_8_1` (Conjecture 5.22).

The mathematics of the fixed-modulus case is already owned: Theorem 5.21 is
`Nat.primesInAP_isEquivalent` (`Ch5.Theorem_5_8_2`) and the precise equidistribution reading of
"roughly equal measure" is the density limit `Nat.primesInAP_density_tendsto_inv_totient`
(`Ch5.Remark_5_8_3`), `π(x; d, a) / π(x) → 1 / φ(d)`. With `φ(4) = 2` this example is the
specialisation of that limit to the two classes modulo `4`, stated both as the share of all primes
up to `x` and as the share of the odd primes (the exception `p = 2` being the single prime in
neither class). The `d → ∞` regime is not a theorem of the source; it is the forward pointer to
Conjecture 5.22, whose logarithmic integral `li` is recorded by the `#check` below of
`Nat.logarithmicIntegral`.

There is a single labelled source-facing entry, `Site.fixedModulus_half_primes_mod_four`, the
two-class conjunction built from the unlabelled `Site` density lemmas; the `Nat` lemmas record the
underlying density and exact-split facts as internal helpers.
-/

-- Example 5.8.1: canonical reuse. `π(x; d, a)` and `π(x)` (the two counts in the ratio), the
-- defining unfolding of the progression count, Theorem 5.21 (used for fixed `d`), the density
-- owner behind the "half the primes" reading, and the logarithmic integral `li` of the
-- GRH-conditional conjecture `Ch5.Conjecture_5_8_1`, which covers the regime `d → ∞`.
#check @Nat.primesInAP
#check @Nat.primeCountingReal
#check @Nat.primesInAP_def
#check @Nat.primesInAP_isEquivalent
#check @Nat.primesInAP_density_tendsto_inv_totient
#check @Nat.logarithmicIntegral

namespace Nat

public section

open Filter
open scoped Topology

/-- The primes up to `x` other than `p = 2` split exactly into the classes `p ≡ 1 (mod 4)` and
`p ≡ 3 (mod 4)`, so their counts add up to `π(x) - 1`. -/
theorem primesInAP_mod_four_one_add_three_eq_primeCounting_sub_one (x : ℝ) :
    primesInAP x 4 1 + primesInAP x 4 3 = primeCountingReal x - 1 :=
  sorry

/-- The share `π(x; 4, 1) / π(x)` of the primes up to `x` that are `1` modulo `4` tends to
`1 / 2`; this is `φ(4) = 2` in `Nat.primesInAP_density_tendsto_inv_totient`. -/
theorem primesInAP_mod_four_one_density :
    Tendsto (fun x : ℝ ↦ (primesInAP x 4 1 : ℝ) / (primeCountingReal x : ℝ)) atTop
      (𝓝 ((1 : ℝ) / 2)) :=
  sorry

/-- The share `π(x; 4, 3) / π(x)` of the primes up to `x` that are `3` modulo `4` tends to
`1 / 2`. -/
theorem primesInAP_mod_four_three_density :
    Tendsto (fun x : ℝ ↦ (primesInAP x 4 3 : ℝ) / (primeCountingReal x : ℝ)) atTop
      (𝓝 ((1 : ℝ) / 2)) :=
  sorry

/-- Among the primes `p > 2`, the fraction with `p ≡ 1 (mod 4)` tends to `1 / 2`. -/
theorem primesInAP_mod_four_one_ratio_tendsto_half :
    Tendsto
      (fun x : ℝ ↦ (primesInAP x 4 1 : ℝ) /
        ((primesInAP x 4 1 : ℝ) + (primesInAP x 4 3 : ℝ))) atTop
      (𝓝 ((1 : ℝ) / 2)) :=
  sorry

/-- Among the primes `p > 2`, the fraction with `p ≡ 3 (mod 4)` tends to `1 / 2`. -/
theorem primesInAP_mod_four_three_ratio_tendsto_half :
    Tendsto
      (fun x : ℝ ↦ (primesInAP x 4 3 : ℝ) /
        ((primesInAP x 4 1 : ℝ) + (primesInAP x 4 3 : ℝ))) atTop
      (𝓝 ((1 : ℝ) / 2)) :=
  sorry

end

end Nat

namespace Site

public section

open Filter
open scoped Topology

/-- The share of the primes up to `x` in the residue class `a` modulo `4`, `π(x; 4, a) / π(x)`,
as a real-valued function of `x`. Naming it once lets the mod-`4` half statements be phrased as
limits of a single explicit datum rather than repeated quotients. -/
noncomputable def fixedModulusDensity (a : ℕ) (x : ℝ) : ℝ :=
  (Nat.primesInAP x 4 a : ℝ) / (Nat.primeCountingReal x : ℝ)

/-- Roughly half of the primes up to `x` are congruent to `1` modulo `4`, i.e.
`Site.fixedModulusDensity 1 → 1 / 2`. -/
theorem fixedModulusDensity_one :
    Tendsto (Site.fixedModulusDensity 1) atTop (𝓝 ((1 : ℝ) / 2)) :=
  sorry

/-- Roughly half of the primes up to `x` are congruent to `3` modulo `4`, i.e.
`Site.fixedModulusDensity 3 → 1 / 2`. -/
theorem fixedModulusDensity_three :
    Tendsto (Site.fixedModulusDensity 3) atTop (𝓝 ((1 : ℝ) / 2)) :=
  sorry

/-- Example 5.8.1: with the modulus fixed, Theorem 5.21 says that the primes distribute evenly
among the coprime residue classes; concretely, roughly half of the primes up to `x` are
`≡ 1 (mod 4)` and roughly half are `≡ 3 (mod 4)`. Both shares tend to `1 / 2` as `x → ∞`. -/
theorem fixedModulus_half_primes_mod_four :
    (Tendsto (Site.fixedModulusDensity 1) atTop (𝓝 ((1 : ℝ) / 2)) ∧
      Tendsto (Site.fixedModulusDensity 3) atTop (𝓝 ((1 : ℝ) / 2))) :=
  sorry

end

end Site
