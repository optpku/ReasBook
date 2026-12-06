/-
Authors: Yankun Wang
-/

module

public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.Data.Nat.Totient
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The RFN factor `g(m) = ∏_{p ≤ m} (1 - 1/p)`

Notation 9.10.1 of §9.6 (the analysis of Algorithm RFN) introduces, for the input `m` of
Algorithm RFN, the real number `g(m) = ∏_{p ≤ m} (1 - 1/p)`, the product over the primes
`p ≤ m`. It is the normalization constant in the first-iteration distribution
`P[Y₁ = t] = (∏_{p^e ∥ t} (1 - 1/p)) / t = g(m) / t` for `t = 1, …, m`, the numerator holding
only the primes dividing `t`, all of which satisfy `p ≤ t ≤ m`.

The owner `RFNSetup.gFactor` is the finite product over mathlib's `Nat.primesLE m`, namely
`∏ p ∈ Nat.primesLE m, (1 - 1/(p : ℝ))`. Its defining formula is recovered by
`RFNSetup.gFactor_def`; the companions expose the filtered product over `{0, …, m}`,
positivity, antitonicity, the boundary values `g(0) = g(1) = 1`, and the relation between the
products over `p ≤ m` and over `p ≤ m - 1`.
-/

open scoped BigOperators

public section

namespace RFNSetup

/-- Notation 9.10.1: the RFN factor `g(m) = ∏_{p ≤ m} (1 - 1/p)`, the product over the primes
`p ≤ m`, i.e. `∏ p ∈ Nat.primesLE m, ((1 : ℝ) - 1 / (p : ℝ))`. -/
noncomputable def gFactor (m : ℕ) : ℝ :=
  ∏ p ∈ Nat.primesLE m, ((1 : ℝ) - 1 / (p : ℝ))

/-- Defining unfolding of `RFNSetup.gFactor`: `g(m) = ∏_{p ≤ m} (1 - 1/p)` as a product over
`Nat.primesLE m`. -/
theorem gFactor_def (m : ℕ) :
    gFactor m = ∏ p ∈ Nat.primesLE m, ((1 : ℝ) - 1 / (p : ℝ)) := sorry

/-- `RFNSetup.gFactor` as a filtered product over the integers `0, …, m`: only the prime
values contribute the factor `1 - 1/p`, and all other values contribute `1`. -/
theorem gFactor_eq_prod_range (m : ℕ) :
    gFactor m =
      ∏ p ∈ Finset.range (m + 1), (if p.Prime then (1 : ℝ) - 1 / (p : ℝ) else 1) := sorry

/-- Boundary normalization of the source index `p ≤ m`: when `m` is prime the product over
`p ≤ m` is the product over `p ≤ m - 1` times the extra factor `1 - 1/m`, and otherwise the
two products coincide. -/
theorem gFactor_eq_ite_prime (m : ℕ) :
    gFactor m =
      if m.Prime then gFactor (m - 1) * ((1 : ℝ) - 1 / (m : ℝ)) else gFactor (m - 1) := sorry

/-- Each factor `1 - 1/p` of `RFNSetup.gFactor`, at a prime `p`, is positive. -/
theorem one_sub_inv_pos {p : ℕ} (hp : p.Prime) : 0 < (1 : ℝ) - 1 / (p : ℝ) := sorry

/-- Positivity of the RFN factor: `0 < g(m)`, so that the first-iteration distribution
`g(m) / t` is well defined. -/
theorem gFactor_pos (m : ℕ) : 0 < gFactor m := sorry

/-- The RFN factor is antitonic in its input: extending the range of primes adds factors that
are in `(0, 1]`, so `m ≤ m'` implies `g(m') ≤ g(m)`. -/
theorem gFactor_antitone : Antitone gFactor := sorry

/-- Boundary value: `g(0) = 1`, the empty product. -/
theorem gFactor_zero : gFactor 0 = 1 := sorry

/-- Boundary value: `g(1) = 1`, the empty product, since no prime is `≤ 1`. -/
theorem gFactor_one : gFactor 1 = 1 := sorry

/-- The source's first-iteration identity `P[H₁] = ∑_{t=1}^{m} P[H₁ | Y₁ = t] · P[Y₁ = t]`
for `P[Y₁ = t] = t/m` and `P[H₁ | Y₁ = t] = g(m)/t`, stated as the real identity
`g(m) = ∑_{t=1}^{m} (t/m) · (g(m)/t)`. -/
theorem gFactor_eq_sum_testMass (m : ℕ) (hm : 1 ≤ m) :
    gFactor m = ∑ t ∈ Finset.Icc 1 m, ((t : ℝ) / m) * (gFactor m / t) := sorry

end RFNSetup

end
