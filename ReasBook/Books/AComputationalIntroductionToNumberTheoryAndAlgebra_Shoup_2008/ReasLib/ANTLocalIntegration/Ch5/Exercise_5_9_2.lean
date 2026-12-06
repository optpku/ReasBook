/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch5.Conjecture_5_9_2
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch5.Exercise_5_9_3_EulerFactor
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.NumberTheory.LogIntegralAsymptotics

/-!
# Exercise 5.9.2: the heuristic behind Dickson's conjecture

Shoup, *A Computational Introduction to Number Theory and Algebra*, §5.5.5 ("Sophie Germain
primes"), Exercise 5.28 (item label "Exercise 5.9.2"): the heuristic argument in favor of
Conjecture 5.25. For a family of linear forms `a_i * m + b_i` (`i < k`) the source compares the
primes among these forms with `k` independent random large integers. Writing

  `r_p = 1 - ω(p) / p`  for the chance that no `a_i * m + b_i` is divisible by `p`, and
  `s_p = (1 - 1 / p)^k`  for the chance that none of `k` random integers is divisible by `p`,

the correction factor at `p` is `r_p / s_p`, and the heuristic count of `m ≤ x` for which all
`a_i * m + b_i` are prime should be about `D * ∑_{m ≤ x} 1 / (log m)^k`, which by §A5 and
Exercise 5.6 is asymptotic to `D * ∫_2^x dt / (log t)^k` and then to `D * x / (log x)^k`.

This item introduces no new mathematical object: `ω(p)` is `Nat.dicksonOmega`, the correction
factor `r_p / s_p` is the existing local Euler factor `Nat.dicksonEulerFactor`, the constant `D` is
`Nat.dicksonSingularSeries` (with `Nat.dicksonEulerProduct` as its multiplicative spelling), and
`P(x)` is `Nat.dicksonCounting`. The formalization adds only the explicit finite residue data
behind `r_p`, the corresponding `ℕ`-cardinality identity, the random-tuple count behind `s_p`, the
bridge identifying the correction factor with `Nat.dicksonEulerFactor`, and the two asymptotic
steps of the display. The heuristic itself is not a theorem of the source and is not asserted
here; only its stated local-probability identities and asymptotic steps are recorded.

## Canonical owners reused

-- The local factor `ω(p)`, the Euler factor `D`'s local term, the singular series, and the count
-- `P(x)` are owned by the neighbouring §5.5.5 items.
#check Nat.dicksonOmega
#check Nat.dicksonCounting
#check Nat.dicksonEulerFactor
#check Nat.dicksonSingularSeries
#check Nat.dicksonEulerProduct
#check PrimeIntegral.logIntegralPow
-/

namespace Nat

open Filter
open scoped BigOperators Asymptotics Topology

@[expose] public section

/-- The residues `m` for which no `a_i * m + b_i` is divisible by `p`: the finite set of residues
`m ∈ {0, …, p - 1}` with `p ∤ a_i * m + b_i` for all `i`. Its cardinality over `p` residues is the
source's chance `r_p` that for random `m` none of the forms is divisible by `p`. For a nonempty
family (`1 ≤ k`) it is the complement, inside `Finset.range p`, of the residue set counted by
`Nat.dicksonOmega`, and it uses
the same integer shift `b_i` in `ℤ`, so negative shifts are read with their true sign modulo `p`. -/
def dicksonNonDivisibleResidues {k : ℕ} (a : Fin k → ℕ) (b : Fin k → ℤ) (p : ℕ) : Finset ℕ :=
  (Finset.range p).filter fun m ↦ ∀ i, ¬ (p : ℤ) ∣ (a i : ℤ) * (m : ℤ) + b i

/-- Membership specification for `Nat.dicksonNonDivisibleResidues`: `m` is a residue at which no
form `a_i * m + b_i` vanishes modulo `p` exactly when `m < p` and `p ∤ a_i * m + b_i` for every
`i`. -/
theorem mem_dicksonNonDivisibleResidues {k : ℕ} (a : Fin k → ℕ) (b : Fin k → ℤ) (p m : ℕ) :
    m ∈ dicksonNonDivisibleResidues a b p ↔
      m < p ∧ ∀ i, ¬ (p : ℤ) ∣ (a i : ℤ) * (m : ℤ) + b i :=
  sorry

/-- The complementarity of the two local residue counts: for a nonempty family of forms and a
prime `p`, the residues at which none of the forms is divisible by `p`, together with the residues
where some form vanishes, make up all `p` residues. -/
theorem dicksonNonDivisibleResidues_card_add_dicksonOmega {k : ℕ} (a : Fin k → ℕ) (b : Fin k → ℤ)
    {p : ℕ} (hk : 1 ≤ k) (hp : Nat.Prime p) :
    (dicksonNonDivisibleResidues a b p).card +
        (Finset.filter (fun m : ℕ ↦ (p : ℤ) ∣ ∏ i, ((a i : ℤ) * (m : ℤ) + b i))
          (Finset.range p)).card = p :=
  sorry

/-- For a prime `p`, the product `∏_i (a_i * m + b_i)` is divisible by `p` if and only if some
single factor `a_i * m + b_i` is. This is the step turning the product condition of
`Nat.dicksonOmega` into the "none of the forms is divisible by `p`" condition defining `r_p`. -/
theorem dickson_prime_dvd_prod_iff {k : ℕ} (a : Fin k → ℕ) (b : Fin k → ℤ) {p : ℕ}
    (hp : Nat.Prime p) (m : ℕ) :
    (p : ℤ) ∣ ∏ i, ((a i : ℤ) * (m : ℤ) + b i) ↔
      ∃ i, (p : ℤ) ∣ (a i : ℤ) * (m : ℤ) + b i :=
  sorry

/-- Exercise 5.9.2 (1): for a nonempty family of forms `a_1, …, a_k` (`1 ≤ k`) and every prime `p`,
the number of residues `m ∈ {0, …, p - 1}` for which none of the forms `a_i * m + b_i` is divisible
by `p` is `p - ω(p)`. Dividing by the `p` residues gives the source's identity
`r_p = 1 - ω(p) / p`. -/
theorem dicksonNonDivisibleResidues_card {k : ℕ} (a : Fin k → ℕ) (b : Fin k → ℤ) {p : ℕ}
    (hk : 1 ≤ k) (hp : Nat.Prime p) :
    (dicksonNonDivisibleResidues a b p).card = p - dicksonOmega a b p :=
  sorry

/-- Exercise 5.9.2 (1): the real-valued chance `r_p` that for random `m` none of the forms
`a_i * m + b_i` is divisible by `p` is `1 - ω(p) / p`. -/
theorem dicksonResidueChance_eq {k : ℕ} (a : Fin k → ℕ) (b : Fin k → ℤ) {p : ℕ}
    (hk : 1 ≤ k) (hp : Nat.Prime p) :
    ((dicksonNonDivisibleResidues a b p).card : ℝ) / (p : ℝ) =
      1 - (dicksonOmega a b p : ℝ) / (p : ℝ) :=
  sorry

/-- The `k`-tuples of residues modulo `p` none of whose entries is `0`: the finite model for `k`
truly random large integers, reduced modulo `p`. It contains `(p - 1) ^ k` of the `p ^ k` tuples, so
its cardinality over `(p - 1) ^ k` gives the source's chance `s_p` that none of them is divisible
by `p`. -/
def dicksonNonzeroResidueTuples (k : ℕ) {p : ℕ} (hp : 0 < p) : Finset (Fin k → Fin p) :=
  Finset.univ.filter fun v ↦ ∀ i, v i ≠ ⟨0, hp⟩

/-- Membership specification for `Nat.dicksonNonzeroResidueTuples`: a tuple of residues is counted
exactly when none of its entries is `0`. -/
theorem mem_dicksonNonzeroResidueTuples {k p : ℕ} (hp : 0 < p) (v : Fin k → Fin p) :
    v ∈ dicksonNonzeroResidueTuples k hp ↔ ∀ i, v i ≠ ⟨0, hp⟩ :=
  sorry

/-- The number of `k`-tuples of residues modulo `p` with no zero entry is
`(p - 1) ^ k`, where a uniform random new integer is divisible by `p` with chance `1 / p`. -/
theorem dicksonNonzeroResidueTuples_card (k : ℕ) {p : ℕ} (hp : Nat.Prime p) :
    (dicksonNonzeroResidueTuples k hp.pos).card = (p - 1) ^ k :=
  sorry

/-- Exercise 5.9.2 (2): the chance `s_p` that `k` truly random integers are all coprime to `p` is
`(1 - 1 / p) ^ k`. The nonzero-tuple model counts `(p - 1) ^ k` of the `p ^ k` tuples, so the
chance is their ratio over all `p ^ k` tuples. -/
theorem dicksonPrimeCoprimeChance_eq (k : ℕ) {p : ℕ} (hp : Nat.Prime p) :
    ((dicksonNonzeroResidueTuples k hp.pos).card : ℝ) / (p : ℝ) ^ k =
      (1 - 1 / (p : ℝ)) ^ k :=
  sorry

/-- Normalization bridge for `s_p`: since the nonzero-tuple count is `(p - 1) ^ k`, its ratio over
the `p ^ k` total tuples is `((p - 1) / p) ^ k = (1 - 1 / p) ^ k`. -/
theorem dicksonNonzeroTupleChance_eq {k : ℕ} {p : ℕ} (hp : Nat.Prime p) :
    ((dicksonNonzeroResidueTuples k hp.pos).card : ℝ) / (p : ℝ) ^ k =
      ((p - 1 : ℝ) / (p : ℝ)) ^ k :=
  sorry

/-- Exercise 5.9.2 (3): the correction factor `r_p / s_p` at a prime `p` is exactly the local
Euler factor `Nat.dicksonEulerFactor a b p = (1 - ω(p) / p) / (1 - 1 / p)^k` of `D`. The numerator
`r_p` is the residue chance and the denominator `s_p` is the nonzero-tuple chance. The hypothesis
`ω(p) < p` is the source standing condition that the correction factor is defined, i.e. that `r_p`
is nonzero and the local Euler factor has a nonzero numerator. -/
theorem dicksonCorrectionFactor_eq {k : ℕ} (a : Fin k → ℕ) (b : Fin k → ℤ) {p : ℕ}
    (hk : 1 ≤ k) (hp : Nat.Prime p) (hgood : dicksonOmega a b p < p) :
    ((dicksonNonDivisibleResidues a b p).card : ℝ) / (p : ℝ) /
        (((dicksonNonzeroResidueTuples k hp.pos).card : ℝ) / (p : ℝ) ^ k) =
      dicksonEulerFactor a b p :=
  sorry

/-- The heuristic sum `∑_{m ≤ x} 1 / (log m) ^ k` of Exercise 5.9.2, taken over the integers
`m ∈ {2, …, ⌊x⌋₊}` following the chapter's real-indexed floor convention. -/
noncomputable def dicksonHeuristicSum (k : ℕ) (x : ℝ) : ℝ :=
  ∑ m ∈ (Finset.range (⌊x⌋₊ + 1)).filter fun m ↦ 2 ≤ m, 1 / (Real.log m) ^ k

/-- Exercise 5.9.2 (4): the source's §A5 step, in its Euler–Maclaurin form. The heuristic sum
`∑_{m ≤ x} 1 / (log m)^k` is the integral `∫_2^x dt / (log t)^k` up to an error of order
`x / (Real.log x) ^ (k + 1)`, i.e. `dicksonHeuristicSum k x = PrimeIntegral.logIntegralPow k x`
plus `O(x / (Real.log x) ^ (k + 1))`. Combining this error bound with `PrimeIntegral.logIntegralPow_asymptotic` uses the estimate `∫_2^x dt / (log t)^k = x / (Real.log x)^k + O(x / (Real.log x) ^ (k + 1))`
(Exercise 5.6) to yield the displayed sum-to-leading-term step. -/
theorem dicksonHeuristicSum_sub_logIntegralPow_isBigO {k : ℕ} (hk : 1 ≤ k) :
    (fun x : ℝ ↦ dicksonHeuristicSum k x - PrimeIntegral.logIntegralPow k x) =O[atTop]
      (fun x : ℝ ↦ x / (Real.log x) ^ (k + 1)) :=
  sorry

/-- Exercise 5.9.2 (4): the integral `∫_2^x dt / (log t)^k` is asymptotic to `x / (log x)^k`
(Exercise 5.6, the leading term, whose error bound is the input of
`Nat.dicksonHeuristicSum_sub_logIntegralPow_isBigO`). -/
theorem dicksonLogIntegral_isEquivalent {k : ℕ} (hk : 1 ≤ k) :
    (fun x : ℝ ↦ PrimeIntegral.logIntegralPow k x) ~[atTop]
      (fun x : ℝ ↦ x / (Real.log x) ^ k) :=
  sorry

/-- Exercise 5.9.2 (5): combining `Nat.dicksonHeuristicSum_sub_logIntegralPow_isBigO` with the
leading term of the integral, the heuristic prediction for `P(x)`, namely `D`
times the sum `∑_{m ≤ x} 1 / (log m)^k` with `D = Nat.dicksonSingularSeries`, is asymptotically
`D * x / (log x)^k`. This is the formalized display of the source; `P(x)` itself is not shown to
obey it (that would be Dickson's conjecture, Conjecture 5.9.2). The hypothesis `D ≠ 0` is the
source standing condition that `D` is the nonzero density constant, equivalently that the Euler
product is nonzero and can be used to rescale an asymptotic. -/
theorem dicksonHeuristicPrediction_isEquivalent {k : ℕ} (a : Fin k → ℕ) (b : Fin k → ℤ)
    (hk : 1 ≤ k) (hD : dicksonSingularSeries a b ≠ 0) :
    (fun x : ℝ ↦ dicksonSingularSeries a b * dicksonHeuristicSum k x) ~[atTop]
      (fun x : ℝ ↦ dicksonSingularSeries a b * (x / (Real.log x) ^ k)) :=
  sorry

end

end Nat
