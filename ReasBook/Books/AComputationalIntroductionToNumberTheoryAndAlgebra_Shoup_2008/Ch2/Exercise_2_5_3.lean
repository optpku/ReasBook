/-
Authors: Yankun Wang
-/

module

public import Mathlib.NumberTheory.Harmonic.Bounds
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.NumberTheory.Harmonic
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.NumberTheory.UnitsSum

/-!
# Exercise 2.5.3: the numerator of the harmonic sum over `1, …, p - 1` is divisible by `p`

Source (Shoup, Section 2.5 "Residue classes"): for an odd prime `p`, the numerator of the harmonic
fraction `∑_{i = 1}^{p - 1} 1 / i`, written in lowest terms, is divisible by `p`. Equivalently, the
residue class of `∑_{i = 1}^{p - 1} 1 / i` in `Z_p` is `0`, i.e. `∑_{i = 1}^{p - 1} 1 / i ≡ 0
(mod p)`.

Translation dictionary:

* the harmonic sum `∑_{i = 1}^{p - 1} 1 / i` is mathlib's `harmonic (p - 1)`; the source's index
  range `1, …, p - 1` is recovered by `harmonic_eq_sum_Icc` from mathlib;
* the numerator of the harmonic fraction *in lowest terms* is `(harmonic (p - 1)).num`, the
  `ℤ`-valued `Rat.num` field;
* divisibility is the integer divisibility `(p : ℤ) ∣ (harmonic (p - 1)).num`, owned by
  `Harmonic.harmonic_num_dvd`;
* the congruence view `∑_{i = 1}^{p - 1} 1 / i ≡ 0 (mod p)` is
  `Harmonic.sum_Icc_inv_eq_zero`, the vanishing in `ZMod p`.

The hypotheses are carried explicitly: `hp : p.Prime` is `Nat.Prime` and the source's oddness is
the explicit hypothesis `hodd : Odd p`.
-/

/- Exercise 2.5.3. Let `p` be an odd prime. The numerator of the harmonic fraction
`∑_{i = 1}^{p - 1} 1 / i`, written in lowest terms, is divisible by `p`. -/
#check (Harmonic.harmonic_num_dvd :
  ∀ (p : ℕ), p.Prime → Odd p → (p : ℤ) ∣ (harmonic (p - 1)).num)

/- The modular-congruence companion: the class of `∑_{i = 1}^{p - 1} 1 / i` in the residue ring
`ZMod p` vanishes. -/
#check (Harmonic.sum_Icc_inv_eq_zero :
  ∀ (p : ℕ), p.Prime → Odd p →
    (∑ i ∈ Finset.Icc 1 (p - 1), ((i : ZMod p))⁻¹) = 0)

/- The source's index range `1, …, p - 1` corresponds to mathlib's `harmonic` sum. -/
#check (harmonic_eq_sum_Icc :
  ∀ {n : ℕ}, harmonic n = ∑ i ∈ Finset.Icc 1 n, ((i : ℚ))⁻¹)
