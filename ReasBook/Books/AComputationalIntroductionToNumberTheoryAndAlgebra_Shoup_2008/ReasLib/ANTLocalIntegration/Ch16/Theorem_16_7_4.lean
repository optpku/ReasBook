/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch16.Definition_16_17_2
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch16.Theorem_16_7_3

/-!
# Theorem 16.7.4: Euclid's lemma for polynomials

Source (Shoup, Theorem 16.14). For `f, g, h : F[X]` over a field `F`, if `f ∣ g * h` and
`gcd(f, g) = 1`, then `f ∣ h`.

Translation. The source's canonical polynomial gcd is `Polynomial.normalizedGCD` from
`Ch16/Theorem_16_7_3.lean` (the monic-or-zero normalization of the Euclidean gcd), so the
hypothesis `gcd(f, g) = 1` is recorded verbatim as `Polynomial.normalizedGCD f g = 1`.
-/

open Polynomial

public section

/-- **Theorem 16.7.4** (Shoup, Theorem 16.14): for `f, g, h : F[X]` with `f ∣ g * h` and
`gcd(f, g) = 1`, we have `f ∣ h`. -/
theorem Polynomial.dvd_of_normalizedGCD_eq_one {F : Type u} [Field F] [DecidableEq F]
    (f g h : Polynomial F) (hfg : f ∣ g * h)
    (hgcd : Polynomial.normalizedGCD f g = 1) : f ∣ h :=
  by
    classical
    have hassoc := Polynomial.normalizedGCD_associated_gcd f g
    have hd : EuclideanDomain.gcd f g ∣ 1 := by
      simpa only [hgcd] using hassoc.dvd'
    exact (EuclideanDomain.gcd_isUnit_iff.mp (isUnit_of_dvd_one hd)).dvd_of_dvd_mul_left hfg

end
