/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Factorization

/-!
# Exercise 19.4.8: `X ^ 4 + 1` is reducible over `ZMod p`

For every prime `p`, the polynomial `X ^ 4 + 1` is reducible in
`(ZMod p)[X]`. This contrasts with `X ^ 4 + 1` being irreducible in `ℚ[X]`.
Equivalently, `X ^ 4 + 1` is the eighth cyclotomic polynomial `cyclotomic 8`,
whose root structure over the finite field `ZMod p` splits it whenever `p` is prime.
-/

public section

open Polynomial

/-- The source polynomial `X ^ 4 + 1` is the eighth cyclotomic polynomial:
`X ^ 4 + 1 = cyclotomic 8` over any commutative ring. This identifies the source
presentation with the canonical cyclotomic owner used for the reducibility statement. -/
theorem X_pow_four_add_one_eq_cyclotomic_eight (R : Type) [CommRing R] :
    (X ^ 4 + 1 : R[X]) = cyclotomic 8 R := sorry

/-- Exercise 19.4.8: for every prime `p`, the polynomial `X ^ 4 + 1` is reducible in
`(ZMod p)[X]`. Reducibility is expressed in mathlib normal form as `¬ Irreducible`,
the negation of `Irreducible (X ^ 4 + 1 : (ZMod p)[X])`. -/
theorem not_irreducible_X_pow_four_add_one (p : ℕ) [Fact p.Prime] :
    ¬ Irreducible (X ^ 4 + 1 : (ZMod p)[X]) := sorry

/-
Canonical vocabulary behind Exercise 19.4.8: mathlib's reducibility engine for
`ZMod p[X]` together with its cyclotomic owner.
-/
/-- The contrast specified in Exercise 19.13 (PDF p. 539). -/
theorem irreducible_X_pow_four_add_one_rat :
    Irreducible (X ^ 4 + 1 : ℚ[X]) := sorry

#check @Irreducible
#check @Polynomial.cyclotomic
#check @Polynomial.cyclotomic.monic
#check @ZMod.irreducible_of_dvd_cyclotomic_of_natDegree
#check @Polynomial.Monic.irreducible_iff_natDegree

end
