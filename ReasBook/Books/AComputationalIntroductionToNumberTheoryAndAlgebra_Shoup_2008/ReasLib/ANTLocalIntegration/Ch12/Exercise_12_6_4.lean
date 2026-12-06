/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch12.Exercise_12_6_4_CRT

/-!
# Exercise 12.6.4 (Shoup, §12.5.3 "Composite modulus"): recombining square roots via the CRT

See Shoup, *A Computational Introduction to Number Theory and Algebra* (2008), PDF p. 370.




Translation dictionary: the residue ring `Z_n` is `ZMod n`; an integer congruence `x ^ 2 ≡ a (mod n)`
is the equality `x ^ 2 = a` in `ZMod n`; "`a` has a square root modulo `n`" is `IsSquare a`; and
"the prime powers of the known factorization of `n`" are the moduli `p ^ (n.factorization p)`
indexed by the prime divisors `p : n.primeFactors`, whose CRT recombination is mathlib's ring
isomorphism `ZMod.equivPi hn`. The reusable transport declarations live in the item-local
foundation module `Ch12.Exercise_12_6_4_CRT`; the labeled entries below are their source-faithful
specializations at an odd composite modulus.
-/

noncomputable section

public section

namespace ZMod

/-- Exercise 12.6.4 (1): the Chinese remainder theorem recombines componentwise square roots into a
square root modulo an odd composite `n`. Given the factorization of the odd composite modulus `n`
(as the prime powers `p ^ (n.factorization p)`, `p : n.primeFactors`) and, for a quadratic residue
`a : ZMod n`, a square root `r p` of the `p`-th CRT component of `a` modulo that prime power
(`r p ^ 2 = ZMod.equivPi hn a p`), the CRT-recombined residue class `ZMod.sqrtOfCRT hn r` is a
square root of `a` modulo `n`; the component root data is not merely assumed to exist but is
explicitly consumed by `ZMod.sqrtOfCRT`. -/
theorem isSquare_of_crt_component_roots {n : ℕ} (hn : n ≠ 0) (_ : Odd n) (_ : 1 < n) (a : ZMod n)
    (r : (p : n.primeFactors) → ZMod (p ^ (n.factorization p)))
    (hr : ∀ p : n.primeFactors, r p ^ 2 = ZMod.equivPi n hn a p) :
    (ZMod.sqrtOfCRT hn r) ^ 2 = a :=
  sorry

/-- Exercise 12.6.4 (2): for an odd composite modulus `n` with known prime factorization, testing
whether `a` is a quadratic residue modulo `n` reduces to testing quadratic residuosity modulo every
prime power `p ^ (n.factorization p)` dividing `n`: `a : ZMod n` is a square modulo `n` if and only
if each CRT component `ZMod.equivPi hn a p` is a square modulo `p ^ (n.factorization p)`. -/
theorem isSquare_iff_isSquare_primePower {n : ℕ} (hn : n ≠ 0) (_ : Odd n) (_ : 1 < n)
    (a : ZMod n) :
    IsSquare a ↔ ∀ p : n.primeFactors, IsSquare (ZMod.equivPi n hn a p) :=
  sorry

end ZMod

end

-- The CRT owners used above are mathlib's canonical Chinese-remainder isomorphisms
-- (the "algorithm of the Chinese remainder theorem" of the source), plus the two-factor and
-- integer-level readings of the same construction.
#check ZMod.equivPi
#check ZMod.prodEquivPi
#check ZMod.chineseRemainder
#check Nat.chineseRemainder
