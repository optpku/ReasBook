/-
Authors: Yankun Wang
-/

module

public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Data.ZMod.Units
public import Mathlib.GroupTheory.Exponent

/-!
# Exercise 2.7.3 (Shoup, Exercise 2.28): the exponent of `Z_{pq}^*` divides `lcm(p - 1, q - 1)`

Source: let `n = pq`, where `p` and `q` are distinct primes, and let `m = lcm(p - 1, q - 1)`.
Then `α ^ m = 1` for all `α ∈ Z_n^*`.

Translation dictionary: the residue ring `Z_n` is `ZMod n`, the unit group `Z_n^*` is
`(ZMod n)ˣ`, the modulus `n = pq` becomes `p * q`, and `lcm` is `Nat.lcm`. The positives
`lcm(p - 1) (q - 1)` are natural numbers, so subtraction is truncated but exact because
`p, q ≥ 2`. The unit group is canonically `(ZMod p)ˣ × (ZMod q)ˣ` (Chinese remainder theorem),
where each factor has exponent dividing `p - 1` respectively `q - 1` by Fermat's little theorem;
hence the lcm of the two bounds annihilates every unit.

The canonical formulation, recorded as a companion, is that the group exponent of
`(ZMod (p * q))ˣ` divides `Nat.lcm (p - 1) (q - 1)`; the source statement is its pointwise
specialization. Carmichael's function `ArithmeticFunction.carmichael` is a stronger, differently
layered owner and is not used to restate the source's explicit lcm exponent.

Statements only; every proof body is `:= sorry`.
-/

namespace ZMod.Units

/-- Exercise 2.7.3: let `p` and `q` be distinct primes and let `α ∈ Z_{pq}^*`. Then
`α ^ lcm(p - 1, q - 1) = 1` in the unit group, i.e. `α ^ Nat.lcm (p - 1) (q - 1) = 1`. -/
public theorem pow_lcm_prime_sub_one_eq_one (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (a : (ZMod (p * q))ˣ) : a ^ Nat.lcm (p - 1) (q - 1) = 1 :=
  sorry

/-- Order form of Exercise 2.7.3: for distinct primes `p` and `q` and `a ∈ Z_{pq}^*`, the
multiplicative order of `a` divides `lcm(p - 1, q - 1)`. -/
public theorem orderOf_dvd_lcm_prime_sub_one (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (a : (ZMod (p * q))ˣ) : orderOf a ∣ Nat.lcm (p - 1) (q - 1) :=
  sorry

/-- Group-exponent form of Exercise 2.7.3: for distinct primes `p` and `q`, the exponent of the
unit group `Z_{pq}^*` divides `lcm(p - 1, q - 1)`. -/
public theorem exponent_dvd_lcm_prime_sub_one (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    Monoid.exponent (ZMod (p * q))ˣ ∣ Nat.lcm (p - 1) (q - 1) :=
  sorry

/-- Residue bridge for Exercise 2.7.3: if `a` is coprime to `p * q`, then the residue of `a`
satisfies `(a : ZMod (p * q)) ^ lcm(p - 1, q - 1) = 1`. -/
public theorem natCast_pow_lcm_prime_sub_one_eq_one (p q : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (a : ℕ) (hcop : Nat.Coprime a (p * q)) :
    (a : ZMod (p * q)) ^ Nat.lcm (p - 1) (q - 1) = 1 :=
  sorry

end ZMod.Units
