/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.ZMod.QuotientRing

/-!
# Recombining square roots modulo an odd composite `n` from its prime-power components

Primitive, independently importable API for the Chinese-remainder-theorem (CRT) transport of
square-root data between the residue ring `ZMod n` and its prime-power component ring
`∏ p : n.primeFactors, ZMod (p ^ (n.factorization p))`, using mathlib's canonical CRT ring
isomorphisms `ZMod.equivPi` (all prime-power factors) and `ZMod.chineseRemainder` (two coprime
factors).

The source (`Shoup, §12.5.3 "Composite modulus"`, formalized item `Exercise 12.6.4`) observes that
for an odd composite modulus `n` whose prime factorization is known, square roots modulo the prime
powers can be recombined with the CRT algorithm into a square root modulo `n`. The reusable content
is a transport of root data across `ZMod.equivPi`:

* `ZMod.sqrtOfCRT` assembles a concrete root `r : ZMod n` from component roots;
* `ZMod.equivPi_sq` records that `ZMod.equivPi` sends squaring to componentwise squaring;
* `ZMod.isSquare_iff_isSquare_equivPi` states that `a` is a square mod `n` exactly when each of its
  CRT components is a square.

The source-facing labeled specializations at an odd composite modulus live in
`Ch12.Exercise_12_6_4`; this module must never import it.
-/

noncomputable section

public section

namespace ZMod

/-- The element of `ZMod n` determined by a family of residue classes modulo the prime powers
`p ^ (n.factorization p)`, `p` running over the prime divisors of `n`: the inverse of the
Chinese-remainder isomorphism `ZMod.equivPi hn`. Applied to a componentwise square-root datum
`r p ^ 2 = ZMod.equivPi hn a p` it produces a square root of `a` modulo `n`
(see the source-facing `Exercise 12.6.4 (1)`). -/
noncomputable def sqrtOfCRT {n : ℕ} (hn : n ≠ 0)
    (r : (p : n.primeFactors) → ZMod (p ^ (n.factorization p))) : ZMod n :=
  (ZMod.equivPi n hn).symm r

/-- The defining property of `ZMod.sqrtOfCRT`: the Chinese-remainder isomorphism `ZMod.equivPi hn`
sends the assembled element `ZMod.sqrtOfCRT hn r` back to the family of component roots `r`. This
recovers each component `r p` as `ZMod.equivPi hn (ZMod.sqrtOfCRT hn r) p`. -/
theorem sqrtOfCRT_spec {n : ℕ} (hn : n ≠ 0)
    (r : (p : n.primeFactors) → ZMod (p ^ (n.factorization p))) :
    ZMod.equivPi n hn (ZMod.sqrtOfCRT hn r) = r :=
  sorry

/-- Componentwise reading of squaring modulo `n`: the `p`-th CRT component of `x ^ 2` is the square
of the `p`-th CRT component of `x`, since `ZMod.equivPi hn` is a ring isomorphism. This is the
compatibility that lets componentwise square-root data be transported to a root modulo `n`. -/
theorem equivPi_sq {n : ℕ} (hn : n ≠ 0) (x : ZMod n) (p : n.primeFactors) :
    ZMod.equivPi n hn (x ^ 2) p = (ZMod.equivPi n hn x p) ^ 2 :=
  sorry

/-- Composite-modulus criterion for quadratic residues: `a : ZMod n` is a square modulo `n` if and
only if each of its CRT components `ZMod.equivPi hn a p` is a square modulo the prime power
`p ^ (n.factorization p)`. Equivalently, `a` has a square root modulo `n` exactly when it has one
modulo every prime power dividing `n`; the forward direction is `IsSquare.map` along the ring
isomorphism and the converse is `ZMod.sqrtOfCRT` together with `ZMod.sqrtOfCRT_spec`. -/
theorem isSquare_iff_isSquare_equivPi {n : ℕ} (hn : n ≠ 0) (a : ZMod n) :
    IsSquare a ↔ ∀ p : n.primeFactors, IsSquare (ZMod.equivPi n hn a p) :=
  sorry

/-- Two-factor Chinese-remainder companion of `ZMod.isSquare_iff_isSquare_equivPi`: for coprime
moduli `m` and `n`, a residue class `a : ZMod (m * n)` is a square modulo `m * n` if and only if
both CRT components `(ZMod.chineseRemainder h a).1` and `(ZMod.chineseRemainder h a).2` are squares
modulo `m` and `n`. This is the form used when `n = p * q` is a product of two distinct primes. -/
theorem isSquare_chineseRemainder {m n : ℕ} (h : m.Coprime n) (a : ZMod (m * n)) :
    IsSquare a ↔ IsSquare (ZMod.chineseRemainder h a).1 ∧ IsSquare (ZMod.chineseRemainder h a).2 :=
  sorry

end ZMod

end
