/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Algebra.Ring.MinimalAxioms
public import Mathlib.Algebra.Ring.Int.Defs

/-!
# Definition 7.1.2: ring means commutative ring with unity

Shoup, §7.1 (printed in the source as "Definition 7.1.2"): there exist more general (and less
convenient) types of rings, obtained by dropping properties (iv) (multiplicative identity) and
(v) (commutativity); such a general ring is not the notion used in this text. To simplify
terminology, from here on "ring" always means a commutative ring with unity.

In Lean this is exactly the typeclass `CommRing`, which is a type with ring structure whose
multiplication is commutative and has a multiplicative identity; it does not require
non-triviality or decidable equality. No new owner, alias, theorem, or instance is introduced.
-/

universe u

/- Definition 7.1.2: "ring" always means a commutative ring with unity; the canonical owner is
`CommRing`, which requires no nontriviality and no decidable equality. -/
#check (CommRing : Type u → Type u)

#check (CommRing.toCommSemiring : {R : Type u} → [CommRing R] → CommSemiring R)
#check (CommRing.ofMinimalAxioms :
  {R : Type u} → [Add R] → [Mul R] → [Neg R] → [Zero R] → [One R] →
    (∀ a b c : R, a + b + c = a + (b + c)) →
    (∀ a : R, 0 + a = a) →
    (∀ a : R, -a + a = 0) →
    (∀ a b c : R, a * b * c = a * (b * c)) →
    (∀ a b : R, a * b = b * a) →
    (∀ a : R, 1 * a = a) →
    (∀ a b c : R, a * (b + c) = a * b + a * c) →
    CommRing R)
#check (Int.instCommRing : CommRing ℤ)
