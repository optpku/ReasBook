/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Algebra.Ring.MinimalAxioms

/-!
# Definition 7.1.1: commutative ring with unity

Shoup, §7.1 (printed in the source as "Definition 7.1"): a commutative ring with unity is a set `R`
with addition and multiplication such that (i) `R` under addition is an abelian group (identity
`0_R`); (ii) multiplication is associative; (iii) multiplication distributes over addition on both
sides; (iv) there is a multiplicative identity `1_R` with `1_R * a = a = a * 1_R`;
(v) multiplication is commutative.

Clause mapping: (i) `[CommRing R]` gives an abelian group under addition; (ii) `mul_assoc`;
(iii) `left_distrib` and `right_distrib`; (iv) `one_mul` and `mul_one`; (v) `mul_comm`.

The canonical mathlib owner is the typeclass `CommRing`. The constructor
`CommRing.ofMinimalAxioms` records the source axiom set (deriving `mul_one` and `right_distrib`
from commutativity), and `Ring.ofMinimalAxioms` gives the noncommutative analogue. No new owner,
theorem, or instance is introduced. Throughout Chapter 7 "ring" means commutative ring with
unity, i.e. `[CommRing R]`; `CommRing` requires neither non-triviality nor decidable equality,
matching the source.
-/

universe u

/-
Definition 7.1.1: A commutative ring with unity is a set `R` with addition and multiplication
forming an abelian group under addition with identity `0_R`, associative multiplication, two-sided
distributivity, a two-sided multiplicative identity `1_R`, and commutative multiplication. The
canonical owner is the typeclass `CommRing R` on a carrier `R : Type u`, with no non-triviality or
decidable-equality assumption.
-/
#check (CommRing : Type u → Type u)

#check (CommRing.ofMinimalAxioms :
  ∀ {R : Type u} [Add R] [Mul R] [Neg R] [Zero R] [One R],
    (∀ a b c : R, a + b + c = a + (b + c)) →
    (∀ a : R, 0 + a = a) →
    (∀ a : R, -a + a = 0) →
    (∀ a b c : R, a * b * c = a * (b * c)) →
    (∀ a b : R, a * b = b * a) →
    (∀ a : R, 1 * a = a) →
    (∀ a b c : R, a * (b + c) = a * b + a * c) →
    CommRing R)
#check (Ring.ofMinimalAxioms :
  ∀ {R : Type u} [Add R] [Mul R] [Neg R] [Zero R] [One R],
    (∀ a b c : R, a + b + c = a + (b + c)) →
    (∀ a : R, 0 + a = a) →
    (∀ a : R, -a + a = 0) →
    (∀ a b c : R, a * b * c = a * (b * c)) →
    (∀ a : R, 1 * a = a) →
    (∀ a : R, a * 1 = a) →
    (∀ a b c : R, a * (b + c) = a * b + a * c) →
    (∀ a b c : R, (a + b) * c = a * c + b * c) →
    Ring R)

/- Clause (ii): multiplication is associative. -/
#check (mul_assoc : ∀ {G : Type u} [Semigroup G] (a b c : G), a * b * c = a * (b * c))
/- Clause (iii): multiplication distributes over addition on the left. -/
#check (left_distrib :
  ∀ {R : Type u} [Mul R] [Add R] [LeftDistribClass R] (a b c : R), a * (b + c) = a * b + a * c)
/- Clause (iii): multiplication distributes over addition on the right. -/
#check (right_distrib :
  ∀ {R : Type u} [Mul R] [Add R] [RightDistribClass R] (a b c : R), (a + b) * c = a * c + b * c)
/- Clause (iv): the multiplicative identity is a left identity. -/
#check (one_mul : ∀ {M : Type u} [MulOneClass M] (a : M), 1 * a = a)
/- Clause (iv): the multiplicative identity is a right identity. -/
#check (mul_one : ∀ {M : Type u} [MulOneClass M] (a : M), a * 1 = a)
/- Clause (v): multiplication is commutative. -/
#check (mul_comm : ∀ {G : Type u} [CommMagma G] (a b : G), a * b = b * a)
