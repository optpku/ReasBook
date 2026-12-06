/-
Authors: Yankun Wang
-/

module

public import Mathlib.RingTheory.Ideal.Defs

/-!
# Proposition 7.5.1: constructing an ideal from a closed subset

Shoup, §7.3 Ideals and quotient rings: a non-empty subset `I` of a commutative ring `R` that is
closed under addition, negation, and right multiplication by elements of `R` has `I` as the carrier
of an ideal.

The construction `Ideal.ofSet` builds the canonical bundled owner `Ideal R` directly from the set
carrier `I`; the `R`-submodule axioms are the source closure conditions (left scalar
multiplication `r * a` is right multiplication `a * r` by commutativity). The zero element is
obtained from non-emptiness, so every non-`Prop` datum is explicit. This module provides the
primitive construction and its membership/closure API for later items.
-/

@[expose] public section

universe u

namespace Ideal

/-- If `I` is a non-empty subset closed under addition, negation, and right multiplication by
every ring element, then `0 ∈ I`. -/
theorem zero_mem_ofSetClosure {R : Type u} [CommRing R] (I : Set R) (hne : I.Nonempty)
    (hadd : ∀ a ∈ I, ∀ b : R, b ∈ I → a + b ∈ I) (hneg : ∀ a ∈ I, -a ∈ I) :
    (0 : R) ∈ I :=
  sorry

/-- If `I` is closed under right multiplication by every ring element, then `I` is closed under
left multiplication as well. -/
theorem mul_mem_left_ofSetClosure {R : Type u} [CommRing R] (I : Set R)
    (hmul : ∀ a ∈ I, ∀ r : R, a * r ∈ I) {x y : R} (hy : y ∈ I) :
    x * y ∈ I :=
  sorry

/-- Ideal built from a set carrier `I`, a distinguished zero from `I.Nonempty`, and the source's
three closure conditions (addition, negation, right multiplication), with left multiplication
derived from commutativity. -/
noncomputable def ofSet {R : Type u} [CommRing R] (I : Set R) (hne : I.Nonempty)
    (hadd : ∀ a ∈ I, ∀ b : R, b ∈ I → a + b ∈ I) (hneg : ∀ a ∈ I, -a ∈ I)
    (hmul : ∀ a ∈ I, ∀ r : R, a * r ∈ I) : Ideal R :=
  { carrier := I
    add_mem' := fun (ha : _ ∈ I) (hb : _ ∈ I) ↦ hadd _ ha _ hb
    zero_mem' := zero_mem_ofSetClosure I hne hadd hneg
    smul_mem' := fun (r : R) (a : R) (ha : a ∈ I) =>
      mul_mem_left_ofSetClosure I hmul (x := r) (y := a) ha }

/-- The ideal `Ideal.ofSet I hne hadd hneg hmul` has carrier exactly the source subset `I`. -/
theorem coe_ofSet {R : Type u} [CommRing R] (I : Set R) (hne : I.Nonempty)
    (hadd : ∀ a ∈ I, ∀ b : R, b ∈ I → a + b ∈ I) (hneg : ∀ a ∈ I, -a ∈ I)
    (hmul : ∀ a ∈ I, ∀ r : R, a * r ∈ I) :
(ofSet I hne hadd hneg hmul : Set R) = I :=
  rfl

/-- Membership in `Ideal.ofSet I hne hadd hneg hmul` is membership in the source subset `I`. -/
theorem mem_ofSet {R : Type u} [CommRing R] (I : Set R) (hne : I.Nonempty)
    (hadd : ∀ a ∈ I, ∀ b : R, b ∈ I → a + b ∈ I) (hneg : ∀ a ∈ I, -a ∈ I)
    (hmul : ∀ a ∈ I, ∀ r : R, a * r ∈ I) (x : R) :
    x ∈ ofSet I hne hadd hneg hmul ↔ x ∈ I :=
  Iff.rfl

/-- A subset `I` of a ring `R` is the carrier of an ideal: some bundled `Ideal R` has `I` as its
underlying set. -/
def IsIdealSet {R : Type u} [CommRing R] (I : Set R) : Prop :=
  ∃ J : Ideal R, (J : Set R) = I

/-- The goal `IsIdealSet I` follows from closure of `I` under addition, negation, and right
multiplication, with a distinguished zero supplied by non-emptiness. -/
theorem isIdealSet_ofSet {R : Type u} [CommRing R] (I : Set R) (hne : I.Nonempty)
    (hadd : ∀ a ∈ I, ∀ b : R, b ∈ I → a + b ∈ I) (hneg : ∀ a ∈ I, -a ∈ I)
    (hmul : ∀ a ∈ I, ∀ r : R, a * r ∈ I) :
    IsIdealSet I :=
  sorry

/-- An ideal carrier `I` is itself an ideal set. -/
theorem isIdealSet_coe {R : Type u} [CommRing R] (J : Ideal R) :
    IsIdealSet (J : Set R) :=
  sorry

/-- Carrier form of `isIdealSet_ofSet`: the set constructed by `Ideal.ofSet` is an ideal set. -/
theorem isIdealSet_ofSet_coe {R : Type u} [CommRing R] (I : Set R) (hne : I.Nonempty)
    (hadd : ∀ a ∈ I, ∀ b : R, b ∈ I → a + b ∈ I) (hneg : ∀ a ∈ I, -a ∈ I)
    (hmul : ∀ a ∈ I, ∀ r : R, a * r ∈ I) :
    IsIdealSet ((ofSet I hne hadd hneg hmul : Ideal R) : Set R) :=
  sorry

/-- From an ideal set `I`, select a bundled ideal with carrier `I`. -/
noncomputable def ofIsIdealSet {R : Type u} [CommRing R] (I : Set R) (h : IsIdealSet I) :
    Ideal R :=
  Classical.choose h

/-- The ideal `Ideal.ofIsIdealSet I h` has carrier exactly the set `I`. -/
theorem coe_ofIsIdealSet {R : Type u} [CommRing R] (I : Set R) (h : IsIdealSet I) :
    (ofIsIdealSet I h : Set R) = I :=
  Classical.choose_spec h

/-- Membership in `Ideal.ofIsIdealSet I h` is membership in the source set `I`. -/
theorem mem_ofIsIdealSet {R : Type u} [CommRing R] (I : Set R) (h : IsIdealSet I)
    (x : R) : x ∈ ofIsIdealSet I h ↔ x ∈ I :=
  Set.ext_iff.mp (coe_ofIsIdealSet I h) x

end Ideal

end
