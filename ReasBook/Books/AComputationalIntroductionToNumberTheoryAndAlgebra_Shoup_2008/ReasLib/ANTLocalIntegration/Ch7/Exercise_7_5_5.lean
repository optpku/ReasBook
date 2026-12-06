/-
Authors: Yankun Wang
-/

module

public import Mathlib.RingTheory.Ideal.Basic
public import Mathlib.Algebra.Ring.Subring.Basic
public import Mathlib.RingTheory.TwoSidedIdeal.Operations

/-!
# Exercise 7.5.5: the subring `I + S` and the ideal `I` inside it

Shoup, §7.3 Ideals and quotient rings, source exercise 7.29:

See Shoup, *A Computational Introduction to Number Theory and Algebra* (2008), PDF p. 207.


Here `I + S` denotes the set of elementwise sums `{i + s | i ∈ I, s ∈ S}`, as in the source's
definition of `I₁ + I₂`. The first clause is realized concretely as the bundled subring
`Ideal.addSubring I S : Subring R`, and the second clause as the bundled two-sided ideal
`Ideal.addSubringIdeal I S : TwoSidedIdeal (I.addSubring S)` with carrier
`{x : I.addSubring S | (x : R) ∈ I}`. The source works over commutative rings with unity, so
`R` carries `[CommRing R]`.

All proof bodies are deferred (`:= sorry`): this is the statement stage.
-/

public section

universe u

namespace Ideal

open Subring

variable {R : Type u} [CommRing R]

/-- The set of elementwise sums of an ideal and a subring, `{x | ∃ i ∈ I, ∃ s ∈ S, i + s = x}`. -/
def addSubringSet (I : Ideal R) (S : Subring R) : Set R := {x | ∃ i ∈ I, ∃ s ∈ S, i + s = x}

/-- Exercise 7.5.5, source EXERCISE 7.29 (1). The sum `I + S` of an ideal `I` and a subring `S`
is a subring of `R`: the bundled subring with carrier the elementwise sums
`{x | ∃ i ∈ I, ∃ s ∈ S, i + s = x}`, which is a subring because `I` is additive and absorbs
multiplication by elements of `S`. -/
def addSubring (I : Ideal R) (S : Subring R) : Subring R where
  carrier := addSubringSet I S
  zero_mem' := sorry
  add_mem' := sorry
  neg_mem' := sorry
  mul_mem' := sorry
  one_mem' := sorry

/-- Membership in `I + S`: an element is a sum of an element of the ideal `I` and an element of
the subring `S`. -/
lemma mem_addSubring (I : Ideal R) (S : Subring R) (x : R) :
    x ∈ I.addSubring S ↔ ∃ i ∈ I, ∃ s ∈ S, i + s = x :=
  sorry

/-- The carrier of `I + S` is the set of elementwise sums `{i + s | i ∈ I, s ∈ S}`. -/
lemma coe_addSubring (I : Ideal R) (S : Subring R) :
    (I.addSubring S : Set R) = {x | ∃ i ∈ I, ∃ s ∈ S, i + s = x} :=
  sorry

/-- Every element of `S` lies in `I + S`, written with `0 ∈ I`. -/
lemma subring_le_addSubring (I : Ideal R) (S : Subring R) : S ≤ I.addSubring S :=
  sorry

/-- The ideal `I` is contained in `I + S`, written with `0, 1 ∈ S`. -/
lemma ideal_le_addSubring (I : Ideal R) (S : Subring R) : (I : Set R) ⊆ I.addSubring S :=
  sorry

/-- Exercise 7.5.5, source EXERCISE 7.29 (2). The ideal `I`, viewed inside the subring `I + S`,
is a two-sided ideal:
the bundled two-sided ideal with carrier `{x : I.addSubring S | (x : R) ∈ I}`. -/
def addSubringIdeal (I : Ideal R) (S : Subring R) : TwoSidedIdeal (I.addSubring S) :=
  TwoSidedIdeal.mk'
    {x : I.addSubring S | ((x : I.addSubring S) : R) ∈ I}
    sorry sorry sorry sorry sorry

/-- The carrier of `I` as an ideal of `I + S` consists of the points of `I + S` lying in `I`. -/
lemma coe_addSubringIdeal (I : Ideal R) (S : Subring R) :
    (I.addSubringIdeal S : Set (I.addSubring S)) = {x | ((x : I.addSubring S) : R) ∈ I} :=
  sorry

/-- Membership in `I` viewed as an ideal of `I + S`. -/
lemma mem_addSubringIdeal_iff (I : Ideal R) (S : Subring R) (x : I.addSubring S) :
    x ∈ I.addSubringIdeal S ↔ ((x : I.addSubring S) : R) ∈ I :=
  sorry

end Ideal

end
