/-
Authors: Yankun Wang
-/

module

public import Mathlib.RingTheory.UniqueFactorizationDomain.Basic
public import Mathlib.RingTheory.Polynomial.UniqueFactorization
public import Mathlib.Algebra.EuclideanDomain.Int

/-!
# Proposition 16.16.1: the integers and field polynomials are unique factorization domains

See Shoup, *A Computational Introduction to Number Theory and Algebra* (2008), PDF p. 469.



This is motivating prose rather than a standalone printed proposition. The two claims are
canonical instances of mathlib's `Prop`-class `UniqueFactorizationMonoid`: the integers `ℤ` and,
for any field `F`, the polynomial ring `F[X]`. The "more general phenomenon" is the class itself,
whose definition and characterizing `iff` are owned by `Definition 16.17.1`; this file only records
the two source instances.

The labelled block below is the main source-facing entry: a canonical-reuse `#check` of the owner
and of the polynomial instance, together with `example`s for `ℤ` and `F[X]`.
-/

/-
Proposition 16.16.1: the ring of integers and the ring of polynomials over a field both enjoy a
unique factorization property.

The general phenomenon is the class `UniqueFactorizationMonoid`; the two source cases are its
canonical instances on `ℤ` and `F[X]`. The class is defined on `CommMonoidWithZero`, and its
instances for `ℤ` and field polynomial rings are supplied by mathlib.
-/
#check @UniqueFactorizationMonoid
#check @Polynomial.uniqueFactorizationMonoid

-- Proposition 16.16.1 (1): the ring of integers enjoys unique factorization.
example : UniqueFactorizationMonoid ℤ := inferInstance

-- Proposition 16.16.1 (2): the ring of polynomials over a field enjoys unique factorization.
example (F : Type u) [Field F] : UniqueFactorizationMonoid (Polynomial F) := inferInstance
