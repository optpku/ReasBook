/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Ring.Pi
public import Mathlib.Algebra.Ring.CompTypeclasses

/-!
# Exercise 7.6.7: coordinate projections of a product of rings are surjective ring homs

Mathlib owns the coordinate projection of a product of rings as the bundled ring homomorphism
`Pi.evalRingHom R i : (∀ j, R j) →+* R i`, whose underlying function is `x ↦ x i`. Its
surjectivity is supplied as an anonymous `RingHomSurjective` instance, and `RingHom.surjective`
extracts the elementwise statement. This file is the source bridge for Exercise 7.6.7: it checks
the inferred instance together with the elementwise surjectivity corollary.
-/

universe u v

/-
Exercise 7.6.7: coordinate projections of a product of rings are surjective ring homs. For rings
`R j` indexed by an arbitrary type and any index `i`, the coordinate projection
`Pi.evalRingHom R i` carries a `RingHomSurjective` instance, so it is a surjective ring
homomorphism.
-/
#check ((fun {ι : Type u} {R : ι → Type v} [∀ j, Ring (R j)] (i : ι) =>
    (inferInstance : RingHomSurjective (Pi.evalRingHom R i))) :
  ∀ {ι : Type u} {R : ι → Type v} [∀ j, Ring (R j)] (i : ι),
    RingHomSurjective (Pi.evalRingHom R i))

/-
Elementwise form of Exercise 7.6.7: for each index `i`, the coordinate projection
`Pi.evalRingHom R i` is `Function.Surjective`, i.e. every element of `R i` occurs as a coordinate
of a family in `∀ j, R j`.
-/
#check ((fun {ι : Type u} {R : ι → Type v} [∀ j, Ring (R j)] (i : ι) =>
    (RingHom.surjective (Pi.evalRingHom R i) : Function.Surjective (Pi.evalRingHom R i))) :
  ∀ {ι : Type u} {R : ι → Type v} [∀ j, Ring (R j)] (i : ι),
    Function.Surjective (Pi.evalRingHom R i))
