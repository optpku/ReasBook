/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Ring.Units
public import Mathlib.Algebra.Group.Units.Hom

/-!
# Exercise 7.6.17: units under a ring homomorphism

Shoup, Exercise 7.62 (§7.4 Ring homomorphisms and isomorphisms). For a ring homomorphism
`ρ : R →+* S`:

1. every unit of `R` maps to a unit of `S`, i.e. `ρ(Rˣ) ⊆ Sˣ`; and
2. restriction of `ρ` to the unit groups gives a group homomorphism
   `ρˣ : Rˣ →* Sˣ`, sending `u` to `ρ u`.

Both statements are mathlib's canonical API: the elementwise form is
`RingHom.isUnit_map`, and the bundled restricted homomorphism is
`Units.map ρ.toMonoidHom`, whose underlying value on `u` is recorded by
`Units.coe_map`.
-/

/- Exercise 7.6.17 (1): a ring homomorphism sends units to units. -/
#check (RingHom.isUnit_map :
  ∀ {α β : Type*} [Semiring α] [Semiring β] (f : α →+* β) {a : α},
    IsUnit a → IsUnit (f a))

/- Exercise 7.6.17 (2): restriction to unit groups is a bundled group homomorphism. -/
#check (Units.map :
  ∀ {M N : Type*} [Monoid M] [Monoid N], (M →* N) → Mˣ →* Nˣ)

-- The restricted map sends a unit `u` to `ρ u`, so it is the restriction of `ρ`.
#check (Units.coe_map :
  ∀ {M N : Type*} [Monoid M] [Monoid N] (f : M →* N) (x : Mˣ),
    (Units.map f x : N) = f x)
