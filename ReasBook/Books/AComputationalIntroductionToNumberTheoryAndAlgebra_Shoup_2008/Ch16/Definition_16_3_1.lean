/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Algebra.Hom
public import Mathlib.Algebra.Algebra.Equiv

/-!
# Definition 16.3.1

"A computational introduction to number theory and algebra", §16.3 (*R-algebra homomorphisms*):

See Shoup, *A Computational Introduction to Number Theory and Algebra* (2008), PDF p. 442.





Mathlib's `AlgHom R E E′` bundles the unital ring homomorphism laws with compatibility with the
`R`-algebra structures, and `AlgEquiv R E E′` is its bijective version. The equations in the source
are the `RingHom` laws of `φ.toRingHom` together with the scalar law `φ.toLinearMap.map_smul`
and `φ.commutes`. An `R`-algebra automorphism is an `R`-algebra equivalence `AlgEquiv R E E`.
-/

universe u v w

open scoped Algebra

/- Definition 16.3.1 (1): An `R`-algebra homomorphism `E → E′` is a unital ring homomorphism that is
also `R`-linear: `ρ 1 = 1`, `ρ (α + β) = ρ α + ρ β`, `ρ (α β) = ρ α ρ β`, and `ρ (c • α) = c • ρ α`
for all `α, β : E` and `c : R`. -/
#check (AlgHom : (R : Type u) → (E : Type v) → (E' : Type w) → [CommSemiring R] → [Semiring E] → [Semiring E'] → [Algebra R E] → [Algebra R E'] → Type (max v w))
#check ((AlgHom.toRingHom : ∀ {R E E' : Type*} [CommSemiring R] [Semiring E] [Semiring E'] [Algebra R E] [Algebra R E'], AlgHom R E E' → E →+* E'))
#check ((AlgHom.toLinearMap : ∀ {R E E' : Type*} [CommSemiring R] [Semiring E] [Semiring E'] [Algebra R E] [Algebra R E'], AlgHom R E E' → E →ₗ[R] E'))
#check ((AlgHom.commutes : ∀ {R E E' : Type*} [CommSemiring R] [Semiring E] [Semiring E'] [Algebra R E] [Algebra R E'] (f : AlgHom R E E') (c : R), f (algebraMap R E c) = algebraMap R E' c))
#check ((RingHom.map_one : ∀ {α β : Type*} [NonAssocSemiring α] [NonAssocSemiring β] (f : α →+* β), f 1 = 1))
#check ((RingHom.map_add : ∀ {α β : Type*} [NonAssocSemiring α] [NonAssocSemiring β] (f : α →+* β) (a b : α), f (a + b) = f a + f b))
#check ((RingHom.map_mul : ∀ {α β : Type*} [NonAssocSemiring α] [NonAssocSemiring β] (f : α →+* β) (a b : α), f (a * b) = f a * f b))
#check ((LinearMap.map_smul : ∀ {R M M' : Type*} [Semiring R] [AddCommMonoid M] [AddCommMonoid M'] [Module R M] [Module R M'] (f : M →ₗ[R] M') (c : R) (x : M), f (c • x) = c • f x))

/- Definition 16.3.1 (2): An `R`-algebra isomorphism is a bijective `R`-algebra homomorphism, here
`AlgEquiv R E E′`. -/
#check (AlgEquiv : (R : Type u) → (E : Type v) → (E' : Type w) → [CommSemiring R] → [Semiring E] → [Semiring E'] → [Algebra R E] → [Algebra R E'] → Type (max v w))
#check ((AlgEquiv.ofBijective : ∀ {R E E' : Type*} [CommSemiring R] [Semiring E] [Semiring E'] [Algebra R E] [Algebra R E'] (f : AlgHom R E E'), Function.Bijective f → AlgEquiv R E E'))
#check ((AlgEquiv.toAlgHom : ∀ {R E E' : Type*} [CommSemiring R] [Semiring E] [Semiring E'] [Algebra R E] [Algebra R E'], AlgEquiv R E E' → AlgHom R E E'))
#check ((AlgEquiv.bijective : ∀ {R E E' : Type*} [CommSemiring R] [Semiring E] [Semiring E'] [Algebra R E] [Algebra R E'] (e : AlgEquiv R E E'), Function.Bijective e))
#check ((AlgEquiv.symm : ∀ {R E E' : Type*} [CommSemiring R] [Semiring E] [Semiring E'] [Algebra R E] [Algebra R E'], AlgEquiv R E E' → AlgEquiv R E' E))

/- Definition 16.3.1 (3): An `R`-algebra automorphism is an `R`-algebra isomorphism of an algebra
with itself, here `AlgEquiv R E E`. -/
#check ((AlgEquiv.refl : ∀ {R E : Type*} [CommSemiring R] [Semiring E] [Algebra R E], AlgEquiv R E E))
