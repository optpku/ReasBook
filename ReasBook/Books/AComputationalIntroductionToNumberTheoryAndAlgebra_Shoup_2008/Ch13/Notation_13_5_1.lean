/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Module.Defs
public import Mathlib.Algebra.Module.End
public import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Notation 13.5.1: vector-space vocabulary

See Shoup, *A Computational Introduction to Number Theory and Algebra* (2008), PDF p. 388.



This is a terminology convention, not a new mathematical notion. Mathlib has no separate
vector-space hierarchy: for `F` a field and `V` an additive commutative group with a `Module F V`
structure, `V` is an `F`-vector space. The source's vocabulary is owned as follows.

* subspace ↦ `Submodule F V`, quotient space ↦ `V ⧸ p` for `p : Submodule F V`;
* `F`-vector space homomorphism ↦ `LinearMap F V W`, notation `V →ₗ[F] W`;
* isomorphism ↦ `LinearEquiv F V W`, notation `V ≃ₗ[F] W`;
* automorphism of `V` ↦ `LinearEquiv F V V` (notation `V ≃ₗ[F] V`), i.e. an endomorphism
  `Module.End F V` that is a unit.

No new declaration is introduced; the canonical owners are checked below.
-/

open scoped LinearEquiv

universe u v w

/-
Notation 13.5.1: the vocabulary of vector spaces over a field `F`. An `F`-vector space is a
type `V` with `[AddCommGroup V] [Module F V]`, for `[Field F]`.
-/

variable (F : Type u) (V : Type v) (W : Type w)
variable [Field F] [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]

#check (Submodule F V : Type v)

section Quotient

variable (p : Submodule F V)

#check (V ⧸ p : Type v)

end Quotient

#check (V →ₗ[F] W : Type (max v w))
#check (V ≃ₗ[F] W : Type (max v w))
#check (V ≃ₗ[F] V : Type v)
#check (Module.End F V : Type v)
