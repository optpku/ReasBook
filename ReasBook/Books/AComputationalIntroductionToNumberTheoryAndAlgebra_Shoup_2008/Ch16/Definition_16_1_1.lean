/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Algebra.Defs

/-!
# Definition 16.1.1

"A computational introduction to number theory and algebra", §16.1 (*Algebras*):

> Definition 16.1. An `R`-algebra is a set `E`, together with addition and multiplication
> operations on `E`, and a function `μ : R × E → E`, such that
> (i) `E` is a commutative ring;
> (ii) `E` is an `R`-module under `+` and the scalar multiplication `μ`;
> (iii) `(c α) β = c (α β) = α (c β)` for all `c ∈ R`, `α β ∈ E`.

Throughout §16.1 the source fixes `R` to be a commutative ring with unity (Assumption 16.1.1), so
the ambient surface is `[CommRing R] [CommRing E] [Algebra R E]`.

This notion is exactly mathlib's canonical `Algebra R E` class, and this item is recorded as
canonical reuse rather than a redefinition:

* clause (i) is `CommRing E` (the operations of `E`);
* clause (ii) is the bundled structure map `algebraMap R E : R →+* E`, the module instance
  `Algebra.toModule`, and the law `Algebra.smul_def : r • a = algebraMap R E r * a`, which identifies
  `μ(c, -)` with multiplication by the image of `c`;
* clause (iii) is `Algebra.smul_mul_assoc : (c • α) * β = c • (α * β)` for `(c α) β = c (α β)`
  and `Algebra.mul_smul_comm : α * (c • β) = c • (α * β)` for `α (c β) = c (α β)`;
* commutation of scalars with `E` is `Algebra.commutes`.
-/

#check @Algebra
#check @algebraMap
#check @Algebra.toModule
#check @Algebra.smul_def
#check @Algebra.smul_mul_assoc
#check @Algebra.mul_smul_comm
#check @Algebra.commutes
