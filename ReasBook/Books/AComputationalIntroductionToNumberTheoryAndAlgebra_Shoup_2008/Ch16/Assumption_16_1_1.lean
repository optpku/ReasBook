/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Algebra.Defs

/-!
# Assumption 16.1.1

See Shoup, *A Computational Introduction to Number Theory and Algebra* (2008), PDF p. 439.

See Shoup, *A Computational Introduction to Number Theory and Algebra* (2008), PDF p. 439.




The source fixes the ambient ring convention for all of §16.1: `R` denotes a commutative ring with
unity, recorded as the mathlib class `CommRing R`. The second clause records that a ring, when
equipped with an algebra structure, is naturally viewed as a module over `R` through the scalar
action of that algebra structure. Mathlib already owns both facts: `Algebra.toModule` supplies the
inferred instance `Module R A` from `[Algebra R A]`, and `Algebra.smul_def` is its defining scalar
law `r • a = algebraMap R A r * a`. Specializing to `A = R` via the canonical `Algebra.id` recovers
the self-module structure of a commutative ring, whose scalar action is ring multiplication.

The core is stated at `CommRing` level, for both `R` and the algebra `A`, matching the source's
commutative-ring-with-unity convention.
-/

/- Assumption 16.1.1: the ambient commutative ring convention, together with the canonical
`Algebra.toModule` structure that views a commutative `R`-algebra as a module over `R`, and the
self-module structure of `R` itself via `Algebra.id R`. -/
section

variable {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]

#check (Algebra.toModule (R := R) (A := A) : Module R A)
#check (Algebra.smul_def : ∀ (r : R) (a : A), r • a = algebraMap R A r * a)

end

section

variable {R : Type u} [CommRing R]

#check (inferInstance : Module R R)
#check (smul_eq_mul : ∀ a b : R, a • b = a * b)

end
