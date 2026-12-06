/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Algebra.Module.Basic

/-!
# Example 13.1.3: `R[X]` as an `R`-module

Example 13.1.3: for a commutative ring `R`, the polynomial ring `Polynomial R` forms an
`R`-module in the natural way, with addition and scalar multiplication defined from the
addition and multiplication of the polynomial ring.

Mathlib owns the module structure as
`Polynomial.module : Module S (Polynomial R)` for every `[Semiring S]` and `[Module S R]`;
taking `S := R` with the regular module `Semiring.toModule` gives the source's `R`-module.
Its scalar action is multiplication by constant polynomials, recorded by
`Polynomial.C_mul' : C a * f = a • f`.
-/

universe u

-- Example 13.1.3. The polynomial ring `R[X]` is an `R`-module with coefficientwise
-- addition and scalar multiplication `a • f = C a * f`.
#check @Polynomial.module
#check @Semiring.toModule
#check Polynomial.C_mul'
#check Polynomial.C_mul
#check Polynomial.smul_C

noncomputable example (R : Type u) [CommRing R] : Module R (Polynomial R) :=
  inferInstance

example (R : Type u) [CommRing R] (a : R) (f : Polynomial R) :
    a • f = Polynomial.C a * f :=
  (Polynomial.C_mul' a f).symm
