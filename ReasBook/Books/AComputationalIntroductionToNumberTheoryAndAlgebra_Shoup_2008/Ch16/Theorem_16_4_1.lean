/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Polynomial.AlgebraMap

/-!
# Theorem 16.4.1

*A computational introduction to number theory and algebra*, §16.4 (*Polynomial evaluation*).

The source statement (numbered "Theorem 16.7" in the passage) says: if
`ρ : A → B` is an `R`-algebra homomorphism, then for all `g ∈ R[X]` and `x ∈ A`,
`ρ (g(x)) = g (ρ(x))`. In Lean, `g(x)` is `Polynomial.aeval x g`, so the source identity
is exactly the canonical commutation law of polynomial evaluation with `R`-algebra maps.

The source's objects are `ρ : F` (the `R`-algebra homomorphism, with `F` an
`AlgHomClass F R A B`), `x : A` (the evaluated element), and `g : R[X]` (the polynomial).
-/

public section

/-
Theorem 16.4.1: if `ρ : A → B` is an `R`-algebra homomorphism, then for every
`x : A` and `g : R[X]` the source identity `ρ (g(x)) = g (ρ(x))` holds, written as
`Polynomial.aeval (ρ x) g = ρ (Polynomial.aeval x g)`. The source prints this as
Theorem 16.7.
-/
#check (Polynomial.aeval_algHom_apply :
  ∀ {R A B : Type*} {F : Type*} [CommSemiring R] [Semiring A] [Semiring B]
    [Algebra R A] [Algebra R B] [FunLike F A B] [AlgHomClass F R A B]
    (f : F) (x : A) (g : Polynomial R), Polynomial.aeval (f x) g = f (Polynomial.aeval x g))

end
