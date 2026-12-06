/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Module.RingHom

/-!
# Example 13.1.5: an extension ring as a module over its base ring

If `E` is a ring containing `R` as a subring, then `E` is a module over `R`,
with addition and scalar multiplication defined using the ring operations of
`E`. The subring inclusion is formalized as a ring homomorphism `a : R →+* E`;
the resulting module structure is `a.toModule`, and its scalar action is
multiplication by `a c` in `E`.
-/

universe u

/- Example 13.1.5: a ring homomorphism `a : R →+* E` gives `E` the structure of an
`R`-module, with addition inherited from `E` and scalar multiplication
`c • x = a c * x` defined by multiplication in `E`; the inclusion `R ⊆ E` is
formalized as `a : R →+* E`. -/
#check @RingHom.toModule

/- Example 13.1.5: the scalar action of `RingHom.toModule a` is multiplication in `E`
by the image of the scalar under `a`. -/
#check @RingHom.toModule_smul
