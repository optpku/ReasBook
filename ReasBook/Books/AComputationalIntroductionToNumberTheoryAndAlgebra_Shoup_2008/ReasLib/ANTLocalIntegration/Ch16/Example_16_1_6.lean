/-
Authors: Yankun Wang
-/

module

public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.Algebra.Module.Submodule.RestrictScalars

/-!
# Example 16.1.6

Let `R` be a commutative ring, let `E` be a commutative `R`-algebra, and let
`I` be an ideal of `E`. Then `I` is also an `R`-submodule of `E`, so the
quotient ring `E ⧸ I` is an `R`-module, and indeed an `R`-algebra, the
quotient algebra of `E` modulo `I`. For `α, β ∈ E` and `c ∈ R`,
`[α] + [β] = [α + β]`, `[α] * [β] = [α * β]`, and `c • [α] = [c • α]`.

This item identifies existing mathlib structure: the quotient algebra is
`Ideal.Quotient.algebra`, with algebra structure map factoring through
`algebraMap R E`, and the class map is `Ideal.Quotient.mkₐ`.
-/

open Ideal

universe u

variable {R E : Type u} [CommRing R] [CommRing E] [Algebra R E] (I : Ideal E)

/- Example 16.1.6: an ideal `I` of an `R`-algebra `E` makes the quotient `E ⧸ I` an
`R`-algebra, with structure map factoring through `algebraMap R E`. -/
#check (Quotient.algebra R (A := E) (I := I) : Algebra R (E ⧸ I))

/- Example 16.1.6: the class map is the `R`-algebra homomorphism `Quotient.mkₐ R I`, whose
underlying ring homomorphism is `Ideal.Quotient.mk I`, and the algebra structure map agrees
with `Ideal.Quotient.mk` on scalars. -/
#check (Quotient.mkₐ R I : E →ₐ[R] E ⧸ I)
#check Quotient.mkₐ_toRingHom (R₁ := R) (I := I)
#check Quotient.mkₐ_eq_mk (R₁ := R) (I := I)
#check Quotient.mk_comp_algebraMap (R₁ := R) (I := I)
#check Quotient.mk_algebraMap (R₁ := R) (I := I)

/- Example 16.1.6: addition, multiplication, the unit, and scalar multiplication in `E ⧸ I`
are computed on representatives. -/
#check (Ideal.Quotient.mk I).map_add
#check (Ideal.Quotient.mk I).map_mul
#check (Ideal.Quotient.mk I).map_one
#check Submodule.Quotient.mk_smul (p := (I : Submodule E E))

/- The scalar in the source is from the base ring R (PDF p. 441). -/
#check ((I : Submodule E E).restrictScalars R : Submodule R E)

public section
namespace ANTLocal.Ch16

theorem idealQuotient_mk_smul (c : R) (a : E) :
    Ideal.Quotient.mk I (c • a) = c • Ideal.Quotient.mk I a := by
  simpa only [Ideal.Quotient.mkₐ_eq_mk] using map_smul (Ideal.Quotient.mkₐ R I) c a

end ANTLocal.Ch16
end
