/-
Authors: Yankun Wang
-/

module

public import Mathlib.FieldTheory.Finite.Basic

/-!
# The `q`-power Frobenius map is an `F`-algebra homomorphism

For a finite field `F` of cardinality `q = Fintype.card F` and an `F`-algebra `E`, the map
`σ : E → E`, `σ α = α ^ q`, is an `F`-algebra homomorphism. The canonical bundled owner is
mathlib's `FiniteField.frobeniusAlgHom F E : E →ₐ[F] E`.
-/

public section

universe u v

namespace Ch19.Theorem_19_2_3

variable (F : Type u) (E : Type v) [Field F] [Fintype F] [CommRing E] [Algebra F E]

/-- The Frobenius map of `E` over `F`: the bundled `F`-algebra endomorphism `σ α = α ^ q`,
where `q = Fintype.card F`. -/
noncomputable def frobeniusMap : E →ₐ[F] E := FiniteField.frobeniusAlgHom F E

/-- The Frobenius map of `E` over `F` sends `α` to `α ^ q`, `q = Fintype.card F`. -/
theorem frobeniusMap_apply (x : E) : frobeniusMap F E x = x ^ Fintype.card F := FiniteField.frobeniusAlgHom_apply F E x

/-- Theorem 19.2.3 (source Theorem 19.7, page 512): let `E` be an `F`-algebra with `F` finite of
cardinality `q = Fintype.card F`. Then the map `σ : E → E`, `σ α = α ^ q`, is an `F`-algebra
homomorphism; this `σ` is called the Frobenius map on `E` over `F`, and is the bundled
endomorphism `frobeniusMap F E : E →ₐ[F] E`. -/
theorem coe_frobeniusAlgHom_eq_pow_card :
    ⇑(FiniteField.frobeniusAlgHom F E) = fun x : E ↦ x ^ Fintype.card F := FiniteField.coe_frobeniusAlgHom F E

/-- The source's `σ : E → E` is the underlying function of the Frobenius algebra endomorphism. -/
theorem coe_frobeniusMap : ⇑(frobeniusMap F E) = fun x : E ↦ x ^ Fintype.card F := FiniteField.coe_frobeniusAlgHom F E

/-! Canonical owners of the source's ingredients: the bundled Frobenius algebra endomorphism,
its pointwise law, and its coercion law. -/

#check FiniteField.frobeniusAlgHom
#check FiniteField.coe_frobeniusAlgHom
#check FiniteField.frobeniusAlgHom_apply

end Ch19.Theorem_19_2_3
