/-
Authors: Yankun Wang
-/

module

public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Remark 19.4.1: the standing finite-field setup of §19.4

Throughout §19.4, `F` is a finite field of cardinality `q`, `E` is an extension of degree `ℓ`
over `F`, and `σ` is the Frobenius map on `E` over `F`. In mathlib terms these are the
cardinality `Fintype.card F`, the degree `Module.finrank F E`, and the `q`-power Frobenius
automorphism `FiniteField.frobeniusAlgEquivOfAlgebraic F E` of an algebraic extension, which
already owns this data; the labeled entry below merely records these canonical objects.
-/

public section

universe u v

/-
Remark 19.4.1. Let `F` be a finite field, `E` an algebraic extension of `F`, `q = Fintype.card F`,
`ℓ = Module.finrank F E`, and `σ` the `q`-power Frobenius automorphism
`FiniteField.frobeniusAlgEquivOfAlgebraic F E ∈ Gal(E/F)`, whose underlying map is `x ↦ x ^ q`.
-/
section
variable (F : Type u) (E : Type v) [Field F] [Fintype F] [Field E] [Algebra F E]
  [FiniteDimensional F E] [Algebra.IsAlgebraic F E]

#check (Fintype.card F : ℕ)
#check (Module.finrank F E : ℕ)
#check (FiniteField.frobeniusAlgEquivOfAlgebraic F E : Gal(E/F))

end

end
