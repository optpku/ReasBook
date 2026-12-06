/-
Authors: Yankun Wang
-/

module

public import Mathlib.FieldTheory.Fixed
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch16.Remark_16_3_1_FixedPoints

/-!
# Definition 19.3.1: the fixed field of an `F`-algebra automorphism

For a field `E` over a field `F` and an `F`-algebra automorphism `ρ : E ≃ₐ[F] E`, the
subalgebra of `E` fixed by `ρ` is `K = {α ∈ E : ρ α = α}`. It is not merely a subalgebra
but a field, hence an intermediate field of `E` over `F`.

Mathlib already owns this notion: `FixedBy.intermediateField F E ρ` is the
`IntermediateField F E` with carrier the fixed points `fixedBy E ρ`, and
`FixedBy.subfield` records the underlying subfield structure, with pointwise
characterization `FixedBy.subfield_mem_iff`. The assertions below are only the pointwise
bridge recovering the textbook's defining equation, together with the intermediate-field
conclusion.
-/

public section

universe u v

variable {F : Type u} {E : Type v} [Field F] [Field E] [Algebra F E]

-- Canonical owner (Definition 19.3.1): for every `F`-algebra automorphism `ρ` of `E`, the
-- fixed set `K = {α ∈ E : ρ α = α}` is a field, hence an intermediate field, namely the
-- canonical `FixedBy.intermediateField F E ρ : IntermediateField F E`.
example (ρ : E ≃ₐ[F] E) : IntermediateField F E := FixedBy.intermediateField F E ρ

/- The fixed points of `ρ` form a subfield of `E` (`FixedBy.subfield E ρ`). -/
theorem fixed_field_subfield (ρ : E ≃ₐ[F] E) (x : E) :
    x ∈ FixedBy.subfield E ρ ↔ ρ x = x :=
  FixedBy.subfield_mem_iff E ρ x

/-- Definition 19.3.1: for a field extension `E` of `F` and an `F`-algebra automorphism
`ρ : E ≃ₐ[F] E` (the source's `F`-algebra homomorphism `ρ : E → E`), the fixed subalgebra
`K = {α ∈ E : ρ α = α}` is itself a field, hence the intermediate field
`FixedBy.intermediateField F E ρ : IntermediateField F E`; membership is exactly `ρ x = x`. -/
theorem fixed_field_mem_iff (ρ : E ≃ₐ[F] E) (x : E) :
    x ∈ (FixedBy.intermediateField F E ρ : IntermediateField F E) ↔ ρ x = x :=
  FixedBy.intermediateField_mem_iff F E ρ x

namespace ANTLocal.Ch19

/-- The fixed elements of any algebra endomorphism of a field form an
intermediate field, whether or not the map is surjective. -/
noncomputable def fixedFieldOfEndomorphism (ρ : E →ₐ[F] E) : IntermediateField F E :=
  (AlgHom.fixedSubalgebra ρ).toIntermediateField (by sorry)

theorem mem_fixedFieldOfEndomorphism (ρ : E →ₐ[F] E) (a : E) :
    a ∈ fixedFieldOfEndomorphism ρ ↔ ρ a = a := sorry

end ANTLocal.Ch19
end
