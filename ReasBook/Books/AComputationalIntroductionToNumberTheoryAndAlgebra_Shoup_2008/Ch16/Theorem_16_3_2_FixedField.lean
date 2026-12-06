/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch16.Remark_16_3_1
public import Mathlib.Algebra.Field.Subfield.Defs

/-!
# The fixed subfield of an algebra endomorphism

For a commutative ring `R`, a field `E` that is an `R`-algebra, and an `R`-algebra endomorphism
`ρ : E →ₐ[R] E`, this module constructs the subfield
`S := {α : E | ρ α = α}` of `E` and exposes the canonical field structure on `S`.

Membership in `S` is the membership in the fixed subalgebra `AlgHom.fixedSubalgebra ρ` from the
dependency item `Remark 16.3.1`; the subfield owner only adds the inverse-closure condition.
-/

@[expose] public section

universe u

namespace AlgHom

variable {R E : Type u} [CommRing R] [Field E] [Algebra R E]

/-- The subfield `S := {α ∈ E : ρ α = α}` of a field `E` fixed by an `R`-algebra endomorphism
`ρ : E →ₐ[R] E`; its carrier is the fixed subalgebra `AlgHom.fixedSubalgebra ρ`. -/
public noncomputable def fixedSubfieldOfEndo (ρ : E →ₐ[R] E) : Subfield E where
  toSubring :=
    { (AlgHom.fixedSubalgebra ρ).toSubsemiring with
      neg_mem' := fun hx ↦ (AlgHom.fixedSubalgebra ρ).neg_mem hx }
  inv_mem' _ hx := by
    change ρ _ = _ at hx
    change ρ _ = _
    rw [map_inv₀, hx]
    rfl

/-- The fixed subfield of an algebra endomorphism is the set of its fixed points. -/
public theorem mem_fixedSubfieldOfEndo (ρ : E →ₐ[R] E) (x : E) :
    x ∈ fixedSubfieldOfEndo ρ ↔ ρ x = x := by rfl

/-- The fixed subfield of an algebra endomorphism has the fixed subalgebra as underlying
`R`-subalgebra. -/
public theorem fixedSubfieldOfEndo_toSubalgebra (ρ : E →ₐ[R] E) :
    Subalgebra.copy (AlgHom.fixedSubalgebra ρ) (fixedSubfieldOfEndo ρ : Set E) rfl =
      AlgHom.fixedSubalgebra ρ := by rfl

/-- If `x` is fixed by the `R`-algebra endomorphism `ρ`, then so is its inverse in the field `E`. -/
public theorem fixedSubfieldOfEndo_inv_mem (ρ : E →ₐ[R] E) (x : E)
    (hx : x ∈ fixedSubfieldOfEndo ρ) : x⁻¹ ∈ fixedSubfieldOfEndo ρ := by
      exact (fixedSubfieldOfEndo ρ).inv_mem hx

/-- If `E` is a field, then the subfield `S := {α ∈ E : ρ α = α}` of elements fixed by the
`R`-algebra endomorphism `ρ` is itself a field. -/
public noncomputable instance fixedSubfieldOfEndo.instField (ρ : E →ₐ[R] E) :
    Field (fixedSubfieldOfEndo ρ) :=
  Subfield.toField (fixedSubfieldOfEndo ρ)

end AlgHom

end
