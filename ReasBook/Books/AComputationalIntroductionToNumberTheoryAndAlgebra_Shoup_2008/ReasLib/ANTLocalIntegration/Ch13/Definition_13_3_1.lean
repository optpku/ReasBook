/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch13.Theorem_13_3_4_Symm
public import Mathlib.Algebra.Module.LinearMap.Defs

/-!
# `R`-module homomorphisms (Definition 13.3.1)

Shoup, Definition 13.3.1 (section 13.3): for modules `M` and `M'` over a ring `R`, an `R`-module
homomorphism from `M` to `M'` is a function `ρ : M → M'` such that (i) `ρ` is a group homomorphism
from `M` to `M'`, and (ii) `ρ (c • α) = c • ρ α` for all `c : R` and `α : M`. Such a `ρ` is also
called an `R`-linear map; equivalently `ρ (α + β) = ρ α + ρ β` and `ρ (c • α) = c • ρ α`.

The notion is mathlib's canonical predicate `IsLinearMap R ρ` (fields `map_add`, `map_smul`) for the
"whether" surface, and the bundled owner `LinearMap (RingHom.id R) M M'` (notation `M →ₗ[R] M'`)
for producers, composition, and storage. This file re-exposes the unbundled predicate as the
labelled source-facing entry `moduleHomDef`, together with the source's expanded "if and only if"
form, the two defining laws as atomic projections (clause (i) as the additive law, clause (ii) as
the scalar law), and the bridge between the predicate and the bundled owner.
-/

public section

universe u v w

variable {R : Type u} {M : Type v} {M' : Type w} [Semiring R] [AddCommMonoid M] [AddCommMonoid M']
  [Module R M] [Module R M']

/-- Definition 13.3.1. For `R`-modules `M` and `M'`, a function `ρ : M → M'` is an `R`-module
homomorphism (equivalently an `R`-linear map) when it is additive and commutes with scalar
multiplication, i.e. when `IsLinearMap R ρ` holds. This re-exposes mathlib's canonical unbundled
predicate; the bundled form is `LinearMap (RingHom.id R) M M'`, written `M →ₗ[R] M'`. -/
abbrev moduleHomDef (ρ : M → M') : Prop :=
  IsLinearMap R ρ

/-- Definition 13.3.1 (1), expanded form: expanding the definition, a map `ρ : M → M'` is an
`R`-linear map if and only if `ρ (α + β) = ρ α + ρ β` and `ρ (c • α) = c • ρ α` for all `α β : M`
and `c : R`. This is the two-field characterization of `IsLinearMap`. -/
theorem moduleHomDef_iff (ρ : M → M') :
    @moduleHomDef R M M' _ _ _ _ _ ρ ↔
      (∀ α β : M, ρ (α + β) = ρ α + ρ β) ∧ (∀ c : R, ∀ α : M, ρ (c • α) = c • ρ α) :=
  sorry

/-- Definition 13.3.1 (i): an `R`-module homomorphism `ρ : M → M'` is a group homomorphism from
`M` to `M'`, i.e. it preserves addition, `ρ (α + β) = ρ α + ρ β`. -/
theorem moduleHomDef_apply_add {ρ : M → M'}
    (hρ : @moduleHomDef R M M' _ _ _ _ _ ρ) (α β : M) :
    ρ (α + β) = ρ α + ρ β :=
  sorry

/-- Definition 13.3.1 (ii): an `R`-module homomorphism `ρ : M → M'` satisfies
`ρ (c • α) = c • ρ α` for all `c : R` and `α : M`. -/
theorem moduleHomDef_apply_smul {ρ : M → M'}
    (hρ : @moduleHomDef R M M' _ _ _ _ _ ρ) (c : R) (α : M) :
    ρ (c • α) = c • ρ α :=
  sorry

/-- Bridge for Definition 13.3.1: an `R`-module homomorphism `ρ : M → M'` in the unbundled sense is
exactly the underlying function of a bundled `R`-linear map `M →ₗ[R] M'`. This connects the
source-facing predicate to the canonical owner `LinearMap (RingHom.id R) M M'`. -/
theorem isModuleHom_iff_linearMap (ρ : M → M') :
    @moduleHomDef R M M' _ _ _ _ _ ρ ↔ ∃ f : M →ₗ[R] M', ⇑f = ρ :=
  sorry

/-- The bundled `R`-linear map underlying a source-facing `R`-module homomorphism `ρ : M → M'`,
built with underlying function `ρ` itself. -/
def moduleHomDef.toLinearMap {ρ : M → M'}
    (hρ : @moduleHomDef R M M' _ _ _ _ _ ρ) : M →ₗ[R] M' :=
  @IsLinearMap.mk' R M M' _ _ _ _ _ ρ hρ

/-- The bundled map `moduleHomDef.toLinearMap hρ` acts as `ρ`. -/
theorem moduleHomDef.toLinearMap_apply {ρ : M → M'}
    (hρ : @moduleHomDef R M M' _ _ _ _ _ ρ) (α : M) :
    moduleHomDef.toLinearMap hρ α = ρ α :=
  sorry

end
