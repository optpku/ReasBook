/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Group.Hom.Instances
public import Mathlib.Algebra.Module.End

/-!
# Remark 13.1.1: fixed-variable scalar maps are additive homomorphisms

For fixed `c : R` the map `α ↦ c • α` is an additive endomorphism of `M`, and for fixed
`α : M` the map `c ↦ c • α` is an additive homomorphism from the additive monoid of `R` to
the additive monoid of `M`. These are the canonical terms `Module.toAddMonoidEnd R M c` and
`AddMonoidHom.flip (smulAddHom R M) α`; the companion declarations below record the two
fixed-variable statements.
-/

/- Remark 13.1.1: both fixed-variable maps are already owned by mathlib as additive
homomorphisms; the apply lemmas identify their pointwise values with `c • α`. -/

#check Module.toAddMonoidEnd
#check Module.toAddMonoidEnd_apply_apply
#check smulAddHom
#check smulAddHom_apply
#check AddMonoidHom.flip
#check AddMonoidHom.flip_apply

/-- Remark 13.1.1 (1): for fixed `c : R`, the map `α ↦ c • α` is the additive endomorphism
`Module.toAddMonoidEnd R M c` of `M`, with pointwise value `c • α`. -/
public theorem toAddMonoidEnd_map_add {R : Type u} {M : Type v} [Semiring R]
    [AddCommMonoid M] [Module R M] (c : R) (α β : M) :
    Module.toAddMonoidEnd R M c (α + β) = c • α + c • β := sorry

/-- Remark 13.1.1 (2): for fixed `α : M`, the map `c ↦ c • α` is the additive homomorphism
`AddMonoidHom.flip (smulAddHom R M) α` from the additive monoid of `R` to the additive monoid
of `M`, with pointwise value `c • α`. -/
public theorem flip_smulAddHom_add {R : Type u} {M : Type v} [Semiring R]
    [AddCommMonoid M] [Module R M] (α : M) (c d : R) :
    AddMonoidHom.flip (smulAddHom R M) α (c + d) = c • α + d • α := sorry
