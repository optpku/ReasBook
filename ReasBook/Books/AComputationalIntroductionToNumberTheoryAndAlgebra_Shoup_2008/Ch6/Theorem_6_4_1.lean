/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Group.Subgroup.Ker

/-!
# Theorem 6.4.1: surjectivity of a group homomorphism via its image

Shoup, §6.4, bullet following Theorem 6.19 (carried under this item's label `Theorem 6.4.1`):
for a group homomorphism `ρ : G →+ G'` of abelian groups, `ρ` is surjective if and only if its
image `Im ρ` equals the codomain `G'`.

Translation. The source's `Im ρ = {ρ a : a ∈ G}` is the range of `ρ`; the canonical bundled owner
is the additive subgroup `ρ.range : AddSubgroup G'`, whose coercion is the set-level image through
`AddMonoidHom.coe_range` (`(ρ.range : Set G') = Set.range ρ`). The set-level equality `Im ρ = G'`
is therefore `Set.range ρ = Set.univ`, and the subgroup-level equality is `ρ.range = ⊤`. Both
presentations of the biconditional are recorded below; the underlying algebra is mathlib's
`Set.range_eq_univ` and `AddMonoidHom.range_eq_top`.
-/

public section

universe u v

namespace Ch6

/-- Theorem 6.4.1 (1): a group homomorphism `ρ : G →+ G'` of abelian groups is surjective if
and only if its image equals the codomain, `Im ρ = G'`. Reading `Im ρ` as the set-level image
`Set.range ρ` (identified with the bundled subgroup `ρ.range` by `AddMonoidHom.coe_range`), the
conclusion `Im ρ = G'` is `Set.range ρ = Set.univ`. -/
theorem theorem_6_4_1_surjective_iff_range_eq {G : Type u} {G' : Type v}
    [AddCommGroup G] [AddCommGroup G'] (ρ : G →+ G') :
    Function.Surjective ρ ↔ Set.range ρ = Set.univ :=
  by
    exact Set.range_eq_univ.symm

/-- Theorem 6.4.1 (2): subgroup form, a group homomorphism `ρ : G →+ G'` of abelian groups is
surjective if and only if its image subgroup equals the whole codomain, `ρ.range = ⊤`. This is the
bundled-subgroup presentation of the source's `Im ρ = G'`, where the image is
`ρ.range : AddSubgroup G'` with `(ρ.range : Set G') = Set.range ρ` (`AddMonoidHom.coe_range`). -/
theorem theorem_6_4_1_range_eq_top_iff {G : Type u} {G' : Type v}
    [AddCommGroup G] [AddCommGroup G'] (ρ : G →+ G') :
    ρ.range = ⊤ ↔ Function.Surjective ρ :=
  by
    apply AddMonoidHom.range_eq_top

end Ch6

end

-- Canonical mathlib owners reused by Theorem 6.4.1: the range of an additive homomorphism, the
-- surjectivity ↔ image biconditional at the subgroup level, and its set-level counterpart.
#check @AddMonoidHom.range_eq_top
#check @AddMonoidHom.range_eq_top_of_surjective
#check @AddMonoidHom.coe_range
#check @AddMonoidHom.mem_range
#check @Set.range_eq_univ
#check @Function.Surjective.range_eq
#check @Ch6.theorem_6_4_1_surjective_iff_range_eq
#check @Ch6.theorem_6_4_1_range_eq_top_iff
