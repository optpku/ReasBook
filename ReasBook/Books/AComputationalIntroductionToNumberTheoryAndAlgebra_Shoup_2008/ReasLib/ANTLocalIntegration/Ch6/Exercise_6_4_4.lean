/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Group.Subgroup.Ker

/-!
# Exercise 6.4.4: restriction of a group homomorphism and its kernel

Shoup, §6.4 (Group homomorphisms and isomorphisms): let `ρ : G →* G′` be a group homomorphism,
`H ≤ G` a subgroup, and `τ : H →* G′` the restriction of `ρ` to `H`. Then `τ` is a group
homomorphism and `Ker τ = Ker ρ ∩ H`.

Formalized at the mathlib layer: the restriction is the canonical bundled hom
`MonoidHom.restrict ρ H : H →* G′`, with `MonoidHom.restrict_apply` recovering `τ x = ρ x`. The
kernel identity is stated with the canonical `Subgroup.subgroupOf` presentation of the intersection,
`(ρ.ker ⊓ H).subgroupOf H = (ρ.restrict H).ker`, where `Subgroup.inf_subgroupOf_right` and
`Subgroup.mem_subgroupOf` recover the source's literal `Ker ρ ∩ H` reading.
-/

public section

universe u

namespace Ch6

/-- Exercise 6.4.4 (1): for a group homomorphism `ρ : G →* G′` and a subgroup `H ≤ G`, the kernel
of the restricted homomorphism `ρ.restrict H : H →* G′` is `Ker ρ ∩ H`, here presented as the
`subgroupOf H` view of the intersection `ρ.ker ⊓ H`. This is the source's `Ker τ = Ker ρ ∩ H` for
`τ` the restriction of `ρ` to `H`. -/
theorem exercise_6_4_4 {G : Type u} {N : Type u} [Group G] [Group N]
    (ρ : G →* N) (H : Subgroup G) :
    (ρ.restrict H).ker = (ρ.ker ⊓ H).subgroupOf H :=
  sorry

/-- Exercise 6.4.4 (2): for a group homomorphism `ρ : G →* G′` and a subgroup
`H ≤ G`, the restriction of `ρ` to `H` is a group homomorphism `H →* G′` (witnessed by the bundled
`ρ.restrict H`) whose underlying map agrees with `ρ`. This records the source's "`τ` is a group
homomorphism". -/
theorem exercise_6_4_4_hom {G : Type u} {N : Type u} [Group G] [Group N]
    (ρ : G →* N) (H : Subgroup G) :
    ∃ τ : H →* N, ∀ x : H, τ x = ρ x :=
  sorry

/-- Exercise 6.4.4 (3): an element `x : H` lies in the kernel of the
restriction `ρ.restrict H` exactly when `x ∈ Ker ρ` and `x ∈ H`, i.e. when `ρ x = 1` and `x ∈ H`.
This exposes the source's `Ker τ = Ker ρ ∩ H` as a predicate on the subgroup `H`. -/
theorem exercise_6_4_4_mem {G : Type u} {N : Type u} [Group G] [Group N]
    (ρ : G →* N) (H : Subgroup G) (x : H) :
    x ∈ (ρ.restrict H).ker ↔ (x : G) ∈ ρ.ker ∧ (x : G) ∈ H :=
  sorry

end Ch6

end

-- Canonical mathlib owners for Exercise 6.4.4: the restriction of a homomorphism to a subgroup, its
-- kernel, and the `subgroupOf` presentation of `Ker ρ ∩ H`.
#check @MonoidHom.restrict
#check @MonoidHom.restrict_apply
#check @MonoidHom.ker
#check @MonoidHom.ker_restrict
#check @Subgroup.subgroupOf
#check @Subgroup.mem_subgroupOf
#check @Subgroup.inf_subgroupOf_right
#check Ch6.exercise_6_4_4
#check Ch6.exercise_6_4_4_hom
#check Ch6.exercise_6_4_4_mem
