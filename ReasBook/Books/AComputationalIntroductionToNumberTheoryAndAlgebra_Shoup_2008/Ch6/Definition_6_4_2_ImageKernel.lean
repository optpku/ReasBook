/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Group.Subgroup.Ker

/-!
# Image and kernel of a homomorphism of abelian groups

Shoup, Definition 6.4.2: for a group homomorphism `ρ : G →+ G'` of abelian groups, the *image*
is the set `ρ(G) = {ρ a : a ∈ G}` and the *kernel* is the set
`ρ⁻¹({0_G'}) = {a ∈ G : ρ a = 0_G'}`, written `Im ρ` and `Ker ρ`.

Translation. Both objects are mathlib's bundled additive subgroups `AddMonoidHom.range ρ` and
`AddMonoidHom.ker ρ`; the source's set descriptions are recovered through the coercion lemmas
`coe_Im` and `coe_Ker`, and the source notation `Im ρ`/`Ker ρ` is provided as scoped notation.
-/

public section

universe u v

namespace Ch6

/-- Source notation `Im ρ` for the image `AddMonoidHom.range ρ : AddSubgroup G'` of the
homomorphism `ρ : G →+ G'`. -/
scoped notation "Im" ρ:65 => AddMonoidHom.range ρ

/-- Source notation `Ker ρ` for the kernel `AddMonoidHom.ker ρ : AddSubgroup G` of the
homomorphism `ρ : G →+ G'`. -/
scoped notation "Ker" ρ:65 => AddMonoidHom.ker ρ

open scoped Ch6

/-- The image `Im ρ` of a homomorphism `ρ : G →+ G'` of abelian groups is, as a set, the range
of `ρ`, i.e. the source set `{ρ a : a ∈ G}`. -/
theorem mem_Im {G : Type u} {G' : Type v} [AddCommGroup G] [AddCommGroup G']
    (ρ : G →+ G') (b : G') : b ∈ Im ρ ↔ ∃ a : G, ρ a = b :=
  sorry

/-- The kernel `Ker ρ` of a homomorphism `ρ : G →+ G'` of abelian groups consists of the
elements mapped to the identity: `a ∈ Ker ρ ↔ ρ a = 0`, matching the source set
`{a ∈ G : ρ a = 0_G'}`. -/
theorem mem_Ker {G : Type u} {G' : Type v} [AddCommGroup G] [AddCommGroup G']
    (ρ : G →+ G') (a : G) : a ∈ Ker ρ ↔ ρ a = 0 :=
  sorry

/-- As a set, the image `Im ρ` is `Set.range ρ = {ρ a : a ∈ G}`, the source description
`ρ(G) = {ρ a : a ∈ G}`. -/
theorem coe_Im {G : Type u} {G' : Type v} [AddCommGroup G] [AddCommGroup G']
    (ρ : G →+ G') : (Im ρ : Set G') = Set.range ρ :=
  sorry

/-- As a set, the kernel `Ker ρ` is the preimage of the singleton `{0}`: this is exactly the
source identity `ρ⁻¹({0_G'}) = {a ∈ G : ρ a = 0_G'}`. -/
theorem coe_Ker {G : Type u} {G' : Type v} [AddCommGroup G] [AddCommGroup G']
    (ρ : G →+ G') : (Ker ρ : Set G) = ⇑ρ ⁻¹' {0} :=
  sorry

/-- The image of `ρ` is the image of the whole group under `ρ`, the subgroup presentation
`Im ρ = (⊤ : AddSubgroup G).map ρ`. -/
theorem Im_eq_map {G : Type u} {G' : Type v} [AddCommGroup G] [AddCommGroup G']
    (ρ : G →+ G') : Im ρ = (⊤ : AddSubgroup G).map ρ :=
  sorry

end Ch6

end
