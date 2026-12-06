/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch6.Definition_6_4_2_ImageKernel

/-!
# Definition 6.4.2: image and kernel of a group homomorphism of abelian groups

Shoup, Definition 6.4.2 (§6.4 Group homomorphisms and isomorphisms). For a group homomorphism
`ρ : G →+ G'` of abelian groups:

* the *image* is the set `Im ρ = ρ(G) = {ρ a : a ∈ G}`;
* the *kernel* is the set `Ker ρ = ρ⁻¹({0_G'}) = {a ∈ G : ρ a = 0_G'}`.

Translation. The image is the canonical bundled additive subgroup `ρ.range : AddSubgroup G'`
and the kernel is `ρ.ker : AddSubgroup G`. The set-level descriptions are
`(ρ.range : Set G') = Set.range ρ` and `(ρ.ker : Set G) = ⇑ρ ⁻¹' {0}`, and the source notation
`Im ρ`/`Ker ρ` is scoped notation for these subgroups (see `Ch6.Definition_6_4_2_ImageKernel`).
-/

public section

open scoped Ch6

universe u v

/- Definition 6.4.2: for a homomorphism `ρ : G →+ G'` of abelian groups, `Im ρ` is the
additive subgroup `ρ.range : AddSubgroup G'` with underlying set `{ρ a : a ∈ G}`, and `Ker ρ` is
the additive subgroup `ρ.ker : AddSubgroup G` with underlying set `{a ∈ G : ρ a = 0_G'}`. -/
#check ((fun {G : Type u} {G' : Type v} [AddCommGroup G] [AddCommGroup G'] (ρ : G →+ G') ↦
  Im ρ) : {G : Type u} → {G' : Type v} → [AddCommGroup G] → [AddCommGroup G'] →
  (G →+ G') → AddSubgroup G')
#check ((fun {G : Type u} {G' : Type v} [AddCommGroup G] [AddCommGroup G'] (ρ : G →+ G') ↦
  Ker ρ) : {G : Type u} → {G' : Type v} → [AddCommGroup G] → [AddCommGroup G'] →
  (G →+ G') → AddSubgroup G)

/- Definition 6.4.2 (image): as sets, the image is the range of `ρ`, that is,
`Im ρ = {ρ a : a ∈ G}`. -/
#check (Ch6.coe_Im : ∀ {G : Type u} {G' : Type v} [AddCommGroup G] [AddCommGroup G']
  (ρ : G →+ G'), (Im ρ : Set G') = Set.range ρ)

/- Definition 6.4.2 (kernel): as sets, the kernel is the preimage of `{0}` under `ρ`, that is,
`Ker ρ = ρ⁻¹({0_G'}) = {a ∈ G : ρ a = 0_G'}`. -/
#check (Ch6.coe_Ker : ∀ {G : Type u} {G' : Type v} [AddCommGroup G] [AddCommGroup G']
  (ρ : G →+ G'), (Ker ρ : Set G) = ⇑ρ ⁻¹' {0})

end
