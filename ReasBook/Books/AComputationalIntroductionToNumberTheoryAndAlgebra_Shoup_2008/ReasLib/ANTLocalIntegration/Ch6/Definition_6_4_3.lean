/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch6.Definition_6_4_3_Isomorphism

/-!
# Definition 6.4.3: group isomorphisms, isomorphy, and automorphisms

See Shoup, *A Computational Introduction to Number Theory and Algebra* (2008), PDF p. 164.




The three clauses are formalized by the predicates and companions in
`Ch6.Definition_6_4_3_Isomorphism`, which reuse the canonical mathlib owners `AddEquiv` (`≃+`),
`AddEquiv.ofBijective`, and `AddAut`:

* clause (1) is `Ch6.IsGroupIso ρ ↔ Function.Bijective ρ`;
* clause (2) is `Ch6.IsIsomorphic G G' ↔ Nonempty (G ≃+ G')`, with the source's "`ρ` exists"
  reading recovered by `Ch6.isIsomorphic_iff`;
* clause (3) is `Ch6.isAutomorphism_iff`, identifying a bijective self-hom with an `AddAut G`.

The canonical `#check` block below records the reused mathlib surface.
-/

public section

universe u v

namespace Ch6

/-- Definition 6.4.3 (1): a group homomorphism `ρ : G →+ G'` is a *group isomorphism* of `G` with
`G'` precisely when `ρ` is bijective. -/
theorem isGroupIso_iff_bijective {G : Type u} {G' : Type v} [AddGroup G] [AddGroup G']
    (ρ : G →+ G') : IsGroupIso ρ ↔ Function.Bijective ρ :=
  isGroupIso_iff ρ

/-- Definition 6.4.3 (2): `G` is *isomorphic* to `G'`, written `G ≅ G'`, when there exists a
bijective group homomorphism `ρ : G →+ G'`; equivalently `Nonempty (G ≃+ G')`. -/
theorem isIsomorphic_iff_exists_bijective {G : Type u} {G' : Type v} [AddGroup G] [AddGroup G'] :
    IsIsomorphic G G' ↔ ∃ ρ : G →+ G', Function.Bijective ρ :=
  sorry

/-- Definition 6.4.3 (3): when `G = G'`, a bijective group homomorphism `ρ : G →+ G` is a *group
automorphism* on `G`, i.e. it is the underlying map of some bundled automorphism
`e : AddAut G` (`G ≃+ G`). -/
theorem isAutomorphism_iff_bijective {G : Type u} [AddGroup G] (ρ : G →+ G) :
    IsGroupIso ρ ↔ ∃ e : AddAut G, ⇑e = ρ :=
  isAutomorphism_iff ρ

end Ch6

-- Canonical mathlib owners reused by Definition 6.4.3: the bundled additive-group isomorphism
-- `≃+`, its bijectivity characterization, the constructor from a bijective hom, the automorphism
-- owner `AddAut`, and the source-facing bridges emitted by the item foundation module.
#check @AddEquiv
#check @AddEquiv.ofBijective
#check @AddEquiv.bijective
#check @AddAut
#check @Ch6.IsGroupIso
#check @Ch6.isGroupIso_iff
#check @Ch6.groupIsoEquivOfBijective
#check @Ch6.IsIsomorphic
#check @Ch6.isIsomorphic_def
#check @Ch6.isIsomorphic_iff
#check @Ch6.isIsomorphic_refl
#check @Ch6.isAutomorphism_iff

end
