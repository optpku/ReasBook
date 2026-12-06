/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch6.Example_6_4_14_CRT
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch6.Definition_6_4_3_Isomorphism
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch6.Exercise_6_4_15_CRT

/-!
# The Chinese remainder isomorphism on `ZMod n`

Reusable foundation for Shoup Example 6.48 (labelled `Example 6.4.14` here): the induced map
`ρ̄ : ZMod n → ∏ i, ZMod (a i)`, its group-isomorphism property, its identification with the
map `θ = ZMod.prodEquivPi` of Theorem 2.8, and the induced isomorphism on units.
-/

public section

open Finset Function

universe u

namespace Ch6

variable {ι : Type u} [Fintype ι]

/-- The explicit induced residue map `ρ̄ : ZMod n →+* ∏ i, ZMod (a i)`,
`[z]_n ↦ ([z]_{a i})_i`, of Example 6.4.14. It is the map of Theorem 6.21 restricted to
`ZMod n`; the source's injectivity-plus-cardinality argument identifies it with `θ`. -/
noncomputable def crtQuotientMap (S : CrtSetup ι) :
    ZMod S.product →+* Π i, ZMod (S.a i) :=
  crtResidueMap S.a

/-- Canonical Chinese remainder ring equivalence `θ` of Theorem 2.8,
`ZMod n ≃+* ∏ i, ZMod (a i)`. -/
noncomputable def crtQuotientEquiv (S : CrtSetup ι) :
    ZMod S.product ≃+* Π i, ZMod (S.a i) :=
  ZMod.prodEquivPi S.a S.coprime

/-- Coordinate law for `ρ̄`: the `i`-th coordinate is the residue of `x` modulo `a i`. -/
theorem crtQuotientMap_apply (S : CrtSetup ι) (x : ZMod S.product) (i : ι) :
    crtQuotientMap S x i = (crtCoordHom S.a i) x :=
  crtResidueMap_apply S.a x i

/-- The map `ρ̄` is a group isomorphism of the underlying additive groups. -/
theorem crtQuotientMap_isGroupIso (S : CrtSetup ι) :
    Ch6.IsGroupIso (crtQuotientMap S).toAddMonoidHom := sorry

/-- `ρ̄` is the same map as `θ` of Theorem 2.8, i.e. as the canonical Chinese remainder ring
equivalence `ZMod.prodEquivPi`. -/
theorem crtQuotientHoms_eq (S : CrtSetup ι) :
    crtQuotientMap S = (ZMod.prodEquivPi S.a S.coprime).toRingHom := sorry

/-- Bridge: `ρ̄` agrees with the canonical ring equivalence `θ` on every element. -/
theorem crtQuotientEquiv_apply (S : CrtSetup ι) (x : ZMod S.product) :
    crtQuotientEquiv S x = crtQuotientMap S x := sorry

/-- Restriction of the Chinese remainder map to units, the multiplicative-group isomorphism
`ℤ_n^* ≃* ∏ i, ℤ_{n i}^*`. -/
noncomputable def crtQuotientUnitEquiv (S : CrtSetup ι) :
    (ZMod S.product)ˣ ≃* (Π i, (ZMod (S.a i))ˣ) :=
  unitsChineseRemainder S.a S.coprime

/-- Unit-component law: the `i`-th coordinate of a unit is its residue reduction modulo `a i`. -/
theorem crtQuotientUnitEquiv_apply (S : CrtSetup ι) (u : (ZMod S.product)ˣ) (i : ι) :
    crtQuotientUnitEquiv S u i =
      Units.map (ZMod.castHom (dvd_prod_of_mem S.a (mem_univ i)) (ZMod (S.a i))) u :=
  unitsChineseRemainder_apply S.a S.coprime u i

end Ch6

end
