/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch6.Example_6_4_14_Quotient

/-!
# Example 6.4.14: the Chinese remainder theorem via group homomorphisms

Shoup, Example 6.48 (§6.4): for a pairwise relatively prime family of positive integers
`n i` with `n = ∏ i, n i`, the residue map `ρ : ℤ → ∏ i, ZMod (n i)`,
`a ↦ ([a]_{n i})_i`, is a group homomorphism with kernel `nℤ`; the induced map
`ρ̄ : ZMod n → ∏ i, ZMod (n i)` is a group isomorphism, which is the same map as `θ` of
Theorem 2.8. Restricting to units gives `ℤ_n^* ≃* ∏ i, ℤ_{n i}^*`.

The reusable map data and bridges live in the foundation modules `Ch6.Example_6_4_14_CRT`
and `Ch6.Example_6_4_14_Quotient`, imported here; this file records the source's clauses.
-/

public section

open Finset Function

universe u

namespace Ch6

variable {ι : Type u} [Fintype ι]

/-- Example 6.4.14 (1): the source's map `ρ : ℤ → ∏ i, ZMod (a i)` is a homomorphism of the
underlying abelian groups. -/
theorem crtIntResidueMap_add {ι : Type u} (a : ι → ℕ) (z w : ℤ) :
    crtIntResidueMap a (z + w) = crtIntResidueMap a z + crtIntResidueMap a w :=
  map_add _ z w

/-- Example 6.4.14 (2): for positive pairwise relatively prime moduli with product
`n = ∏ i, a i`, the kernel of `ρ` is `nℤ`. -/
theorem crtResidueMap_ker_eq_nInt (S : CrtSetup ι) :
    (crtIntResidueMap S.a).ker = AddSubgroup.closure {((S.product : ℕ) : ℤ)} :=
  crtIntResidueMap_ker S

/-- Example 6.4.14 (3): the induced map `ρ̄ : ZMod n → ∏ i, ZMod (a i)` sends `[a]_n` to the
tuple `([a]_{a i})_i` of residues, i.e. its `i`-th coordinate is the reduction modulo `a i`. -/
theorem crtQuotientMap_coord (S : CrtSetup ι) (x : ZMod S.product) (i : ι) :
    crtQuotientMap S x i = (crtCoordHom S.a i) x :=
  crtQuotientMap_apply S x i

/-- Example 6.4.14 (4): the induced map `ρ̄` is a group isomorphism
`ℤ_n ≅ ℤ_{a 1} × ⋯ × ℤ_{a k}`. -/
theorem crtResidueMap_isGroupIso (S : CrtSetup ι) :
    Ch6.IsGroupIso (crtQuotientMap S).toAddMonoidHom :=
  crtQuotientMap_isGroupIso S

/-- Example 6.4.14 (5): the map `ρ̄` is the same as the map `θ` of Theorem 2.8, i.e. the
canonical Chinese remainder ring equivalence `ZMod.prodEquivPi`. -/
theorem crtResidueMap_eq_theta (S : CrtSetup ι) :
    crtQuotientMap S = (ZMod.prodEquivPi S.a S.coprime).toRingHom :=
  crtQuotientHoms_eq S

/-- Example 6.4.14 (6): restricting the Chinese remainder map to units yields the isomorphism
of multiplicative groups `ℤ_n^* ≃* ℤ_{a 1}^* × ⋯ × ℤ_{a k}^*`. -/
noncomputable def crtUnitsEquiv (S : CrtSetup ι) :
    (ZMod S.product)ˣ ≃* (Π i, (ZMod (S.a i))ˣ) :=
  crtQuotientUnitEquiv S

/-- Example 6.4.14 (7): the `i`-th component of the unit isomorphism is the residue reduction
modulo `a i` of the unit. -/
theorem crtUnitsEquiv_apply (S : CrtSetup ι) (u : (ZMod S.product)ˣ) (i : ι) :
    crtUnitsEquiv S u i =
      Units.map (ZMod.castHom (dvd_prod_of_mem S.a (mem_univ i)) (ZMod (S.a i))) u :=
  crtQuotientUnitEquiv_apply S u i

end Ch6

end
