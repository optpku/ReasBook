/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch7.Example_7_6_12_Residue
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch6.Example_6_4_14_Quotient

/-!
# Example 7.6.12: the Chinese remainder theorem revisited

Shoup, Example 7.51 (§7.6, labelled `Example 7.6.12` here). For a pairwise relatively prime
family of positive integers `n i` with `n = ∏ i, n i` (the setup `Ch6.CrtSetup`), the residue map
`ρ : ℤ → ∏ i, ZMod (n i)`, `a ↦ ([a]_{n i})_i`, is a ring homomorphism with kernel `nℤ`; the
induced map `ρ̄ : ZMod n → ∏ i, ZMod (n i)` is the ring isomorphism `θ` of Theorem 2.8; and its
restriction to `ℤ_n^*` is the group isomorphism `ℤ_n^* ≃* ∏ i, ℤ_{n i}^*`, whence part (iii) of
Theorem 2.8 follows.

The maps, the kernel computation, the ring equivalence and the unit equivalence are project owners
in `Ch6.Example_6_4_14_CRT`, `Ch6.Example_6_4_14_Quotient` and `Ch6.Exercise_6_4_15_CRT`; the ring
homomorphism `ρ` itself is `Ch7.crtIntRingHom`. The main labeled declaration records the
restriction law of `θ` to units; the remaining clauses are thin helper statements and canonical
reuse checks.
-/

public section

open Finset Function

universe u

namespace Ch7

variable {ι : Type u} [Fintype ι]

/-- Example 7.6.12: the unit isomorphism `ℤ_n^* ≃* ∏ i, ℤ_{n i}^*` IS the restriction of `θ` to
units: forgetting the unit structure on the `Ch6.crtQuotientUnitEquiv S`-image of `u` gives
`θ (u : ZMod n)`. -/
theorem crtQuotientUnitEquiv_map_units (S : Ch6.CrtSetup ι) (u : (ZMod S.product)ˣ) :
    ((fun i ↦ ((Ch6.crtQuotientUnitEquiv S u : Π i, (ZMod (S.a i))ˣ) i : ZMod (S.a i))) :
        Π i, ZMod (S.a i)) =
      ZMod.prodEquivPi S.a S.coprime (u : ZMod S.product) :=
  sorry

/-- Helper: the residue map `ρ = crtIntRingHom S` is surjective, in addition to being a ring
homomorphism, for pairwise coprime positive moduli. -/
theorem crtIntRingHom_surjective (S : Ch6.CrtSetup ι) :
    Function.Surjective (crtIntRingHom S) :=
  sorry

/-- Helper: the value law `ρ̄([a]_n)_i = [a]_{n i}` for the induced map `ρ̄ = Ch6.crtQuotientMap`. -/
theorem crtQuotientMap_coord (S : Ch6.CrtSetup ι) (a : ℤ) (i : ι) :
    Ch6.crtQuotientMap S (a : ZMod S.product) i = (a : ZMod (S.a i)) :=
  sorry

/-- Helper: `ρ̄` is the ring isomorphism `θ` of Theorem 2.8, i.e. the underlying ring
homomorphism of the canonical Chinese remainder equivalence `ZMod.prodEquivPi`. -/
theorem crtQuotientEquiv_eq_theta (S : Ch6.CrtSetup ι) :
    (Ch6.crtQuotientEquiv S).toRingHom =
      (ZMod.prodEquivPi S.a S.coprime).toRingHom :=
  sorry

/-- Helper: the restriction of `θ` to `ℤ_n^*` is a group isomorphism of `ℤ_n^*` with
`∏ i, (ZMod (n i))ˣ`, namely the bijective underlying map of `Ch6.crtQuotientUnitEquiv S`. -/
theorem crtQuotientUnitEquiv_bijective (S : Ch6.CrtSetup ι) :
    Function.Bijective
      (Ch6.crtQuotientUnitEquiv S : (ZMod S.product)ˣ → (Π i, (ZMod (S.a i))ˣ)) :=
  sorry

end Ch7

end

-- Canonical reuse checks: the residue map `ρ`, its kernel, and the induced map `ρ̄`.

namespace CrtCheck

section

open Finset Function

universe u

-- `ρ` is a ring homomorphism whose additive shadow is `Ch6.crtIntResidueMap`, with coordinate
-- law `ρ z i = [z]_{n i}` (owner lemmas of `Ch7.Example_7_6_12_Residue`).
#check @Ch7.crtIntRingHom_toAddMonoidHom
#check @Ch7.crtIntRingHom_apply

-- Kernel `nℤ` of `ρ` in the project's closure form (`Ch7` and `Ch6` owners).
#check @Ch7.crtIntRingHom_ker
#check @Ch6.crtIntResidueMap_ker

-- `ρ̄` is the explicit induced map `Ch6.crtQuotientMap` and hence `θ = ZMod.prodEquivPi`.
#check @Ch6.crtQuotientEquiv_apply
#check @Ch6.crtQuotientHoms_eq

/-- The `i`-th component of the unit isomorphism on `ℤ_n^*` is the residue reduction modulo `n i`,
so the target is `ℤ_{n 1}^* × ⋯ × ℤ_{n k}^*`. -/
example {κ : Type u} [Fintype κ] (S : Ch6.CrtSetup κ) (u : (ZMod S.product)ˣ) (i : κ) :
    (Ch6.crtQuotientUnitEquiv S u : Π i, (ZMod (S.a i))ˣ) i =
      (Units.map (ZMod.castHom (dvd_prod_of_mem S.a (mem_univ i)) (ZMod (S.a i)))) u :=
  Ch6.crtQuotientUnitEquiv_apply S u i

end

end CrtCheck
