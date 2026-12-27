/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch16.Theorem_16_47_Evaluate
public import NumberFields_Keune_2023.Ch16.Theorem_16_47_Bilinear
public import NumberFields_Keune_2023.Ch16.Definition_16_44
public import NumberFields_Keune_2023.Ch16.Theorem_16_25
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
public import Mathlib.RingTheory.RootsOfUnity.Basic

/-! # Theorem 16.34 · Keune, *Number Fields* -/

@[expose] public section

open scoped WithZero

universe u

namespace LocalField

set_option backward.isDefEq.respectTransparency false

/-- A map on roots of unity is residue reduction when it is obtained by regarding each
root of unity as a unit of the valuation ring and then applying its residue-unit map. -/
def IsRootsOfUnityReduction {F : Type u} [Field F] (v : Valuation F ℤᵐ⁰) (n : ℕ)
    (ρ : rootsOfUnity n F → (IsLocalRing.ResidueField v.valuationSubring)ˣ) : Prop :=
  ∀ ξ : rootsOfUnity n F, ∃ u : v.valuationSubring.unitGroup,
    (u : Fˣ) = (ξ : Fˣ) ∧ ρ ξ = v.valuationSubring.unitGroupToResidueFieldUnits u

noncomputable def tameSymbolOfAdditiveOrder {F : Type u} [Field F]
    (v : Valuation F ℤᵐ⁰) (a b : Fˣ) : (IsLocalRing.ResidueField v.valuationSubring)ˣ :=
  Valuation.tameSymbol v a b

set_option maxHeartbeats 1600000 in

theorem reduce_hilbertSymbol_eq_tameSymbol
    (F E : Type u) [Field F] [Field E] [Algebra F E]
    [FiniteDimensional F E] [IsAbelianGalois F E]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (ψ : (T : Type u) → [Field T] → [Algebra F T] → [FiniteDimensional F T] →
      [IsAbelianGalois F T] → Fˣ →* Gal(T/F))
    (hψ : IsArtinFamily F ψ)
    (v : Valuation F ℤᵐ⁰) [v.Compatible] (hv : Function.Surjective v)
    [Finite (IsLocalRing.ResidueField v.valuationSubring)]
    (q : ℕ) (hq : q = Nat.card (IsLocalRing.ResidueField v.valuationSubring))
    (ρ : rootsOfUnity (q - 1) F ≃* (IsLocalRing.ResidueField v.valuationSubring)ˣ)
    (hρ : IsRootsOfUnityReduction v (q - 1) ρ)
    (a b : Fˣ) (r : E) (hr : r ^ (q - 1) = algebraMap F E (b : F))
    (hgen : IntermediateField.adjoin F ({r} : Set E) = ⊤)
    (s : rootsOfUnity (q - 1) F)
    (hs : algebraMap F E ((s : Fˣ) : F) = ψ E a r / r) :
    ρ s = tameSymbolOfAdditiveOrder v a b := by
  have hc : Nat.card (IsLocalRing.ResidueField v.valuationSubring)ˣ = q - 1 := by
    rw [Nat.card_units,hq]
  have hn : 0 < q-1 := by rw [← hc]; exact Nat.card_pos
  letI : NeZero (q-1) := ⟨hn.ne'⟩
  have hk : Nat.card (rootsOfUnity (q-1) F) = q-1 :=
    (Nat.card_congr ρ.toEquiv).trans hc
  obtain ⟨ζ,hζ⟩ := card_rootsOfUnity_eq_iff_exists_isPrimitiveRoot.mp hk
  have hp : (primitiveRoots (q-1) F).Nonempty := ⟨ζ, (mem_primitiveRoots hn).mpr hζ⟩
  obtain ⟨T,hT⟩ := NFTame.steinberg_pairing hψ hn hp
  have he : s = T.toFun a b :=
    rootsOfUnity.coe_injective ((algebraMap F E).injective
      (hs.trans (hT E a b r hr hgen).symm))
  obtain ⟨π,hπ⟩ := NFArtin.uniformizer F
  have hA := (Valuation.isEquiv_iff_valuationSubring _ _).mp
    (ValuativeRel.isEquiv v (ValuativeRel.valuation F))
  obtain ⟨hu,hp'⟩ := NFTame.evaluate_units hψ hn hp v.valuationSubring hA
    (by omega) ρ hρ T hT π hπ
  rw [he]
  exact NFTame.tame_of_units v (T.map ρ.toMonoidHom) π
    (NFTame.uniformizer_value v hv π hπ) hu hp' a b

end LocalField
