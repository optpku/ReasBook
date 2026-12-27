/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch12.Remark_12_47_Action
public import NumberFields_Keune_2023.Ch12.Remark_12_47_ValueIndex
public import NumberFields_Keune_2023.Ch12.Remark_12_47_Cycles

@[expose] public noncomputable section
universe u v w
namespace NFLocal
set_option backward.isDefEq.respectTransparency false

open scoped Pointwise ValuativeRel WithZero
open ValuativeRel
variable {E : Type u} [Field E] {G : Type} [CommGroup G] [Fintype G] [MulSemiringAction G E]

open IsLocalRing LocalField Rep.FiniteCyclicGroup
variable [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]

set_option maxHeartbeats 1200000 in
include G in
lemma value_order (F : Type v) [Field F] [Algebra F E] [IsGaloisGroup G F E]
    (v : Valuation E ℤᵐ⁰) [v.Compatible] (hv : Function.Surjective v) :
    ((inc F).range.map (degreeVal v)).index = ramificationIdx F E := by
  letI := IsGaloisGroup.finiteDimensional G F E
  letI := IsGaloisGroup.isGalois G F E
  let u := v.comap (algebraMap F E)
  haveI : u.HasExtension v := ⟨Valuation.IsEquiv.refl⟩
  haveI : u.IsNontrivial := by
    obtain ⟨a,ha,ht⟩ := shallow F v hv
    apply Valuation.IsNontrivial_iff_exists_one_lt.mpr
    exact ⟨a⁻¹,by rw [map_inv₀]; exact one_lt_inv_iff₀.mpr ⟨ha.bot_lt,ht⟩⟩
  haveI : v.IsNontrivial := by
    obtain ⟨x,hx⟩ := hv (WithZero.exp 1)
    apply Valuation.IsNontrivial_iff_exists_one_lt.mpr
    exact ⟨x,by rw [hx,← WithZero.exp_zero,WithZero.exp_lt_exp];decide⟩
  let A := u.valuationSubring
  let B := v.valuationSubring
  let D := B.decompositionSubgroup F
  haveI : IsGaloisGroup D A B := local_action F v hv u (G := G)
  haveI : IsFractionRing A F := inferInstanceAs (IsFractionRing u.integer F)
  haveI : IsFractionRing B E := inferInstanceAs (IsFractionRing v.integer E)
  haveI : Module.IsTorsionFree A B :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr (fun x y h => IsFractionRing.injective A F
      ((algebraMap F E).injective (congrArg (fun b : B => (b:E)) h)))
  haveI : Finite (ResidueField B) := by
    unfold B
    rw [(Valuation.isEquiv_iff_valuationSubring _ _).mp
      (ValuativeRel.isEquiv v (ValuativeRel.valuation E))]
    exact inferInstanceAs (Finite (ResidueField (ValuativeRel.valuation E).integer))
  rw [value_index F u v hv,inertia_order F v]
  exact (inertia_degree A B F E D).symm

set_option maxHeartbeats 1200000 in
lemma unit_orders (F : Type v) [Field F] [Algebra F E] [IsGaloisGroup G F E]
    (hO : ∀ g : G,g • (𝒪[E] : Subring E) = 𝒪[E])
    (σ : G) (hσ : ∀ g : G,g ∈ Subgroup.zpowers σ) :
    Nat.card (normHomCompSubUniform (integerUnitsRep hO) σ).homology = ramificationIdx F E ∧
    Nat.card (subCompNormHomUniform (integerUnitsRep hO) σ).homology = ramificationIdx F E := by
  let e := IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt E
  let f : ValueGroupWithZero E →*₀ ℤᵐ⁰ := { e.toMonoidHom with map_zero' := map_zero e }
  let v := Valuation.map f e.strictMono.monotone (valuation E)
  have hv : Function.Surjective v := e.surjective.comp ValuativeRel.valuation_surjective
  haveI : v.Compatible := ⟨fun x y => ((valuation E).vle_iff_le).trans e.strictMono.le_iff_le.symm⟩
  have h₁ := (units_one F hO σ hσ v hv).trans (value_order F v hv (G := G))
  refine ⟨?_,h₁⟩
  have he := small F hO σ hσ
  unfold herbrandQuotient at he
  rw [h₁] at he
  have hn : (Nat.card (normHomCompSubUniform (integerUnitsRep hO) σ).homology : ℚ) ≠ 0 := by
    intro hz
    rw [hz,div_zero] at he
    exact zero_ne_one he
  exact_mod_cast ((div_eq_one_iff_eq hn).mp he).symm

end NFLocal
