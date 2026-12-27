/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch15.Remark_15_20
public import NumberFields_Keune_2023.Ch15.Proposition_15_38

@[expose] public noncomputable section
universe u
open scoped NumberField nonZeroDivisors IsMulCommutative
open IsDedekindDomain
namespace NumberField.NFExist
open Modulus
set_option backward.isDefEq.respectTransparency false
variable {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L]
    {S : Set (HeightOneSpectrum (𝓞 K))} {n : ℕ}

open NFSKummer

set_option maxHeartbeats 2000000 in
lemma finite_model (hn : 0 < n) (hζ : (primitiveRoots n K).Nonempty) (hS : S.Finite) :
    FiniteDimensional K (nthRootSUnitsAdjoin n S) := by
  let U := Set.unit S K
  let P := (powMonoidHom n : Kˣ →* Kˣ).range
  have hU : P.subgroupOf U = (powMonoidHom n : U →* U).range := by
    apply Subgroup.map_subtype_inj.mp
    rw [Subgroup.subgroupOf_map_subtype,inf_comm]
    exact sUnit_inf_pow_range_eq n S
  have hfin : Finite (U ⧸ P.subgroupOf U) := by
    rw [hU]
    exact Nat.finite_of_card_ne_zero (by
      rw [sUnitModNthPowers_card n hn S hS hζ]
      exact pow_ne_zero _ hn.ne')
  have hf : Finite (↥(U ⊔ P) ⧸ P.subgroupOf (U ⊔ P)) :=
    Finite.of_surjective _ (QuotientGroup.quotientInfEquivProdNormalQuotient U P).surjective
  obtain ⟨e,_,he⟩ := exists_kummerCorrespondence hn.ne' hζ
  let A : {A : Subgroup Kˣ // P ≤ A ∧ Finite (A ⧸ P.subgroupOf A)} :=
    ⟨U ⊔ P,le_sup_right,hf⟩
  let E := (e.symm A).val
  letI : FiniteDimensional K E := (e.symm A).property.1
  have hle : nthRootSUnitsAdjoin n S ≤ E := by
    unfold E
    rw [he]
    apply (nthRootSUnitsAdjoin_le_iff _ _ _).mpr
    rintro x ⟨a,ha⟩
    exact IntermediateField.subset_adjoin K _ ⟨⟨a.val,(show U ≤ U ⊔ P from le_sup_left) a.property⟩,ha⟩
  exact FiniteDimensional.of_injective (IntermediateField.inclusion hle).toLinearMap
    (IntermediateField.inclusion hle).injective

end NumberField.NFExist
