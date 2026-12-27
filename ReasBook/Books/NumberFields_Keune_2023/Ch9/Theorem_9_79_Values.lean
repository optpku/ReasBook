/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch9.Theorem_9_79_Inertia

@[expose] public noncomputable section
open scoped NumberField Pointwise
open IsCyclotomicExtension.Rat
namespace NFChars
set_option backward.isDefEq.respectTransparency false

variable (N : ℕ) [NeZero N] (L : Type*) [Field L] [NumberField L] [IsAbelianGalois ℚ L]
    [IsCyclotomicExtension {N} ℚ L] (p : ℕ) [hp : Fact p.Prime]
    (Q : Ideal (𝓞 L)) [Q.IsMaximal] [Q.LiesOver (Ideal.span {(p : ℤ)})]

set_option maxHeartbeats 1400000 in
lemma inertia_values (χ : DirichletCharacter ℂ N) :
    χ ∈ intermediateFieldEquivSubgroupChar N L ℂ (IntermediateField.fixedField
      (Q.inertia Gal(L/ℚ))) ↔ χ.primitiveCharacter (p : ZMod χ.conductor) ≠ 0 := by
  obtain ⟨k,m,hm,hN⟩ := Nat.exists_eq_pow_mul_and_not_dvd (NeZero.ne N) p hp.out.ne_one
  have hd : m ∣ N := hN.symm ▸ dvd_mul_left m (p^k)
  letI : NeZero m := ⟨fun h => (NeZero.ne N) (Nat.eq_zero_of_zero_dvd (h ▸ hd))⟩
  obtain ⟨z,hz⟩ := NFQuad.get_root N L m (NeZero.pos m) hd
  let F := IntermediateField.adjoin ℚ ({z} : Set L)
  letI : IsCyclotomicExtension {m} ℚ F :=
    (IntermediateField.isCyclotomicExtension_singleton_iff_eq_adjoin m ℚ L F hz).mpr rfl
  letI : IsAbelianGalois ℚ F := IsAbelianGalois.of_algHom F.val
  rw [inertia_field N L p Q k m hN hm F, IsGalois.fixedField_fixingSubgroup,
    mem_intermediateFieldEquivSubgroupChar_iff_conductor_dvd N L ℂ F hd,
    MulChar.apply_ne_zero_iff, ZMod.isUnit_iff_coprime]
  constructor
  · exact fun h => (hp.out.coprime_iff_not_dvd.mpr hm).of_dvd_right h
  · intro h
    exact (h.symm.pow_right k).dvd_of_dvd_mul_left (hN ▸ χ.conductor_dvd_level)

set_option maxHeartbeats 1400000 in
lemma frobenius_values (χ : DirichletCharacter ℂ N) (hc : p.Coprime χ.conductor) :
    MulAction.stabilizer Gal(L/ℚ) Q ≤ (χ.toUnitHom.comp (galEquivZMod N L).toMonoidHom).ker ↔
      χ.primitiveCharacter (p : ZMod χ.conductor) = 1 := by
  letI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  obtain ⟨z,hz⟩ := NFQuad.get_root N L χ.conductor (NeZero.pos _) χ.conductor_dvd_level
  let F := IntermediateField.adjoin ℚ ({z} : Set L)
  letI : IsCyclotomicExtension {χ.conductor} ℚ F :=
    (IntermediateField.isCyclotomicExtension_singleton_iff_eq_adjoin χ.conductor ℚ L F hz).mpr rfl
  letI : IsAbelianGalois ℚ F := IsAbelianGalois.of_algHom F.val
  haveI hq : (Q.under (𝓞 F)).LiesOver (Ideal.span {(p:ℤ)}) := by
    constructor
    rw [Ideal.under_under, ← Q.over_def (Ideal.span {(p:ℤ)})]
  let r : Gal(L/ℚ) →* Gal(F/ℚ) := AlgEquiv.restrictNormalHom F
  let g := (galEquivZMod χ.conductor F).toMonoidHom
  have e : (χ.toUnitHom.comp (galEquivZMod N L).toMonoidHom).ker =
      (χ.primitiveCharacter.toUnitHom.ker.comap g).comap r := by
    have he := congrArg MulChar.toUnitHom χ.changeLevel_primitiveCharacter
    rw [DirichletCharacter.changeLevel_toUnitHom] at he
    ext σ
    change χ.toUnitHom (galEquivZMod N L σ) = 1 ↔
      χ.primitiveCharacter.toUnitHom (galEquivZMod χ.conductor F (σ.restrictNormal F)) = 1
    rw [galEquivZMod_restrictNormal_apply N L F χ.conductor_dvd_level, ← he]
    rfl
  rw [e, ← Subgroup.map_le_iff_le_comap, ← Subgroup.map_le_iff_le_comap]
  have eg : ((MulAction.stabilizer Gal(L/ℚ) Q).map r).map g =
      Subgroup.zpowers (ZMod.unitOfCoprime p hc) := by
    unfold r
    rw [restrict_Z]
    exact galEquivZMod_stabilizer χ.conductor F p (Q.under (𝓞 F)) hc
  rw [eg, Subgroup.zpowers_le, MonoidHom.mem_ker, Units.ext_iff,
    MulChar.coe_toUnitHom, Units.val_one, ZMod.coe_unitOfCoprime]

set_option maxHeartbeats 1400000 in
lemma decomposition_values (χ : DirichletCharacter ℂ N) :
    χ ∈ intermediateFieldEquivSubgroupChar N L ℂ (IntermediateField.fixedField
      (MulAction.stabilizer Gal(L/ℚ) Q)) ↔ χ.primitiveCharacter (p : ZMod χ.conductor) = 1 := by
  rw [fixed_char]
  have hi := inertia_values N L p Q χ
  rw [fixed_char, MulChar.apply_ne_zero_iff, ZMod.isUnit_iff_coprime] at hi
  constructor
  · intro h
    exact (frobenius_values N L p Q χ (hi.mp (le_trans (Ideal.inertia_le_stabilizer Q) h))).mp h
  · intro h
    have hh : χ.primitiveCharacter (p : ZMod χ.conductor) ≠ 0 := by rw [h]; exact one_ne_zero
    rw [MulChar.apply_ne_zero_iff, ZMod.isUnit_iff_coprime] at hh
    exact (frobenius_values N L p Q χ hh).mpr h
end NFChars
