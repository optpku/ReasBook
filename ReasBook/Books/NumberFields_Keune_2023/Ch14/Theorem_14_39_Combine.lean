/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch14.Theorem_14_39_Forward
public import NumberFields_Keune_2023.Ch14.Proposition_14_10
public import NumberFields_Keune_2023.Ch14.Lemma_14_14

@[expose] public noncomputable section
universe u
open scoped NumberField
open IsDedekindDomain CategoryTheory CategoryTheory.Limits
namespace NumberField.NFHasse
open Modulus InfinitePlace
set_option backward.isDefEq.respectTransparency false
variable {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]

set_option maxHeartbeats 1400000 in
lemma comparison (m n : Modulus K) (h : Disjoint m n) :
    Function.Bijective ((artinUnitMapOfLe (L := L) (le_mul_right m n)).prod
      (artinUnitMapOfLe (le_mul_left m n))) := by
  let F := artinUnitSystem K L
  let f : F.component (m*n) ⟶ AddCommGrpCat.of (F.component m × F.component n) :=
    AddCommGrpCat.ofHom ((ArithmeticProjectiveSystem.mapDvd F (le_mul_right m n)).hom.prod
      (ArithmeticProjectiveSystem.mapDvd F (le_mul_left m n)).hom)
  let b := AddCommGrpCat.biprodIsoProd (F.component m) (F.component n)
  have he : f ≫ b.inv = biprod.lift
      (ArithmeticProjectiveSystem.mapDvd F (le_mul_right m n))
      (ArithmeticProjectiveSystem.mapDvd F (le_mul_left m n)) := by
    apply biprod.hom_ext
    · change f ≫ (AddCommGrpCat.biprodIsoProd (F.component m) (F.component n)).inv ≫ biprod.fst = _
      rw [AddCommGrpCat.biprodIsoProd_inv_comp_fst, biprod.lift_fst]
      rfl
    · change f ≫ (AddCommGrpCat.biprodIsoProd (F.component m) (F.component n)).inv ≫ biprod.snd = _
      rw [AddCommGrpCat.biprodIsoProd_inv_comp_snd, biprod.lift_snd]
      rfl
  haveI hi : IsIso (f ≫ b.inv) := he.symm ▸ isMultiplicative_artinUnitSystem K L h
  haveI hh : IsIso f := by
    have h' : IsIso ((f ≫ b.inv) ≫ b.hom) := inferInstance
    simpa using h'
  exact (ConcreteCategory.isIso_iff_bijective f).mp hh

lemma join (m n : Modulus K) (h : Disjoint m n) {a : Kˣ}
    (hm : a ∈ normUnitsOneModSubgroup m L) (hn : a ∈ normUnitsOneModSubgroup n L) :
    a ∈ normUnitsOneModSubgroup (m ⊔ n) L := by
  rw [sup_eq_mul_of_disjoint h]
  apply (QuotientGroup.eq_one_iff _).mp
  apply (comparison (L := L) m n h).1
  rw [map_one]
  exact Prod.ext ((QuotientGroup.eq_one_iff (N := normUnitsOneModSubgroup m L) _).mpr hm)
    ((QuotientGroup.eq_one_iff (N := normUnitsOneModSubgroup n L) _).mpr hn)

def arch (v : InfinitePlace K) : Modulus K := ⟨⊤,top_ne_bot,{v}⟩

set_option maxHeartbeats 1400000 in
lemma arch_eq (v : InfinitePlace K) : (arch v).oneModSubgroup = oneUnitsInK v := by
  ext x
  rw [mem_oneUnitsInK_iff]
  constructor
  · intro hx hv
    change 0 < Completion.extensionEmbeddingOfIsReal hv
      (↑((WithAbs.equiv v.1).symm (x : K)) : v.Completion)
    rw [Completion.extensionEmbeddingOfIsReal_coe, (WithAbs.equiv v.1).apply_symm_apply]
    exact hx.2 v (Set.mem_singleton v) hv
  intro hx
  constructor
  · intro p hp
    have h : (⊤ : Ideal (𝓞 K)) ≤ p.asIdeal :=
      Ideal.dvd_iff_le.mp ((finiteExponent_pos_iff_dvd _ _).mp hp)
    exact (p.isPrime.ne_top (top_unique h)).elim
  · intro w hw hw'
    change w = v at hw
    subst w
    have he := hx hw'
    change 0 < Completion.extensionEmbeddingOfIsReal hw'
      (↑((WithAbs.equiv v.1).symm (x : K)) : v.Completion) at he
    rwa [Completion.extensionEmbeddingOfIsReal_coe, (WithAbs.equiv v.1).apply_symm_apply] at he

variable [FiniteDimensional K L] [IsGalois K L]
set_option maxHeartbeats 1400000 in
lemma arch_mem {a : Kˣ} (ha : IsLocalNormEverywhere K L a) (v : InfinitePlace K) :
    a ∈ normUnitsOneModSubgroup (arch v) L := by
  unfold normUnitsOneModSubgroup
  rw [arch_eq]
  obtain ⟨w,rfl⟩ := InfinitePlace.comap_surjective (K := L) v
  let u := w.comap (algebraMap K L)
  letI : w.1.LiesOver u.1 := ⟨rfl⟩
  change a ∈ normUnitsOneUnitsSubgroup K L u
  apply (QuotientGroup.eq_one_iff _).mp
  apply injective_normQuotientMap K L u w
  rw [map_one,normQuotientMap_mk]
  exact (QuotientGroup.eq_one_iff _).mpr (ha.2 u w)

end NumberField.NFHasse
