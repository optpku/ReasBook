/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch15.Theorem_15_39_Outside
public import NumberFields_Keune_2023.Ch15.Proposition_15_29
public import NumberFields_Keune_2023.Ch15.Remark_15_37

@[expose] public noncomputable section
universe u
open scoped NumberField nonZeroDivisors IsMulCommutative
open IsDedekindDomain
namespace NumberField.NFExist
open Modulus
set_option backward.isDefEq.respectTransparency false
variable {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L]
    {S : Set (HeightOneSpectrum (𝓞 K))} {n : ℕ}

open NFHasse NFSKummer

set_option maxHeartbeats 2000000 in
open scoped Classical in
lemma project (s : Finset (HeightOneSpectrum (𝓞 K))) (m : Modulus K) (n : ℕ)
    (hs : ∀ p, 0 < m.finiteExponent p ↔ p ∈ s)
    (hpr : ∀ I, ∃ a, outside s I = divisor s a) :
    ∃ f : Kˣ →* PowQ n m.RayClassGroup, Function.Surjective f ∧
      nthPowerOneMod n m ⊔ Set.unit (s : Set (HeightOneSpectrum (𝓞 K))) K ≤ f.ker := by
  let d := (divisor s).codRestrict m.coprimeSubgroup (by
    intro a p hp
    change FractionalIdeal.count K p (outside s (toPrincipalIdeal (𝓞 K) K a)) = 0
    rw [outside_count,if_neg (not_not.mpr ((hs p).mp hp))])
  have hd : Function.Surjective d := by
    intro J
    obtain ⟨a,ha⟩ := hpr J.val
    rw [outside_fixed s J.val (fun p hp => J.property p ((hs p).mpr hp))] at ha
    exact ⟨a,Subtype.ext ha.symm⟩
  let g := (RayClassGroup.mk m).comp d
  let Q := QuotientGroup.mk' (powMonoidHom n : m.RayClassGroup →* m.RayClassGroup).range
  refine ⟨Q.comp g,(QuotientGroup.mk'_surjective _).comp
    ((RayClassGroup.mk_surjective m).comp hd),sup_le (sup_le ?_ ?_) ?_⟩
  · rintro _ ⟨a,_,rfl⟩
    change Q (g (a ^ n)) = 1
    rw [map_pow]
    exact (QuotientGroup.eq_one_iff _).mpr ⟨g a,rfl⟩
  · intro a ha
    have h : g a = 1 := by
      apply (QuotientGroup.eq_one_iff (d a)).mpr
      have h0 := oneModSubgroup_le_primeToSubgroup m ha
      exact ⟨a,ha,(outside_fixed s (toPrincipalIdeal (𝓞 K) K a)
        (fun p hp => h0 p ((hs p).mpr hp))).symm⟩
    change Q (g a) = 1
    rw [h,map_one]
  · rw [sunit_eq]
    intro a ha
    have h : d a = 1 := Subtype.ext ha
    change Q (RayClassGroup.mk m (d a)) = 1
    rw [h,map_one,map_one]

set_option maxHeartbeats 2000000 in
lemma unit_index (hn : 0 < n) (hζ : (primitiveRoots n K).Nonempty) (hS : S.Finite)
    (m : Modulus K) (hm : Nat.card (nthPowerOneModQuotient n m) =
      n ^ (2 * (S.ncard + Fintype.card (InfinitePlace K))))
    (hsep : Set.unit S K ⊓ nthPowerOneMod n m ≤ (powMonoidHom n : Kˣ →* Kˣ).range) :
    (nthPowerOneMod n m ⊔ Set.unit S K).index = n ^ (S.ncard + Fintype.card (InfinitePlace K)) := by
  let A := nthPowerOneMod n m
  let U := Set.unit S K
  have hr : A.subgroupOf U = (powMonoidHom n : U →* U).range := by
    apply Subgroup.map_subtype_inj.mp
    rw [Subgroup.subgroupOf_map_subtype,inf_comm,← sUnit_inf_pow_range_eq]
    apply le_antisymm (le_inf inf_le_left hsep)
    apply inf_le_inf_left
    rintro _ ⟨a,rfl⟩
    exact (show Modulus.nthPowerSubgroup n ≤ A from le_sup_left) ⟨a,Subgroup.mem_top _,rfl⟩
  have he := Subgroup.relIndex_mul_index (show A ≤ A ⊔ U from le_sup_left)
  rw [Subgroup.relIndex_sup_left,Subgroup.relIndex,hr,Subgroup.index,
    sUnitModNthPowers_card n hn S hS hζ] at he
  change A.index = _ at hm
  rw [two_mul,pow_add] at hm
  rw [hm] at he
  exact Nat.eq_of_mul_eq_mul_left (pow_pos hn _) he

set_option maxHeartbeats 2000000 in
lemma ray_bound_pow (hn : 0 < n) (hζ : (primitiveRoots n K).Nonempty) (hS : S.Finite)
    (hpr : ∀ I, ∃ a, NFHasse.outside hS.toFinset I = NFHasse.divisor hS.toFinset a) (m : Modulus K)
    (hs : ∀ p, 0 < m.finiteExponent p ↔ p ∈ S)
    (hm : Nat.card (nthPowerOneModQuotient n m) =
      n ^ (2 * (S.ncard + Fintype.card (InfinitePlace K))))
    (hsep : Set.unit S K ⊓ nthPowerOneMod n m ≤ (powMonoidHom n : Kˣ →* Kˣ).range) :
    Nat.card (PowQ n m.RayClassGroup) ≤ n ^ (S.ncard + Fintype.card (InfinitePlace K)) := by
  obtain ⟨f,hf,hker⟩ := project hS.toFinset m n
    (fun p => (hs p).trans hS.mem_toFinset.symm) hpr
  rw [hS.coe_toFinset] at hker
  have hd := Subgroup.index_dvd_of_le hker
  rw [unit_index hn hζ hS m hm hsep,Subgroup.index_ker,MonoidHom.range_eq_top_of_surjective f hf,
    Nat.card_congr Subgroup.topEquiv.toEquiv] at hd
  exact Nat.le_of_dvd (pow_pos hn _) hd

end NumberField.NFExist
