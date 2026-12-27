/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch14.Theorem_14_47_Norm
public import NumberFields_Keune_2023.Ch14.Theorem_14_39

@[expose] public noncomputable section
universe u
open scoped NumberField nonZeroDivisors IsMulCommutative Pointwise
open IsDedekindDomain
namespace NumberField.NFReciprocity
open Modulus NFChange ArtinAtModulus
set_option backward.isDefEq.respectTransparency false
variable {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L] [FiniteDimensional K L]

open NFHasse
set_option maxHeartbeats 2000000 in
open scoped Classical in
lemma exact_bound (m : Modulus K) (s : Finset (HeightOneSpectrum (𝓞 K)))
    (hs : ∀ p, 0 < m.finiteExponent p ↔ p ∈ s)
    (hL : ∀ J : (FractionalIdeal (𝓞 L)⁰ L)ˣ, ∃ y : Lˣ,
      outside s (relNorm K L J) = divisor s (Units.map (Algebra.norm K) y)) :
    (m.normUnitsOneModSubgroup L ⊔ (divisor s).ker).index ≤ Nat.card (m.RelativeRayClassGroup L) := by
  let f : Kˣ →* m.coprimeSubgroup := (divisor s).codRestrict _ (by
    intro a p hp
    change FractionalIdeal.count K p (outside s (toPrincipalIdeal (𝓞 K) K a)) = 0
    rw [outside_count,if_neg (not_not.mpr ((hs p).mp hp))])
  have h : (m.relativeRaySubgroup L).comap f ≤ m.normUnitsOneModSubgroup L ⊔ (divisor s).ker := by
    intro a ha
    change f a ∈ m.normSubgroup L ⊔ m.raySubgroup.subgroupOf m.coprimeSubgroup at ha
    obtain ⟨b,hb,c,hc,he⟩ := Subgroup.mem_sup.mp ha
    obtain ⟨J,_,hJ⟩ := hb
    obtain ⟨z,hz,hz'⟩ := hc
    obtain ⟨y,hy⟩ := hL J
    let x := Units.map (Algebra.norm K : L →* K) y
    apply Subgroup.mem_sup.mpr
    refine ⟨x*z,Subgroup.mem_sup.mpr ⟨x,⟨y,rfl⟩,z,hz,rfl⟩,a/(x*z),?_,by rw [mul_comm,div_mul_cancel]⟩
    change divisor s (a/(x*z)) = 1
    rw [map_div,div_eq_one,map_mul,← show outside s (relNorm K L J) = divisor s x from hy,hJ]
    have hb' := outside_fixed s b.val (fun p hp => b.property p ((hs p).mpr hp))
    have hc' := outside_fixed s c.val (fun p hp => c.property p ((hs p).mpr hp))
    change divisor s a = outside s b.val * divisor s z
    rw [hb',show divisor s z = c.val by
      change outside s (toPrincipalIdeal (𝓞 K) K z) = _
      rw [hz']
      exact hc']
    exact congrArg Subtype.val he.symm
  obtain ⟨hfin,hcard⟩ := relative_card_bound m L

  apply Nat.le_of_dvd (by letI := hfin;exact Nat.card_pos)
  apply dvd_trans (Subgroup.index_dvd_of_le h)
  rw [Subgroup.index_comap]
  exact Subgroup.relIndex_dvd_index_of_normal _ _

set_option maxHeartbeats 2000000 in
open scoped Classical in
lemma exact_level (K L : Type u) [Field K] [Field L] [NumberField K] [NumberField L]
    [Algebra K L] [FiniteDimensional K L] [IsGalois K L] [IsCyclic Gal(L/K)]
    (w : Finset (HeightOneSpectrum (𝓞 K))) :
    ∃ m : Modulus K, ContainsRamifiedPrimes m L ∧
      (∀ p ∈ w, 0 < m.finiteExponent p) ∧
      m.infinitePart = {v | ¬ v.IsUnramifiedIn L} ∧
      Nat.card (m.RelativeRayClassGroup L) = Module.finrank K L := by
  obtain ⟨r,hr⟩ := ramified_support K L
  obtain ⟨v,hv⟩ := clear_classes (relNorm K L)
  obtain ⟨s,hrs,_,hs,_⟩ := choose_support (L := L) 1 (r ∪ w ∪ v)
  obtain ⟨t,ht⟩ := upstairs L s
  have hu (p) (hp : p ∉ s) : Algebra.IsUnramifiedIn (𝓞 L) p.asIdeal :=
    Classical.byContradiction fun h => hp (hrs (by simp [hr p h]))
  choose Q hQ using FractionalIdeal.NFSup.above (K := K) L
  obtain ⟨m,hm,hinf,hc⟩ := product_level Q
    (fun p => ⟨congrArg HeightOneSpectrum.asIdeal (hQ p).symm⟩) s
  refine ⟨m,fun p hp => (finiteExponent_pos_iff_dvd m p).mp ((hm p).mpr
    (hrs (by simp [hr p hp]))),fun p hp => (hm p).mpr (hrs (by simp [hp])),hinf,?_⟩
  let T := (divisor t).ker.map (Units.map (Algebra.norm K : L →* K))
  let R := m.normUnitsOneModSubgroup L
  let U := (divisor s).ker
  have hpos : 0 < R.index := by
    change 0 < Nat.card (m.artinUnitQuotient L)
    rw [hc]
    exact Nat.mul_pos (Finset.prod_pos fun _ _ => Nat.card_pos) (pow_pos (by decide) _)
  have he : T.relIndex U * Module.finrank K L = R.index :=
    (unit_index ht hs hu Q hQ).trans hc.symm
  have hle : T ≤ normUnitsSubgroup K L := Subgroup.map_le_range _ _
  have hTU : T ≤ R ⊓ U := le_inf (hle.trans le_sup_left) (norm_maps ht hu)
  have hb : (R ⊔ U).index ≤ Nat.card (m.RelativeRayClassGroup L) := by
    apply exact_bound m s hm
    intro J
    obtain ⟨y,hy⟩ := hv s (by intro p hp;apply hrs;simp [hp]) J
    rw [relNorm_toPrincipalIdeal] at hy
    exact ⟨y,hy⟩
  have bd := (relative_card_bound m L).2
  have hk : R ⊓ U = T := le_antisymm (force_kernel R U T _ hTU hpos (hb.trans bd) he) hTU
  have hr' := Subgroup.relIndex_mul_index (show R ≤ R ⊔ U from le_sup_left)
  rw [Subgroup.relIndex_sup_left,← Subgroup.inf_relIndex_right,hk] at hr'
  have ht' : 0 < T.relIndex U := Nat.pos_of_ne_zero (fun h =>
    hpos.ne' (by rw [← he,h,zero_mul]))
  exact le_antisymm bd (le_trans (le_of_mul_le_mul_left (he.trans hr'.symm).le ht') hb)
end NumberField.NFReciprocity
