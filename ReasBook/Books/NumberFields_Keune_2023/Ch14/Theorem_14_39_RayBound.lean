/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch13.Theorem_13_116
public import NumberFields_Keune_2023.Ch14.Theorem_14_39_Forward
public import NumberFields_Keune_2023.Ch12.Proposition_12_37_Divisor
public import Mathlib.Algebra.Group.TypeTags.Hom

@[expose] public noncomputable section
universe u
open scoped NumberField nonZeroDivisors
open IsDedekindDomain
namespace NumberField.NFHasse
open Modulus
set_option backward.isDefEq.respectTransparency false
variable {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L]

open scoped Classical in
def outside (s : Finset (HeightOneSpectrum (𝓞 K))) :
    (FractionalIdeal (𝓞 K)⁰ K)ˣ →* (FractionalIdeal (𝓞 K)⁰ K)ˣ :=
  (FractionalIdeal.countEquiv K).symm.toMonoidHom.comp
    ((Finsupp.filterAddHom (fun p : HeightOneSpectrum (𝓞 K) =>
      p ∉ s)).toMultiplicative.comp (FractionalIdeal.countEquiv K).toMonoidHom)

set_option maxHeartbeats 1800000 in
open scoped Classical in
lemma outside_count (s : Finset (HeightOneSpectrum (𝓞 K))) (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    (p : HeightOneSpectrum (𝓞 K)) :
    FractionalIdeal.count K p (outside s I) =
      if p ∉ s then FractionalIdeal.count K p I else 0 := by
  rw [← FractionalIdeal.countEquiv_apply]
  change ((FractionalIdeal.countEquiv K)
    ((FractionalIdeal.countEquiv K).symm _)).toAdd p = _
  rw [MulEquiv.apply_symm_apply]
  change ((FractionalIdeal.countEquiv K I).toAdd.filter (fun q => q ∉ s)) p = _
  rw [Finsupp.filter_apply, FractionalIdeal.countEquiv_apply]

open scoped Classical in
lemma outside_fixed (s : Finset (HeightOneSpectrum (𝓞 K))) (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    (h : ∀ p ∈ s, FractionalIdeal.count K p I = 0) : outside s I = I := by
  apply (FractionalIdeal.countEquiv K).injective
  apply Multiplicative.toAdd.injective
  ext p
  rw [FractionalIdeal.countEquiv_apply,FractionalIdeal.countEquiv_apply,outside_count]
  by_cases hp : p ∈ s
  · simp [hp,h _ hp]
  · simp [hp]

def divisor (s : Finset (HeightOneSpectrum (𝓞 K))) :
    Kˣ →* (FractionalIdeal (𝓞 K)⁰ K)ˣ :=
  (outside s).comp (toPrincipalIdeal (𝓞 K) K)

variable [Algebra K L] [FiniteDimensional K L]
set_option maxHeartbeats 1800000 in
open scoped Classical in
lemma ray_bound (m : Modulus K) (s : Finset (HeightOneSpectrum (𝓞 K)))
    (hs : ∀ p, 0 < m.finiteExponent p ↔ p ∈ s)
    (hL : ∀ J : (FractionalIdeal (𝓞 L)⁰ L)ˣ, ∃ y : Lˣ,
      outside s (relNorm K L J) = divisor s (Units.map (Algebra.norm K) y)) :
    (m.normUnitsOneModSubgroup L ⊔ (divisor s).ker).index ≤ Module.finrank K L := by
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
  apply le_trans _ hcard
  apply Nat.le_of_dvd (by letI := hfin;exact Nat.card_pos)
  apply dvd_trans (Subgroup.index_dvd_of_le h)
  rw [Subgroup.index_comap]
  exact Subgroup.relIndex_dvd_index_of_normal _ _

end NumberField.NFHasse
