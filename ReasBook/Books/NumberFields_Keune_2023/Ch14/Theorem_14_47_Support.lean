/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch14.Theorem_14_47_Avoid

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
lemma avoiding_level (K L : Type u) [Field K] [Field L] [NumberField K] [NumberField L]
    [Algebra K L] [FiniteDimensional K L] [IsGalois K L] [IsCyclic Gal(L/K)]
    (w : Modulus K) :
    ∃ m : Modulus K, ContainsRamifiedPrimes m L ∧
      (∀ p, 0 < w.finiteExponent p → 0 < m.finiteExponent p → ¬ Algebra.IsUnramifiedIn (𝓞 L) p.asIdeal) ∧
      m.infinitePart = {v | ¬ v.IsUnramifiedIn L} ∧
      Nat.card (m.RelativeRayClassGroup L) = Module.finrank K L := by
  obtain ⟨r,hr⟩ := ramified_support K L
  obtain ⟨u,hu0,hu1⟩ := avoid_classes (MonoidHom.id (FractionalIdeal (𝓞 K)⁰ K)ˣ) w w
    (fun _ h => h)
  obtain ⟨v,hv0,hv⟩ := avoid_classes (relNorm K L) w (w.induce L)
    (fun _ h => relNorm_mem_coprimeSubgroup w h)
  let s := r.filter (fun p => ¬ Algebra.IsUnramifiedIn (𝓞 L) p.asIdeal) ∪ u ∪ v
  have hrs (p) (h : ¬ Algebra.IsUnramifiedIn (𝓞 L) p.asIdeal) : p ∈ s := by
    simp [s,hr p h,h]
  have hs : ∀ I : (FractionalIdeal (𝓞 K)⁰ K)ˣ, ∃ b : Kˣ, outside s I = divisor s b :=
    hu1 s (by intro p hp;simp [s,hp])
  obtain ⟨t,ht⟩ := upstairs L s
  have hu (p) (hp : p ∉ s) : Algebra.IsUnramifiedIn (𝓞 L) p.asIdeal :=
    Classical.byContradiction fun h => hp (hrs p h)
  choose Q hQ using FractionalIdeal.NFSup.above (K := K) L
  obtain ⟨m,hm,hinf,hc⟩ := product_level Q
    (fun p => ⟨congrArg HeightOneSpectrum.asIdeal (hQ p).symm⟩) s
  refine ⟨m,fun p hp => (finiteExponent_pos_iff_dvd m p).mp ((hm p).mpr (hrs p hp)),?_,hinf,?_⟩
  · intro p hp h
    have hh := (hm p).mp h
    simp only [s,Finset.mem_union,Finset.mem_filter] at hh
    rcases hh with (⟨_,he⟩|he)|he
    · exact he
    · exact (hu0 p he hp).elim
    · exact (hv0 p he hp).elim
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
    obtain ⟨y,hy⟩ := hv s (by intro p hp;simp [s,hp]) J
    rw [relNorm_toPrincipalIdeal] at hy
    exact ⟨y,hy⟩
  have bd := (relative_card_bound m L).2
  have hk : R ⊓ U = T := le_antisymm (force_kernel R U T _ hTU hpos (hb.trans bd) he) hTU
  have hr' := Subgroup.relIndex_mul_index (show R ≤ R ⊔ U from le_sup_left)
  rw [Subgroup.relIndex_sup_left,← Subgroup.inf_relIndex_right,hk] at hr'
  have ht' : 0 < T.relIndex U := Nat.pos_of_ne_zero (fun h =>
    hpos.ne' (by rw [← he,h,zero_mul]))
  exact le_antisymm bd (le_trans (le_of_mul_le_mul_left (he.trans hr'.symm).le ht') hb)

set_option maxHeartbeats 2000000 in
lemma exact_support [IsAbelianGalois K L] [IsCyclic Gal(L/K)]
    (h : ∀ m : Modulus K, ContainsRamifiedPrimes m L →
      Nat.card (m.RelativeRayClassGroup L) = Module.finrank K L →
      m.IsArtinMapFor L (full K L)) :
    ∃ m : Modulus K, m.IsRamificationModulus L ∧ m.IsArtinMapFor L (full K L) := by
  obtain ⟨m,hm,_,hi,hc⟩ := exact_level K L ∅
  obtain ⟨n,hn,hn',hi',hc'⟩ := avoiding_level K L m
  have ha := meet (h m hm hc) (h n hn hc')
  refine ⟨m ⊓ n,⟨?_,?_⟩,ha⟩
  · intro p
    rw [finiteExponent_pos_iff_dvd]
    refine ⟨fun hp => hn' p ?_ ?_,ha.1.1 p⟩
    · exact (finiteExponent_pos_iff_dvd m p).mpr (dvd_trans hp (show m ⊓ n ≤ m from inf_le_left).1)
    · exact (finiteExponent_pos_iff_dvd n p).mpr (dvd_trans hp (show m ⊓ n ≤ n from inf_le_right).1)
  · intro v
    rw [infinitePart_inf,hi,hi',Set.inter_self]
    rfl
end NumberField.NFReciprocity
