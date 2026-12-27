/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch15.Theorem_15_66
public import NumberFields_Keune_2023.Ch15.Theorem_15_39_Trivial

@[expose] public noncomputable section
universe u
open scoped NumberField nonZeroDivisors IsMulCommutative Pointwise
open IsDedekindDomain Filter Topology Module
namespace NumberField.NFCMClass
set_option backward.isDefEq.respectTransparency false
variable {K L : Type u} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

open Modulus NFChange NFExist NFReciprocity _root_.IntermediateField ArtinAtModulus MulAction
variable [FiniteDimensional K L]

abbrev C (F : Type u) [Field F] [NumberField F] :=
  (FractionalIdeal (𝓞 F)⁰ F)ˣ ⧸ (toPrincipalIdeal (𝓞 F) F).range

def cls (F : Type u) [Field F] [NumberField F] :
    (FractionalIdeal (𝓞 F)⁰ F)ˣ →* C F :=
  QuotientGroup.mk' (toPrincipalIdeal (𝓞 F) F).range

lemma principal (a : Kˣ) : cls K (toPrincipalIdeal (𝓞 K) K a) = 1 :=
  (QuotientGroup.eq_one_iff _).mpr ⟨a,rfl⟩

set_option maxHeartbeats 1800000 in
lemma rep (n : Modulus K) (c : C K) : ∃ I : n.coprimeSubgroup, cls K I.val = c := by
  obtain ⟨J,rfl⟩ := QuotientGroup.mk'_surjective (toPrincipalIdeal (𝓞 K) K).range c
  have hJ : J ∈ (⊥ : Modulus K).coprimeSubgroup := by
    intro p hp
    have hd : p.asIdeal ∣ (⊤ : Ideal (𝓞 K)) := (finiteExponent_pos_iff_dvd _ _).mp hp
    exact (p.isPrime.ne_top (top_unique (Ideal.dvd_iff_le.mp hd))).elim
  obtain ⟨b,_,hb⟩ := exists_oneMod_mul_toPrincipalIdeal_mem_coprimeSubgroup
    (show (⊥ : Modulus K) ≤ n from bot_le) ⟨J,hJ⟩
  refine ⟨⟨_,hb⟩,?_⟩
  change cls K (J * toPrincipalIdeal (𝓞 K) K b) = cls K J
  rw [map_mul,principal,mul_one]

def norm (K L : Type u) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [FiniteDimensional K L] : C L →* C K :=
  QuotientGroup.map _ _ (relNorm K L) (by
    rintro _ ⟨a,rfl⟩
    exact ⟨Units.map (Algebra.norm K) a,(relNorm_toPrincipalIdeal K L a).symm⟩)

lemma norm_eval (I : (FractionalIdeal (𝓞 L)⁰ L)ˣ) :
    norm K L (cls L I) = cls K (relNorm K L I) := rfl

set_option maxHeartbeats 1800000 in
lemma lift_trivial [IsAbelianGalois K L] (n : Modulus K)
    (hn : n.IsArtinMapFor L (full K L)) (I : n.coprimeSubgroup) (hi : full K L I.val = 1) :
    ∃ x : C L, norm K L x = cls K I.val := by
  have h : I ∈ n.relativeRaySubgroup L := by
    rw [← ker_artinOnCoprime_eq_relativeRaySubgroup n L _ hn]
    exact hi
  obtain ⟨j,⟨a,_,ha⟩,b,⟨z,_,hz⟩,he⟩ := Subgroup.mem_sup.mp h
  refine ⟨cls L a,?_⟩
  change relNorm K L a = j.val at ha
  change toPrincipalIdeal (𝓞 K) K z = b.val at hz
  rw [norm_eval,← he,Subgroup.coe_mul,← ha,← hz,map_mul,principal,mul_one]

end NumberField.NFCMClass
