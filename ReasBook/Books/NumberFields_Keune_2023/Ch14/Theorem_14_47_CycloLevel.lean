/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch14.Theorem_14_47_Fixed
public import NumberFields_Keune_2023.Ch14.Theorem_14_47_LiftPrime
public import NumberFields_Keune_2023.Ch14.Theorem_14_47_Transfer

@[expose] public noncomputable section
universe u
open scoped NumberField nonZeroDivisors IsMulCommutative Pointwise
open IsDedekindDomain
namespace NumberField.NFReciprocity
open Modulus NFChange ArtinAtModulus
set_option backward.isDefEq.respectTransparency false
variable {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L] [FiniteDimensional K L]

open IntermediateField
set_option maxHeartbeats 2000000 in
lemma cyclo_level (m : Modulus K) (n : ℕ) (hn : n ≠ 0) [IsAbelianGalois K L]
    [IsCyclotomicExtension {n} K L] :
    (m ⊔ cyclotomicModulus n hn).IsArtinMapFor L (full K L) := by
  have hu : ContainsRamifiedPrimes (cyclotomicModulus (K := K) n hn) L := by
    intro p hp
    apply Ideal.dvd_iff_le.mpr
    apply (Ideal.span_singleton_le_iff_mem _).mpr
    exact of_not_not fun h => hp (NFCyclo.unramified hn p h)
  have htop := exists_artinMapFor_cyclotomicModulus n hn (⊤ : IntermediateField K L)
  obtain ⟨φ,hφ⟩ := htop
  let E : IntermediateField K L := ⊤
  let v : Modulus K := cyclotomicModulus n hn
  apply full_artin _ (enlarge le_sup_right hu)
  intro I hI
  have hi : I ∈ v.raySubgroup :=
    (Subgroup.map_mono (oneModSubgroup_antitone_of_le (show v ≤ m ⊔ v from le_sup_right))) hI
  let a : unramifiedIdealGroup K L :=
    ⟨I,coprimeSubgroup_le_unramifiedIdealGroup v hu (NFRay.ray_coprime v hi)⟩
  let b := Subgroup.inclusion (unramifiedIdealGroup_le_intermediateField E) a
  have hb : canonicalArtinMap (K := K) (L := E) b = 1 := by
    rw [← NFCyclo.canonical]
    exact (agree v φ hφ ⟨I,NFRay.ray_coprime v hi⟩).trans (hφ.1.2 hi)
  rw [canonicalArtinMap_restrict_intermediateField,← NFCyclo.canonical] at hb
  change full K L I = 1
  have hker : full K L I ∈ (AlgEquiv.restrictNormalHom E).ker := hb
  rw [IntermediateField.restrictNormalHom_ker,show E = ⊤ from rfl,fixingSubgroup_top] at hker
  exact hker

set_option maxHeartbeats 2000000 in
lemma prime_free (m : Modulus K) {n : ℕ} (hn : n ≠ 0)
    (p : HeightOneSpectrum (𝓞 K)) (hm : ¬ p.asIdeal ∣ m.finitePart)
    (hp : (n : 𝓞 K) ∉ p.asIdeal)
    (q : HeightOneSpectrum (𝓞 L)) (hq : q.asIdeal.LiesOver p.asIdeal) :
    ¬ q.asIdeal ∣ (m.induce L ⊔ cyclotomicModulus n hn).finitePart := by
  rw [← finiteExponent_pos_iff_dvd,finiteExponent_sup_eq,lt_max_iff]
  rintro (h|h)
  · apply hm
    rw [Ideal.dvd_iff_le,hq.over]
    exact Ideal.map_le_iff_le_comap.mp (Ideal.dvd_iff_le.mp ((finiteExponent_pos_iff_dvd _ _).mp h))
  · have hd : q.asIdeal ∣ Ideal.span {(n : 𝓞 L)} := (finiteExponent_pos_iff_dvd _ _).mp h
    apply hp
    rw [hq.over]
    exact Ideal.mem_comap.mpr (by rw [map_natCast];exact (Ideal.span_singleton_le_iff_mem _).mp (Ideal.dvd_iff_le.mp hd))
end NumberField.NFReciprocity
