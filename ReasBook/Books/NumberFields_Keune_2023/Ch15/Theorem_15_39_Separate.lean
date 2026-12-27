/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch15.Theorem_15_39_Trivial
public import NumberFields_Keune_2023.Ch15.Theorem_15_39_RootPlaces
public import NumberFields_Keune_2023.Ch15.Theorem_15_39_RootArch
public import NumberFields_Keune_2023.Ch15.Theorem_15_39_RayProjection

@[expose] public noncomputable section
universe u
open scoped NumberField nonZeroDivisors IsMulCommutative
open IsDedekindDomain
namespace NumberField.NFExist
open Modulus
set_option backward.isDefEq.respectTransparency false
variable {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L]
    {S : Set (HeightOneSpectrum (𝓞 K))} {n : ℕ}

open NFPowersGlobal NFSKummer NFChange IntermediateField

set_option maxHeartbeats 2000000 in
open scoped Classical in
lemma separate [Algebra K L] [FiniteDimensional K L]
    (hn : 0 < n) (hζ : (primitiveRoots n K).Nonempty) (hS : S.Finite)
    (hdiv : ∀ p : HeightOneSpectrum (𝓞 K), (n : 𝓞 K) ∈ p.asIdeal → p ∈ S)
    (hpr : ∀ I, ∃ a, NFHasse.outside hS.toFinset I = NFHasse.divisor hS.toFinset a) (hL : IsNthRootSUnitsExtension n S L)
    (m : Modulus K) (hm : m.infinitePart = Set.univ)
    (hk : (diag hS.toFinset n).ker = (Modulus.nthPowerSubgroup n ⊔ m.oneModSubgroupFinitePart)) :
    Set.unit S K ⊓ nthPowerOneMod n m ≤ (powMonoidHom n : Kˣ →* Kˣ).range := by
  letI := (presentation_kummer hn hζ hL).isAbelianGalois
  rintro a ⟨ha,hb⟩
  obtain ⟨x,hx⟩ := hL.exists_pow_eq ⟨a,ha⟩
  let E := IntermediateField.adjoin K ({x} : Set L)
  let b : E := ⟨x,IntermediateField.subset_adjoin K _ (Set.mem_singleton x)⟩
  have hb' : b ^ n = algebraMap K E (a : K) := Subtype.ext hx
  have hgen : IntermediateField.adjoin K ({b} : Set E) = ⊤ := by
    apply IntermediateField.map_injective E.val
    rw [IntermediateField.adjoin_map,Set.image_singleton]
    exact (IntermediateField.lift_top K E).symm
  have hdiag : diag hS.toFinset n a = 1 := by
    apply MonoidHom.mem_ker.mp
    rw [hk]
    exact (show nthPowerOneMod n m ≤ Modulus.nthPowerSubgroup n ⊔ m.oneModSubgroupFinitePart from
      sup_le_sup_left (by rw [oneModSubgroup_inf_oneModSubgroupFinitePart];exact inf_le_left) _) hb
  have hsplit (p) (hp : p ∈ S) :
      Algebra.IsUnramifiedIn (𝓞 E) p.asIdeal ∧
        full K E (HeightOneSpectrum.primeIdealUnit K p) = 1 := by
    let q : hS.toFinset := ⟨p,hS.mem_toFinset.mpr hp⟩
    obtain ⟨z,hz⟩ := (at_diag hS.toFinset n a q).mp (congrFun hdiag q)
    exact split_of_root hn hζ a b hb' hgen p z (congrArg Units.val hz)
  have hu (p : HeightOneSpectrum (𝓞 K)) : Algebra.IsUnramifiedIn (𝓞 E) p.asIdeal := by
    by_cases hp : p ∈ S
    · exact (hsplit p hp).1
    have hn' : p.valuation K (n:K) = 1 := by
      rw [← map_natCast (algebraMap (𝓞 K) K),p.valuation_of_algebraMap]
      exact (p.intValuation_eq_one_iff_mem_primeCompl _).mpr (fun h => hp (hdiv p h))
    exact isUnramifiedIn_adjoin_nthRoot_unit hζ a p (ha p hp) hn' b hb' hgen
  obtain ⟨d,hd⟩ := force_base hS hpr hu (arch_unramified hn hζ m hm a hb b hb' hgen)
    (fun p hp => (hsplit p hp).2) b
  have he : d ^ n = (a : K) := (algebraMap K E).injective (by rw [map_pow,hd,hb'])
  have hd0 : d ≠ 0 := by
    intro h
    exact a.ne_zero (he.symm.trans (by rw [h,zero_pow hn.ne']))
  exact ⟨Units.mk0 d hd0,Units.ext he⟩

end NumberField.NFExist
