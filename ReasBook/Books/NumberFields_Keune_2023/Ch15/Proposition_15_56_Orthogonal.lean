/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch15.Proposition_15_56_Adjust
public import NumberFields_Keune_2023.Ch15.Proposition_15_56_Arch
public import NumberFields_Keune_2023.Ch15.Proposition_15_56_Dual

@[expose] public noncomputable section
universe u
open scoped NumberField nonZeroDivisors IsMulCommutative Pointwise
open IsDedekindDomain Filter Topology Module
namespace NumberField.NFSplit
set_option backward.isDefEq.respectTransparency false
variable {K L : Type u} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

open Modulus NFHasse NFExist NFChange NFSKummer NFPowersGlobal _root_.IntermediateField
variable [FiniteDimensional K L] [IsAbelianGalois K L]
  (s : Finset (HeightOneSpectrum (𝓞 K))) {n : ℕ} (m : Modulus K)
  (R : Set (HeightOneSpectrum (𝓞 K))) (V : Set (InfinitePlace K))

set_option maxHeartbeats 1800000 in
/-- Roots of the S-units satisfying one list of local conditions are fixed
by the Artin symbols attached to the complementary list. -/
lemma orthogonal (hn : 1 < n) (hζ : (primitiveRoots n K).Nonempty)
    (hdiv : ∀ p : HeightOneSpectrum (𝓞 K), (n : 𝓞 K) ∈ p.asIdeal → p ∈ s)
    (hL : IsNthRootSUnitsExtension n (s : Set (HeightOneSpectrum (𝓞 K))) L)
    (hpow : ∀ σ : Gal(L/K), σ^n = 1) (hm : m.infinitePart = Set.univ) :
    side s n m R V ⊓ Set.unit (s : Set (HeightOneSpectrum (𝓞 K))) K ≤
      kummerPowSubgroup (K := K)
        (fixedField ((side s n m Rᶜ Vᶜ).map ((full K L).comp (divisor s)))) n := by
  have hn' : 0 < n := by omega
  rintro a ⟨ha,hu⟩
  obtain ⟨x,hx⟩ := hL.exists_pow_eq ⟨a,hu⟩
  let E := IntermediateField.adjoin K ({x} : Set L)
  let b : E := ⟨x,IntermediateField.subset_adjoin K _ (Set.mem_singleton x)⟩
  have hb : b ^ n = algebraMap K E (a : K) := Subtype.ext hx
  have hgen : IntermediateField.adjoin K ({b} : Set E) = ⊤ := by
    apply IntermediateField.map_injective E.val
    rw [IntermediateField.adjoin_map,Set.image_singleton]
    exact (IntermediateField.lift_top K E).symm
  have hsplit (p) (hp : p ∈ s) (hr : p ∈ R) :
      Algebra.IsUnramifiedIn (𝓞 E) p.asIdeal ∧
        full K E (HeightOneSpectrum.primeIdealUnit K p) = 1 := by
    obtain ⟨z,hz⟩ := (at_diag s n a ⟨p,hp⟩).mp (ha.1 ⟨p,hp⟩ hr)
    exact split_of_root hn' hζ a b hb hgen p z (congrArg Units.val hz)
  have hout (p : HeightOneSpectrum (𝓞 K)) (hp : p ∉ s) :
      Algebra.IsUnramifiedIn (𝓞 E) p.asIdeal := by
    have hn0 : p.valuation K (n:K) = 1 := by
      rw [← map_natCast (algebraMap (𝓞 K) K),p.valuation_of_algebraMap]
      exact (p.intValuation_eq_one_iff_mem_primeCompl _).mpr (fun h => hp (hdiv p h))
    exact isUnramifiedIn_adjoin_nthRoot_unit hζ a p (hu p hp) hn0 b hb hgen
  obtain ⟨d,hd,hd'⟩ := ram_level K E
  have hf (p : HeightOneSpectrum (𝓞 K)) (hp : p.asIdeal ∣ d.finitePart) : p ∈ s ∧ p ∈ Rᶜ := by
    have hr := (hd.1 p).mp ((finiteExponent_pos_iff_dvd d p).mpr hp)
    have hs : p ∈ s := Classical.byContradiction fun h => hr (hout p h)
    exact ⟨hs,fun h => hr (hsplit p hs h).1⟩
  have hi (v) (hv : v ∈ d.infinitePart) (_ : v.IsReal) : v ∈ Vᶜ := by
    intro h
    apply (hd.2 v).mp hv
    apply positive_unramified hn' hζ a b hb hgen
    intro hr
    exact (unitSignAt_eq_one_iff K a ⟨v,hr⟩).mp
      (ha.2 ⟨v,hm.symm ▸ Set.mem_univ v,hr⟩ h)
  apply (mem_kummerPowSubgroup_iff_pow_mem_range _ n a).mpr
  suffices hh : x ∈ fixedField ((side s n m Rᶜ Vᶜ).map ((full K L).comp (divisor s))) by
    exact ⟨⟨x,hh⟩,Subtype.ext hx⟩
  apply (mem_fixedField_iff _ _).mpr
  rintro _ ⟨y,hy,rfl⟩
  obtain ⟨z,c,rfl,hc,hc'⟩ := adjust s n m Rᶜ Vᶜ hn hζ hm d hf hi y hy
  rw [map_mul,map_pow,hpow,one_mul]
  apply (mem_fixingSubgroup_iff E _).mp _ x b.property
  rw [← E.restrictNormalHom_ker,MonoidHom.mem_ker,MonoidHom.comp_apply,
    restrict_divisor s hout (no_ram hζ hL hdiv)]
  change outside s (toPrincipalIdeal (𝓞 K) K c) ∈ (full K E).ker
  apply strip
  · exact hd'.1.2 ⟨c,hc,rfl⟩
  · intro p hp hp'
    exact (hsplit p hp (Classical.byContradiction fun h => hp' (hc' p hp h))).2

end NumberField.NFSplit
