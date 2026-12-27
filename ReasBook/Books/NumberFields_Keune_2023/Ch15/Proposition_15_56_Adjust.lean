/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch15.Proposition_15_56_Places
public import NumberFields_Keune_2023.Ch15.Theorem_15_40_Large

@[expose] public noncomputable section
universe u
open scoped NumberField nonZeroDivisors IsMulCommutative Pointwise
open IsDedekindDomain Filter Topology Module
namespace NumberField.NFSplit
set_option backward.isDefEq.respectTransparency false
variable {K L : Type u} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

open Modulus NFPowersGlobal NFExist
variable (s : Finset (HeightOneSpectrum (𝓞 K))) (n : ℕ) (m : Modulus K)
  (R : Set (HeightOneSpectrum (𝓞 K))) (V : Set (InfinitePlace K))

set_option maxHeartbeats 1800000 in
open scoped Classical in
/-- Adjust by a global power, retaining the signs at the required real places. -/
lemma adjust (hn : 1 < n) (hζ : (primitiveRoots n K).Nonempty)
    (hm : m.infinitePart = Set.univ)
    (d : Modulus K) (hd : ∀ p : HeightOneSpectrum (𝓞 K), p.asIdeal ∣ d.finitePart → p ∈ s ∧ p ∈ R)
    (hv : ∀ v ∈ d.infinitePart, v.IsReal → v ∈ V)
    (x : Kˣ) (hx : x ∈ side s n m R V) :
    ∃ y b : Kˣ, x = y^n * b ∧ b ∈ d.oneModSubgroup ∧
      ∀ p ∈ s, p ∈ R → FractionalIdeal.count K p (toPrincipalIdeal (𝓞 K) K b) = 0 := by
  let t := s.filter (· ∈ R)
  obtain ⟨r,hr,hdeep⟩ := deep t n (by omega) hζ
  obtain ⟨e,he,_,hs,ht⟩ := deep_level t d (fun p hp => Finset.mem_filter.mpr (hd p hp)) r
  obtain ⟨_,hk⟩ := finite_map (S := t) (m := e) (n := n)
    (fun p hp => hr.trans (ht p hp)) hs (fun p hp => hdeep p hp _ (ht p hp))
  have hx' : x ∈ (diag t n).ker := by
    apply MonoidHom.mem_ker.mpr
    funext p
    obtain ⟨hp,hq⟩ := Finset.mem_filter.mp p.property
    exact hx.1 ⟨p.val,hp⟩ hq
  rw [hk] at hx'
  obtain ⟨_,⟨y,_,rfl⟩,b,hb,h⟩ := Subgroup.mem_sup.mp hx'
  change y^n * b = x at h
  refine ⟨y,b,h.symm,⟨?_,?_⟩,fun p hp hq => ?_⟩
  · exact (oneModSubgroup_antitone_of_le (𝔪 := ofIdeal d.finitePart d.finitePart_ne_bot)
      (𝔫 := ofIdeal e.finitePart e.finitePart_ne_bot) ⟨he.1,Set.Subset.rfl⟩ hb).1
  · intro v hvm hvr
    let w : m.realPlaces := ⟨v,hm.symm ▸ Set.mem_univ v,hvr⟩
    have hy : m.unitSignAtModulus (y^n) = 1 := MonoidHom.mem_ker.mp
      (sign_power m hn hζ (show y^n ∈ Modulus.nthPowerSubgroup n from ⟨y,Subgroup.mem_top _,rfl⟩))
    have hw := hx.2 w (hv v hvm hvr)
    rw [← h,map_mul,hy,one_mul] at hw
    exact (unitSignAt_eq_one_iff K b ⟨v,hvr⟩).mp hw
  · exact oneModSubgroupFinitePart_le_primeToSubgroup e hb p
      ((finiteExponent_pos_iff_dvd e p).mpr ((hs p).mpr (Finset.mem_filter.mpr ⟨hp,hq⟩)))

end NumberField.NFSplit
