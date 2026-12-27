/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch15.Remark_15_11_Ideal

@[expose] public noncomputable section
universe u
open scoped NumberField nonZeroDivisors IsMulCommutative Pointwise
open IsDedekindDomain
namespace NumberField.NFTransport
open Modulus NFChange ArtinAtModulus NFReciprocity
set_option backward.isDefEq.respectTransparency false
variable {K F : Type u} [Field K] [Field F] [NumberField K] [NumberField F]

set_option maxHeartbeats 2000000 in
lemma principal (e : K ≃+* F) (α : Kˣ) :
    ideals e (toPrincipalIdeal (𝓞 K) K α) = toPrincipalIdeal (𝓞 F) F (Units.mapEquiv e.toMulEquiv α) := by
  let f := RingOfIntegers.mapRingEquiv e
  have he : (IsFractionRing.ringEquivOfRingEquiv (K := K) (L := F) f).toRingHom = e.toRingHom := by
    apply IsFractionRing.ringHom_ext (A := 𝓞 K)
    intro z
    exact IsFractionRing.ringEquivOfRingEquiv_algebraMap f z
  apply Units.ext
  change FractionalIdeal.ringEquivOfRingEquiv K F f (toPrincipalIdeal (𝓞 K) K α).val = _
  rw [coe_toPrincipalIdeal,coe_toPrincipalIdeal,FractionalIdeal.ringEquivOfRingEquiv_spanSingleton]
  exact congrArg (FractionalIdeal.spanSingleton (𝓞 F)⁰) (DFunLike.congr_fun he α.val)

set_option maxHeartbeats 2000000 in
lemma finite_ray (n : Modulus F) (α : Fˣ) (a b : 𝓞 F)
    (hab : (α : F) * (b : F) = (a : F)) (ha : a - 1 ∈ n.finitePart)
    (hb : b - 1 ∈ n.finitePart)
    (p : HeightOneSpectrum (𝓞 F)) (hp : 0 < n.finiteExponent p) :
    p.valuation F ((α : F) - 1) ≤ WithZero.exp (-(n.finiteExponent p : ℤ)) := by
  have hbn : b ∉ p.asIdeal := by
    intro h
    have hi := Ideal.dvd_iff_le.mp ((finiteExponent_pos_iff_dvd n p).mp hp)
    exact p.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr (by simpa using p.asIdeal.sub_mem h (hi hb)))
  have h := (mem_finitePart_iff_valuations n (a - b)).mp
    (by simpa using n.finitePart.sub_mem ha hb) p hp
  rw [← p.valuation_of_algebraMap (K := F)] at h
  change p.valuation F ((a : F) - (b : F)) ≤ _ at h
  rw [← hab,← sub_one_mul,map_mul,p.valuation_of_algebraMap,
    (p.intValuation_eq_one_iff_mem_primeCompl b).mpr hbn,mul_one] at h
  exact h

set_option maxHeartbeats 2000000 in
lemma ray (e : K ≃+* F) (m : Modulus K) (n : Modulus F)
    (hf : n.finitePart = m.finitePart.map (RingOfIntegers.mapRingEquiv e))
    (hi : ∀ v ∈ n.infinitePart, v.comap e.toRingHom ∈ m.infinitePart)
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (hI : I ∈ m.raySubgroup) : ideals e I ∈ n.raySubgroup := by
  obtain ⟨α,hα,rfl⟩ := hI
  refine ⟨Units.mapEquiv e.toMulEquiv α,?_,(principal e α).symm⟩
  constructor
  · obtain ⟨a,b,_,hab,ha,hb⟩ := NFCyclo.clear m α hα
    let f := RingOfIntegers.mapRingEquiv e
    apply finite_ray n _ (f a) (f b)
    · exact (map_mul e (α:K) (b:K)).symm.trans (congrArg e hab)
    · rw [hf,← map_one f,← map_sub]
      exact Ideal.mem_map_of_mem _ ha
    · rw [hf,← map_one f,← map_sub]
      exact Ideal.mem_map_of_mem _ hb
  · intro v hv hr
    have hu := (InfinitePlace.isReal_comap_iff e).mpr hr
    have he : v.embedding_of_isReal hr (e α.val) =
        (v.comap e.toRingHom).embedding_of_isReal hu α.val := by
      apply Complex.ofReal_injective
      rw [InfinitePlace.embedding_of_isReal_apply,InfinitePlace.embedding_of_isReal_apply,
        InfinitePlace.comap_embedding_of_isReal e.toRingHom hu]
      rfl
    exact he.symm ▸ hα.2 _ (hi v hv) hu
end NumberField.NFTransport
