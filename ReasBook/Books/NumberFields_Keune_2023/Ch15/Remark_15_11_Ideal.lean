/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch14.Theorem_14_47
public import NumberFields_Keune_2023.Ch13.Definition_13_67

@[expose] public noncomputable section
universe u
open scoped NumberField nonZeroDivisors IsMulCommutative Pointwise
open IsDedekindDomain
namespace NumberField.NFTransport
open Modulus NFChange ArtinAtModulus NFReciprocity
set_option backward.isDefEq.respectTransparency false
variable {K F : Type u} [Field K] [Field F] [NumberField K] [NumberField F]

def ideals (e : K ≃+* F) : (FractionalIdeal (𝓞 K)⁰ K)ˣ ≃* (FractionalIdeal (𝓞 F)⁰ F)ˣ :=
  Units.mapEquiv (FractionalIdeal.ringEquivOfRingEquiv K F (RingOfIntegers.mapRingEquiv e)).toMulEquiv

def primes (e : K ≃+* F) : HeightOneSpectrum (𝓞 K) ≃ HeightOneSpectrum (𝓞 F) :=
  HeightOneSpectrum.equivOfRingEquiv (RingOfIntegers.mapRingEquiv e)

lemma prime_val (e : K ≃+* F) (p : HeightOneSpectrum (𝓞 K)) :
    (primes e p).asIdeal = p.asIdeal.map (RingOfIntegers.mapRingEquiv e) :=
  Ideal.comap_symm _

set_option maxHeartbeats 2000000 in
lemma ideal_prime (e : K ≃+* F) (p : HeightOneSpectrum (𝓞 K)) :
    ideals e (HeightOneSpectrum.primeIdealUnit K p) = HeightOneSpectrum.primeIdealUnit F (primes e p) := by
  let f := RingOfIntegers.mapRingEquiv e
  apply Units.ext
  change FractionalIdeal.ringEquivOfRingEquiv K F f (p.asIdeal : FractionalIdeal (𝓞 K)⁰ K) =
    ((primes e p).asIdeal : FractionalIdeal (𝓞 F)⁰ F)
  rw [prime_val]
  letI := RingHomInvPair.of_ringEquiv f
  letI := RingHomInvPair.of_ringEquiv_symm f
  ext y
  change y ∈ Submodule.map (IsFractionRing.semilinearEquivOfRingEquiv K F f).toLinearMap
    (p.asIdeal : FractionalIdeal (𝓞 K)⁰ K).val ↔ y ∈ (p.asIdeal.map f : FractionalIdeal (𝓞 F)⁰ F)
  rw [Submodule.mem_map,FractionalIdeal.mem_coeIdeal]
  constructor
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨z,hz,rfl⟩ := (FractionalIdeal.mem_coeIdeal _).mp hx
    exact ⟨f z,Ideal.mem_map_of_mem f hz,(IsFractionRing.ringEquivOfRingEquiv_algebraMap f z).symm⟩
  · rintro ⟨w,hw,rfl⟩
    obtain ⟨z,hz,rfl⟩ := (Ideal.mem_map_iff_of_surjective f f.surjective).mp hw
    exact ⟨algebraMap (𝓞 K) K z,(FractionalIdeal.mem_coeIdeal _).mpr ⟨z,hz,rfl⟩,
      IsFractionRing.ringEquivOfRingEquiv_algebraMap f z⟩

lemma inverse (e : K ≃+* F) (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    ideals e.symm (ideals e I) = I := by
  have h : ideals e.symm = (ideals e).symm := by
    have hf : RingOfIntegers.mapRingEquiv e.symm = (RingOfIntegers.mapRingEquiv e).symm := by
      ext x; rfl
    unfold ideals
    rw [hf,← FractionalIdeal.ringEquivOfRingEquiv_symm_eq]
    rfl
  rw [h,MulEquiv.symm_apply_apply]

set_option maxHeartbeats 2000000 in
lemma coprime (e : K ≃+* F) (m : Modulus K) (n : Modulus F)
    (h : n.finitePart = m.finitePart.map (RingOfIntegers.mapRingEquiv e))
    (I : m.coprimeSubgroup) : ideals e I.val ∈ n.coprimeSubgroup := by
  change I.val ∈ n.coprimeSubgroup.comap (ideals e).toMonoidHom
  apply fractionalIdeal_mem_of_prime_factors
  intro p hp
  change ideals e (HeightOneSpectrum.primeIdealUnit K p) ∈ n.coprimeSubgroup
  rw [ideal_prime]
  apply prime_mem
  rw [Ideal.dvd_iff_le,h,prime_val]
  intro he
  have hd : m.finitePart ≤ p.asIdeal := by
    let f := RingOfIntegers.mapRingEquiv e
    intro z hz
    obtain ⟨y,hy,h⟩ := (Ideal.mem_map_iff_of_surjective f f.surjective).mp (he (Ideal.mem_map_of_mem f hz))
    exact f.injective h ▸ hy
  exact hp (I.property p ((finiteExponent_pos_iff_dvd m p).mpr (Ideal.dvd_iff_le.mpr hd)))
end NumberField.NFTransport
