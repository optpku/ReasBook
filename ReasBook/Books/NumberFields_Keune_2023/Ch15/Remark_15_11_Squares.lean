/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch15.Remark_15_11_Frobenius
public import NumberFields_Keune_2023.Ch15.Remark_15_11_Global

@[expose] public noncomputable section
universe u
open scoped NumberField nonZeroDivisors IsMulCommutative Pointwise
open IsDedekindDomain
namespace NumberField.NFTransport
open Modulus NFChange ArtinAtModulus NFReciprocity
set_option backward.isDefEq.respectTransparency false
variable {K F : Type u} [Field K] [Field F] [NumberField K] [NumberField F]

variable {L M : Type u} [Field L] [Field M] [NumberField L] [NumberField M]
  [Algebra K L] [Algebra F M] [FiniteDimensional K L] [FiniteDimensional F M]
  [IsAbelianGalois K L] [IsAbelianGalois F M]

set_option maxHeartbeats 2000000 in
lemma artin (e : K ≃+* F) (σ : L ≃+* M)
    (hs : ∀ x : K, σ (algebraMap K L x) = algebraMap F M (e x))
    (m : Modulus K) (hm : ContainsRamifiedPrimes m L) (a : m.coprimeSubgroup) :
    conjugate e σ hs (full K L a.val) = full F M (ideals e a.val) := by
  let g := (conjugate e σ hs).toMonoidHom.comp (full K L)
  let f := (full F M).comp (ideals e).toMonoidHom
  suffices a.val ∈ (g / f).ker from div_eq_one.mp (show g a.val / f a.val = 1 from this)
  apply fractionalIdeal_mem_of_prime_factors
  intro p hp
  have hu : Algebra.IsUnramifiedIn (𝓞 L) p.asIdeal := of_not_not (fun h =>
    hp (a.property p ((finiteExponent_pos_iff_dvd m p).mpr (hm p h))))
  apply div_eq_one.mpr
  exact (frobenius e σ hs p hu).trans (congrArg (full F M) (ideal_prime e p).symm)

lemma canonical (m : Modulus K) (hm : ContainsRamifiedPrimes m L) (a : m.coprimeSubgroup) :
    full K L a.val = restrictedArtinMap (canonicalGeneralizedArtinMap (K := K) (L := L)) m hm a :=
  NFCyclo.canonical ⟨a.val,coprimeSubgroup_le_unramifiedIdealGroup m hm a.property⟩

lemma of_level (m : Modulus K) (hm : IsModulusForExtension m L) :
    m.IsArtinMapFor L (full K L) := by
  obtain ⟨hu,h⟩ := hm
  apply full_artin m hu
  intro I hi
  let a : m.coprimeSubgroup := ⟨I,NFRay.ray_coprime m hi⟩
  exact (canonical m hu a).trans (h a hi)

set_option maxHeartbeats 2000000 in
lemma to_level (e : K ≃+* F) (σ : L ≃+* M)
    (hs : ∀ x : K, σ (algebraMap K L x) = algebraMap F M (e x))
    (m : Modulus K) (hm : m.IsArtinMapFor L (full K L)) :
    (m.mapEquiv e).IsArtinMapFor M (full F M) := by
  apply full_artin
  · intro r hr
    obtain ⟨p,rfl⟩ := (primes e).surjective r
    have hd := hm.1.1 p (fun hp => hr (unram_prime e σ hs p hp))
    rw [Ideal.dvd_iff_le,prime_val,finitePart_mapEquiv]
    exact Ideal.map_mono (Ideal.dvd_iff_le.mp hd)
  · intro I hI
    let b : (m.mapEquiv e).coprimeSubgroup := ⟨I,NFRay.ray_coprime _ hI⟩
    let a := DirichletChar.primeToSubgroupInv e m b
    have ha : full K L a.val = 1 := hm.1.2 (back_ray e m hI)
    have he : ideals e a.val = I := inverse e.symm I
    change full F M I = 1
    rw [← he,← artin e σ hs m hm.1.1 a,ha,map_one]
end NumberField.NFTransport
