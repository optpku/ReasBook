/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch14.Proposition_14_28_ArtinClassGroup
public import NumberFields_Keune_2023.Ch14.Proposition_14_42_Canonical
public import NumberFields_Keune_2023.Ch15.Proposition_15_12_GaloisAction

@[expose] public noncomputable section
universe u
open scoped NumberField nonZeroDivisors IsMulCommutative Pointwise
open IsDedekindDomain
namespace NumberField.NFReciprocity
open Modulus NFChange ArtinAtModulus
set_option backward.isDefEq.respectTransparency false
variable {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L] [FiniteDimensional K L]

set_option maxHeartbeats 2000000 in
def supported (m : Modulus K) : Subgroup (FractionalIdeal (𝓞 K)⁰ K)ˣ where
  carrier := {I | ∀ p : HeightOneSpectrum (𝓞 K), m.finiteExponent p = 0 →
      FractionalIdeal.count K p (I : FractionalIdeal (𝓞 K)⁰ K) = 0}
  mul_mem' := by
    intro I J hI hJ p hp
    rw [Units.val_mul,FractionalIdeal.count_mul K p I.ne_zero J.ne_zero,hI p hp,hJ p hp,add_zero]
  one_mem' := by
    intro p hp
    exact FractionalIdeal.count_one K p
  inv_mem' := by
    intro I hI p hp
    rw [Units.val_inv_eq_inv_val,FractionalIdeal.count_inv K p,hI p hp,neg_zero]

set_option maxHeartbeats 2000000 in
open scoped Classical in
lemma norm_eq (m : Modulus K) (L : Type u) [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] : m.normIdealSubgroup L = m.normSubgroup L := by
  have he : Units.map (relativeIdealNorm K L) = relNorm K L := by
    ext1 I
    apply Units.ext
    rw [Units.coe_map,relativeIdealNorm_apply,relNorm_apply,div_eq_mul_inv]
  unfold normIdealSubgroup
  rw [he]
  refine le_antisymm ?_ (fun I ⟨J,_,hJ⟩ => ⟨J,hJ⟩)
  intro I hI
  obtain ⟨J,hJ⟩ := (show I.val ∈ (relNorm K L).range from hI)
  let A := (m.induce L).coprimeSubgroup
  let B := (supported m).comap (relNorm K L)
  have hs : J ∈ A ⊔ B := by
    apply fractionalIdeal_mem_of_prime_factors
    intro q _
    by_cases hd : q.asIdeal ∣ (m.induce L).finitePart
    · apply (show B ≤ A ⊔ B from le_sup_right)
      let p : HeightOneSpectrum (𝓞 K) := ⟨q.asIdeal.comap (algebraMap (𝓞 K) (𝓞 L)),
        Ideal.comap_isPrime _ q.asIdeal, Ideal.IsIntegral.comap_ne_bot (𝓞 K) q.ne_bot⟩
      haveI : q.asIdeal.IsMaximal := q.isMaximal
      haveI : p.asIdeal.IsMaximal := p.isMaximal
      haveI : q.asIdeal.LiesOver p.asIdeal := ⟨rfl⟩
      have hp : 0 < m.finiteExponent p := by
        rw [Ideal.dvd_iff_le,induce_finitePart,Ideal.map_le_iff_le_comap] at hd
        exact (finiteExponent_pos_iff_dvd m p).mpr (Ideal.dvd_iff_le.mpr hd)
      intro v hv
      have hn : p ≠ v := fun e => hp.ne' (by rw [e,hv])
      rw [relNorm_coeIdeal K L q.asIdeal q.ne_bot,
        Ideal.relNorm_eq_pow_of_isMaximal q.asIdeal p.asIdeal,FractionalIdeal.coeIdeal_pow,
        ← zpow_natCast,FractionalIdeal.count_zpow,FractionalIdeal.count_maximal_coprime K v hn,mul_zero]
    · apply (show A ≤ A ⊔ B from le_sup_left)
      intro v hv
      have hn : q ≠ v := fun e => hd (e.symm ▸ (finiteExponent_pos_iff_dvd _ _).mp hv)
      exact FractionalIdeal.count_maximal_coprime L v hn
  obtain ⟨a,ha,b,hb,rfl⟩ := Subgroup.mem_sup.mp hs
  rw [map_mul] at hJ
  have hb' : relNorm K L b ∈ m.coprimeSubgroup :=
    (m.coprimeSubgroup.mul_mem_cancel_left (relNorm_mem_coprimeSubgroup m ha)).mp
      (hJ.symm ▸ I.property)
  have ht : relNorm K L b = 1 := by
    apply (FractionalIdeal.countEquiv K).injective
    apply Multiplicative.toAdd.injective
    ext p
    rw [FractionalIdeal.countEquiv_apply,FractionalIdeal.countEquiv_apply,Units.val_one,
      FractionalIdeal.count_one]
    rcases Nat.eq_zero_or_pos (m.finiteExponent p) with h|h
    · exact (show relNorm K L b ∈ supported m from hb) p h
    · exact hb' p h
  rw [ht,mul_one] at hJ
  exact ⟨a,ha,hJ⟩

variable [IsAbelianGalois K L]
set_option maxHeartbeats 2000000 in
lemma iso (m : Modulus K) (φ : (FractionalIdeal (𝓞 K)⁰ K)ˣ →* Gal(L/K))
    (h : m.IsArtinMapFor L φ) :
    ∃ e : m.artinClassGroup L ≃* Gal(L/K), m.IsArtinClassIso L φ e := by
  let f := φ.comp m.coprimeSubgroup.subtype
  have he : m.normIdealSubgroup L ⊔ m.raySubgroup.subgroupOf m.coprimeSubgroup = f.ker := by
    rw [norm_eq]
    exact (ker_artinOnCoprime_eq_relativeRaySubgroup m L φ h).symm
  exact ⟨(QuotientGroup.quotientMulEquivOfEq he).trans
    (QuotientGroup.quotientKerEquivOfSurjective f (surj_coprime_of_artin m φ h)), fun _ => rfl⟩
end NumberField.NFReciprocity
