/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch14.Theorem_14_47_Norm
public import NumberFields_Keune_2023.Ch13.Proposition_13_120

@[expose] public noncomputable section
universe u
open scoped NumberField nonZeroDivisors IsMulCommutative Pointwise
open IsDedekindDomain
namespace NumberField.NFReciprocity
open Modulus NFChange ArtinAtModulus
set_option backward.isDefEq.respectTransparency false
variable {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L] [FiniteDimensional K L]

set_option maxHeartbeats 2000000 in
lemma ramified_level (K L : Type u) [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L] [FiniteDimensional K L] : ∃ m : Modulus K, ContainsRamifiedPrimes m L := by
  classical
  letI : Module.Finite (𝓞 K) (𝓞 L) := IsIntegralClosure.finite (𝓞 K) K L (𝓞 L)
  letI : Algebra.IsIntegral (𝓞 K) (𝓞 L) := IsIntegralClosure.isIntegral_algebra _ L
  letI : FaithfulSMul (𝓞 K) (𝓞 L) := FaithfulSMul.of_field_isFractionRing (𝓞 K) (𝓞 L) K L
  let d := differentIdeal (𝓞 K) (𝓞 L)
  have hd : d ≠ ⊥ := differentIdeal_ne_bot
  let J := d.comap (algebraMap (𝓞 K) (𝓞 L))
  have hJ : J ≠ ⊥ := Ideal.IsIntegral.comap_ne_bot _ hd
  refine ⟨Modulus.ofIdeal J hJ, ?_⟩
  intro p hp
  rw [Algebra.isUnramifiedIn_iff_forall_of_isDedekindDomain] at hp
  push Not at hp
  obtain ⟨q,hq,hqp,hqu⟩ := hp
  letI : q.IsMaximal := hq
  letI : q.LiesOver p.asIdeal := hqp
  have hqd : q ∣ d := (dvd_differentIdeal_iff).2 hqu
  change p.asIdeal ∣ J
  rw [Ideal.dvd_iff_le]
  have hle := Ideal.comap_mono (f := algebraMap (𝓞 K) (𝓞 L)) (Ideal.dvd_iff_le.mp hqd)
  exact hle.trans_eq (q.over_def p.asIdeal).symm

lemma enlarge {m n : Modulus K} (h : m ≤ n) (hm : ContainsRamifiedPrimes m L) :
    ContainsRamifiedPrimes n L := fun p hp => dvd_trans (hm p hp) h.1

set_option maxHeartbeats 2000000 in
lemma raise_level (F M : Type u) [Field F] [Field M] [NumberField F] [NumberField M]
    [Algebra K F] [FiniteDimensional K F] [Algebra F M] [FiniteDimensional F M]
    (m : Modulus K) :
    ∃ n : Modulus K, m ≤ n ∧ ContainsRamifiedPrimes (n.induce F) M := by
  obtain ⟨w,hw⟩ := ramified_level F M
  let I := w.finitePart.comap (algebraMap (𝓞 K) (𝓞 F))
  have hI : I ≠ ⊥ := Ideal.IsIntegral.comap_ne_bot _ w.finitePart_ne_bot
  let n := m ⊔ ofIdeal I hI
  refine ⟨n,le_sup_left,?_⟩
  intro q hq
  apply dvd_trans (hw q hq)
  rw [Ideal.dvd_iff_le,induce_finitePart,Ideal.map_le_iff_le_comap]
  exact Ideal.dvd_iff_le.mp (show ofIdeal I hI ≤ n from le_sup_right).1

variable [IsAbelianGalois K L]
lemma full_surj (m : Modulus K) (hm : ContainsRamifiedPrimes m L)
    (σ : Gal(L/K)) : ∃ a : m.coprimeSubgroup, full K L a.val = σ := by
  obtain ⟨a,ha⟩ := restrictedArtinMap_surjective (GeneralizedArtinMap.fromFrobenius K L) m hm σ
  exact ⟨a,ha⟩

set_option maxHeartbeats 2000000 in
lemma lift_artin {F M : Type u} [Field F] [Field M] [NumberField F] [NumberField M]
    [Algebra K F] [Algebra K M] [Algebra F M] [Algebra L M]
    [IsScalarTower K F M] [IsScalarTower K L M]
    [FiniteDimensional K F] [FiniteDimensional F M] [IsAbelianGalois F M]
    (m : Modulus K) (hm : ContainsRamifiedPrimes m L) :
    ∃ w : Modulus F, ∀ a : (FractionalIdeal (𝓞 F)⁰ F)ˣ, a ∈ w.coprimeSubgroup →
      relNorm K F a ∈ m.coprimeSubgroup ∧
      full K L (relNorm K F a) = AlgEquiv.restrictNormalHom L ((full F M a).restrictScalars K) := by
  obtain ⟨n,h,h'⟩ := raise_level F M m
  refine ⟨n.induce F,fun a ha => ⟨coprimeSubgroup_le ((le_iff_dvd _ _).mp h)
    (relNorm_mem_coprimeSubgroup n ha),?_⟩⟩
  let res : Gal(M/F) →* Gal(L/K) :=
    (AlgEquiv.restrictNormalHom L).comp (AlgEquiv.restrictScalarsHom K)
  exact (restrictedArtinMap_norm_of_compatible_restriction (K := K) (F := F) (L := L) (M := M)
    res (fun σ x => (σ.restrictScalars K).restrictNormal_commutes L x)
    (GeneralizedArtinMap.fromFrobenius K L) (GeneralizedArtinMap.fromFrobenius F M)
    n (enlarge h hm) h' ⟨a,ha⟩).symm
end NumberField.NFReciprocity
