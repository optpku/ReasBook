/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch13.Remark_13_113
public import NumberFields_Keune_2023.Ch13.Lemma_13_118
public import NumberFields_Keune_2023.Ch13.Proposition_13_25_ProjectiveSystem
public import NumberFields_Keune_2023.Ch13.Definition_13_53_RayCharacterBase
public import Mathlib.GroupTheory.FiniteAbelian.Basic
public import Mathlib.RingTheory.DedekindDomain.Different
public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic

/-! # Proposition 13.55 · Keune, *Number Fields* -/

@[expose] public section

open scoped NumberField nonZeroDivisors IsMulCommutative
open IsDedekindDomain
open IntermediateField

universe u

namespace NumberField.ArtinAtModulus

variable {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
  [FiniteDimensional K L] [IsAbelianGalois K L]

/-- The relative different contracts to a nonzero ideal of the base containing all ramified
finite prime divisors. -/
private theorem exists_ramified_modulus : ∃ m : Modulus K, ContainsRamifiedPrimes m L := by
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

private theorem ray_antitone {m n : Modulus K} (h : m ≤ n) :
    n.raySubgroup ≤ m.raySubgroup := Subgroup.map_mono (Modulus.oneModSubgroup_antitone_of_le h)

private theorem generalizedArtinMap_eq_canonical (Φ : GeneralizedArtinMap K L) :
    Φ.toFun = (canonicalGeneralizedArtinMap (K := K) (L := L)).toFun :=
  (generalizedArtinMap_exists_unique K L).unique Φ.map_primeIdealUnit
    (canonicalGeneralizedArtinMap (K := K) (L := L)).map_primeIdealUnit

theorem exists_artinModulus_of_exists_cyclic
    (K : Type u) [Field K] [NumberField K]
    (hcyc : ∀ (E : Type u) [Field E] [NumberField E] [Algebra K E]
      [FiniteDimensional K E] [IsAbelianGalois K E] [IsCyclic Gal(E/K)]
      (Φ : GeneralizedArtinMap K E), ∃ m : Modulus K, IsArtinModulusFor Φ m)
    (L : Type u) [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsAbelianGalois K L]
    (Φ : GeneralizedArtinMap K L) :
    ∃ m : Modulus K, IsArtinModulusFor Φ m := by
  classical
  obtain ⟨ι, hι, n, hn, ⟨e⟩⟩ := CommGroup.equiv_prod_multiplicative_zmod_of_finite Gal(L/K)
  letI := hι
  let f (i : ι) : Gal(L/K) →* Multiplicative (ZMod (n i)) :=
    { toFun := fun g => e g i
      map_one' := congrFun e.map_one i
      map_mul' := fun a b => congrFun (e.map_mul a b) i }
  have hf (i : ι) : Function.Surjective (f i) := by
    intro z
    refine ⟨e.symm (Function.update 1 i z), ?_⟩
    change e (e.symm (Function.update 1 i z)) i = z
    simp
  let E (i : ι) : IntermediateField K L := IntermediateField.fixedField (f i).ker
  letI (i : ι) : IsCyclic Gal(E i/K) :=
    let q := QuotientGroup.liftEquiv (f i).ker (hf i) rfl
    isCyclic_of_surjective (q.symm.trans (IsGalois.normalAutEquivQuotient (f i).ker))
      (q.symm.trans (IsGalois.normalAutEquivQuotient (f i).ker)).surjective
  have hmod (i : ι) : ∃ m : Modulus K,
      IsArtinModulusFor (canonicalGeneralizedArtinMap (K := K) (L := E i)) m := by
    exact hcyc (E i) (canonicalGeneralizedArtinMap (K := K) (L := E i))
  choose μ hμ using hmod
  obtain ⟨m₀, hm₀⟩ := exists_ramified_modulus (K := K) (L := L)
  let m := m₀ ⊔ Finset.univ.sup μ
  have hm : ContainsRamifiedPrimes m L := by
    intro p hp
    have h₁ := hm₀ p hp
    have h₂ : m₀.finitePart ∣ m.finitePart := (show m₀ ≤ m from le_sup_left).1
    exact h₁.trans h₂
  have hle (i : ι) : μ i ≤ m :=
    (Finset.le_sup (f := μ) (Finset.mem_univ i)).trans le_sup_right
  refine ⟨m, hm, ?_⟩
  intro a ha
  let b : unramifiedIdealGroup K L :=
    Subgroup.inclusion (coprimeSubgroup_le_unramifiedIdealGroup m hm) a
  have heq : restrictedArtinMap Φ m hm a =
      canonicalArtinMap (K := K) (L := L) b := by
    change (Abelianization.equivOfComm (H := Gal(L/K))).symm (Φ.toFun b) =
      (Abelianization.equivOfComm (H := Gal(L/K))).symm
        ((canonicalGeneralizedArtinMap (K := K) (L := L)).toFun b)
    rw [generalizedArtinMap_eq_canonical Φ]
  rw [heq]
  apply e.injective
  rw [map_one]
  funext i
  change f i (canonicalArtinMap (K := K) (L := L) b) = 1
  let bi : unramifiedIdealGroup K (E i) :=
    Subgroup.inclusion (unramifiedIdealGroup_le_intermediateField (E i)) b
  let ai : (μ i).coprimeSubgroup :=
    ⟨a.1, Modulus.coprimeSubgroup_le ((Modulus.le_iff_dvd _ _).mp (hle i)) a.2⟩
  have hai := ray_antitone (hle i) ha
  have hi := (hμ i).choose_spec ai hai
  have hk : canonicalArtinMap (K := K) (L := E i) bi = 1 := hi
  rw [canonicalArtinMap_restrict_intermediateField] at hk
  have hk' : canonicalArtinMap (K := K) (L := L) b ∈
      (AlgEquiv.restrictNormalHom (E i)).ker := hk
  rw [IntermediateField.restrictNormalHom_ker] at hk'
  change canonicalArtinMap (K := K) (L := L) b ∈
    (IntermediateField.fixedField (f i).ker).fixingSubgroup at hk'
  rw [IntermediateField.fixingSubgroup_fixedField] at hk'
  exact hk'

end NumberField.ArtinAtModulus
