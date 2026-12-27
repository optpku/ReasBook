/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch14.Theorem_14_47_Support
public import NumberFields_Keune_2023.Ch14.Proposition_14_44_Restriction
public import NumberFields_Keune_2023.Ch13.Proposition_13_120

@[expose] public noncomputable section
universe u
open scoped NumberField nonZeroDivisors IsMulCommutative Pointwise
open IsDedekindDomain
namespace NumberField.NFReciprocity
open Modulus NFChange ArtinAtModulus
set_option backward.isDefEq.respectTransparency false
variable {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L] [FiniteDimensional K L]

open IntermediateField
variable [IsAbelianGalois K L]
set_option maxHeartbeats 2000000 in
open scoped Classical in
lemma initial (K L : Type u) [Field K] [Field L] [NumberField K] [NumberField L]
    [Algebra K L] [FiniteDimensional K L] [IsAbelianGalois K L] :
    ∃ m : Modulus K, m.IsRamificationModulus L := by
  obtain ⟨r,hr⟩ := NFHasse.ramified_support K L
  let s := r.filter (fun p => ¬ Algebra.IsUnramifiedIn (𝓞 L) p.asIdeal)
  let I := ∏ p ∈ s, p.asIdeal
  have hI : I ≠ ⊥ := Finset.prod_ne_zero_iff.mpr fun p _ => p.ne_bot
  refine ⟨⟨I,hI,{v | ¬ v.IsUnramifiedIn L}⟩,fun p => ?_,fun _ => Iff.rfl⟩
  rw [finiteExponent_pos_iff_dvd]
  change p.asIdeal ∣ I ↔ _
  unfold I
  rw [p.prime.dvd_finsetProd_iff]
  constructor
  · rintro ⟨q,hq,hd⟩
    have e : p = q := HeightOneSpectrum.ext (q.isMaximal.eq_of_le p.isPrime.ne_top
      (Ideal.dvd_iff_le.mp hd)).symm
    rw [e]
    exact (Finset.mem_filter.mp hq).2
  · exact fun hp => ⟨p,Finset.mem_filter.mpr ⟨hr p hp,hp⟩,dvd_refl _⟩

lemma arch_down (E : IntermediateField K L) (v : InfinitePlace K)
    (h : v.IsUnramifiedIn L) : v.IsUnramifiedIn E := by
  intro w hw
  obtain ⟨u,rfl⟩ := InfinitePlace.comap_surjective (K := L) w
  rw [← InfinitePlace.comap_comp,← IsScalarTower.algebraMap_eq K E L] at hw
  exact (h u hw).comap_algHom E.val

set_option maxHeartbeats 2000000 in
open scoped Classical in
lemma abelian (K L : Type u) [Field K] [Field L] [NumberField K] [NumberField L]
    [Algebra K L] [FiniteDimensional K L] [IsAbelianGalois K L]
    (hcyc : ∀ (E : Type u) [Field E] [NumberField E] [Algebra K E]
      [FiniteDimensional K E] [IsAbelianGalois K E] [IsCyclic Gal(E/K)],
      ∃ m : Modulus K, m.IsRamificationModulus E ∧ m.IsArtinMapFor E (full K E)) :
    ∃ m : Modulus K, m.IsRamificationModulus L ∧ m.IsArtinMapFor L (full K L) := by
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

  choose μ hμ using fun i => hcyc (E i)
  obtain ⟨m₀,h₀⟩ := initial K L
  let m := m₀ ⊔ Finset.univ.sup μ
  have he (t : Finset ι) : (m₀ ⊔ t.sup μ).IsRamificationModulus L := by
    induction t using Finset.induction_on with
    | empty => simpa using h₀
    | @insert i s his ih =>
      rw [Finset.sup_insert,sup_left_comm]
      constructor
      · intro p
        rw [finiteExponent_sup_eq,lt_max_iff,(hμ i).1.1 p,ih.1 p]
        exact or_iff_right_of_imp (mt (isUnramifiedIn_intermediateField_of_isUnramifiedIn (E i) p))
      · intro v
        rw [infinitePart_sup,Set.mem_union,(hμ i).1.2 v,ih.2 v]
        exact or_iff_right_of_imp (mt (arch_down (E i) v))
  have hm : ContainsRamifiedPrimes m L := fun p hp =>
    (finiteExponent_pos_iff_dvd _ _).mp (((he Finset.univ).1 p).mpr hp)
  have hle (i : ι) : μ i ≤ m :=
    (Finset.le_sup (f := μ) (Finset.mem_univ i)).trans le_sup_right
  refine ⟨m,he Finset.univ,full_artin m hm ?_⟩
  intro J ha
  let a : m.coprimeSubgroup := ⟨J,NFRay.ray_coprime m ha⟩
  let b : unramifiedIdealGroup K L := ⟨J,coprimeSubgroup_le_unramifiedIdealGroup m hm a.property⟩
  change full K L b.val = 1
  rw [NFCyclo.canonical]
  apply e.injective
  rw [map_one]
  funext i
  change f i (canonicalArtinMap (K := K) (L := L) b) = 1
  let bi : unramifiedIdealGroup K (E i) :=
    Subgroup.inclusion (unramifiedIdealGroup_le_intermediateField (E i)) b
  let ai : (μ i).coprimeSubgroup :=
    ⟨a.1, Modulus.coprimeSubgroup_le ((Modulus.le_iff_dvd _ _).mp (hle i)) a.2⟩
  have hai := (Subgroup.map_mono (oneModSubgroup_antitone_of_le (hle i)) : m.raySubgroup ≤ (μ i).raySubgroup) ha
  have hi := (hμ i).2.1.2 hai
  have hk : canonicalArtinMap (K := K) (L := E i) bi = 1 := (NFCyclo.canonical bi).symm.trans hi
  rw [canonicalArtinMap_restrict_intermediateField] at hk
  have hk' : canonicalArtinMap (K := K) (L := L) b ∈
      (AlgEquiv.restrictNormalHom (E i)).ker := hk
  rw [IntermediateField.restrictNormalHom_ker] at hk'
  change canonicalArtinMap (K := K) (L := L) b ∈
    (IntermediateField.fixedField (f i).ker).fixingSubgroup at hk'
  rw [IntermediateField.fixingSubgroup_fixedField] at hk'
  exact hk'

end NumberField.NFReciprocity
