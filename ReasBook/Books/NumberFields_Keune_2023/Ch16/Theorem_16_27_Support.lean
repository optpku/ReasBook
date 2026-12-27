/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch15.Theorem_15_78
public import NumberFields_Keune_2023.Ch15.Theorem_15_81_ConductorUnits

@[expose] public noncomputable section
universe u
open scoped NumberField nonZeroDivisors IsMulCommutative Pointwise WithZero
open IsDedekindDomain Filter Topology Module
namespace NumberField.NFResidue
set_option backward.isDefEq.respectTransparency false
variable {K L : Type u} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
open Modulus Modulus.NFLocalRay NFImage NFChange NFHasse NFReciprocity NFLocal NFIndex NFExist
open InfinitePlace MulAction
variable [FiniteDimensional K L] [IsAbelianGalois K L]

set_option maxHeartbeats 1800000 in
open scoped Classical in
/-- A modulus containing the divisor of a, with infinite part exactly
the ramified places. The Artin map is the same one on the larger ray. -/
lemma common_modulus (L : Type u) [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsAbelianGalois K L] (a : Kˣ) :
    ∃ (m : Modulus K) (s : Finset (HeightOneSpectrum (𝓞 K))),
      m.IsArtinMapFor L (full K L) ∧
      (∀ v, v ∈ m.infinitePart ↔ ¬ v.IsUnramifiedIn L) ∧
      (∀ p, 0 < m.finiteExponent p ↔ p ∈ s) ∧
      (∀ p ∉ s, Algebra.IsUnramifiedIn (𝓞 L) p.asIdeal) ∧
      outside s (toPrincipalIdeal (𝓞 K) K a) = 1 := by
  obtain ⟨n,hr,hn⟩ := ram_level K L
  let t := (FractionalIdeal.countEquiv K (toPrincipalIdeal (𝓞 K) K a)).toAdd.support
  let m : Modulus K :=
    ⟨n.finitePart * ∏ p ∈ t, p.asIdeal,
      mul_ne_zero n.finitePart_ne_bot (Finset.prod_ne_zero_iff.mpr fun p _ => p.ne_bot),
      n.infinitePart⟩
  have h : n ≤ m := ⟨dvd_mul_right _ _, Set.Subset.rfl⟩
  let s := (exponentSupport_finite m).toFinset
  have hs (p) : 0 < m.finiteExponent p ↔ p ∈ s :=
    (exponentSupport_finite m).mem_toFinset.symm
  refine ⟨m,s,⟨⟨enlarge h hn.1.1,(Subgroup.map_mono
    (oneModSubgroup_antitone_of_le h)).trans hn.1.2⟩,hn.2⟩,hr.2,hs,?_,?_⟩
  · intro p hp
    by_contra hu
    apply hp
    exact (hs p).mp ((finiteExponent_pos_iff_dvd m p).mpr
      (dvd_trans ((finiteExponent_pos_iff_dvd n p).mp ((hr.1 p).mpr hu)) h.1))
  · apply (discarded _ s).mpr
    intro p hp
    apply (hs p).mp
    apply (finiteExponent_pos_iff_dvd m p).mpr
    exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun q => q.asIdeal) hp) _

set_option maxHeartbeats 1800000 in
lemma good_unit (p : HeightOneSpectrum (𝓞 K)) (hp : Algebra.IsUnramifiedIn (𝓞 L) p.asIdeal)
    (A : FiniteArtinSymbol K L p) (a : Kˣ)
    (hc : FractionalIdeal.count K p (toPrincipalIdeal (𝓞 K) K a) = 0) :
    A.toFun (Units.map (algebraMap K (p.adicCompletion K)) a) = 1 := by
  letI : Algebra.IsIntegral (𝓞 K) (𝓞 L) := IsIntegralClosure.isIntegral_algebra _ L
  letI : FaithfulSMul (𝓞 K) (𝓞 L) := FaithfulSMul.of_field_isFractionRing _ _ K L
  obtain ⟨Q⟩ := Ideal.nonempty_primesOver (S := 𝓞 L) p.asIdeal
  let q : HeightOneSpectrum (𝓞 L) := ⟨Q.val,Q.property.1,Ideal.ne_bot_of_mem_primesOver p.ne_bot Q.property⟩
  letI : q.asIdeal.LiesOver p.asIdeal := Q.property.2
  obtain ⟨b,hb,hb'⟩ := HeightOneSpectrum.exists_adicCompletion_algebra (K := K) (L := L) p q
  letI := Modulus.NFLocalRay.local_finite p q
  apply norm_kernel p q A.toFun A.isArtin
  apply (isUnramifiedIn_iff_completionUnits_le_normGroup p q).mp hp
  rw [HeightOneSpectrum.adicCompletionIntegers.mem_units_iff_valued_eq_one]
  change Valued.v (algebraMap K (p.adicCompletion K) (a:K)) = 1
  exact (show Valued.v (algebraMap K (p.adicCompletion K) (a:K)) =
    p.valuation K (a:K) from p.valuedAdicCompletion_eq_valuation' _).trans
    (by rw [valuation_toPrincipalIdeal,hc,neg_zero,WithZero.exp_zero])

set_option maxHeartbeats 1800000 in
open scoped Classical in
lemma support_bound (s : Finset (HeightOneSpectrum (𝓞 K)))
    (hu : ∀ p ∉ s, Algebra.IsUnramifiedIn (𝓞 L) p.asIdeal)
    (A : ∀ p : HeightOneSpectrum (𝓞 K), FiniteArtinSymbol K L p) (a : Kˣ)
    (ha : outside s (toPrincipalIdeal (𝓞 K) K a) = 1) :
    (Function.mulSupport fun p => (A p).toFun (Units.map (algebraMap K (p.adicCompletion K)) a)) ⊆
      (s : Set (HeightOneSpectrum (𝓞 K))) := by
  intro p hp
  by_contra h
  apply hp
  apply good_unit p (hu p h)
  exact (Finsupp.notMem_support_iff.mp (fun hx => h ((discarded _ s).mp ha hx)))

end NumberField.NFResidue
