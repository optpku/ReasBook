/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch13.Definition_13_108
public import NumberFields_Keune_2023.Ch16.Remark_16_107_Characters
public import Mathlib.FieldTheory.Normal.Defs
public import NumberFields_Keune_2023.Ch15.Proposition_15_95_Frobenius
public import Mathlib.NumberTheory.RamificationInertia.Unramified
public import Mathlib.NumberTheory.RamificationInertia.Galois

/-! # Lemma 13.53 · Keune, *Number Fields* -/

@[expose] public section

open scoped NumberField nonZeroDivisors IsMulCommutative

open IsDedekindDomain

noncomputable section

universe u

namespace NumberField

variable {K : Type u} [Field K] [NumberField K]
variable {L : Type u} [Field L] [NumberField L] [Algebra K L] [FiniteDimensional K L]
  [IsAbelianGalois K L]

theorem isUnramifiedIn_intermediateField_of_isUnramifiedIn (E : IntermediateField K L)
    (p : HeightOneSpectrum (𝓞 K)) (hp : Algebra.IsUnramifiedIn (𝓞 L) p.asIdeal) :
    Algebra.IsUnramifiedIn (𝓞 E) p.asIdeal := by
  letI : Module.Finite (𝓞 K) (𝓞 E) := IsIntegralClosure.finite (𝓞 K) K E (𝓞 E)
  letI : Module.Finite (𝓞 K) (𝓞 L) := IsIntegralClosure.finite (𝓞 K) K L (𝓞 L)
  letI : Module.Finite (𝓞 E) (𝓞 L) := IsIntegralClosure.finite (𝓞 E) E L (𝓞 L)
  rw [Algebra.isUnramifiedIn_iff_forall_ramificationIdx_eq_one]
  intro r hr hlo
  letI : r.IsPrime := hr
  letI : r.LiesOver p.asIdeal := hlo
  obtain ⟨⟨q,hq,hqr⟩⟩ := Ideal.nonempty_primesOver (S := 𝓞 L) r
  letI : q.IsPrime := hq
  letI : q.LiesOver r := hqr
  letI : q.LiesOver p.asIdeal := Ideal.LiesOver.trans q r p.asIdeal
  have he := hp.ramificationIdx_eq_one (𝔓 := q) inferInstance
  exact Nat.dvd_one.mp (he ▸ Ideal.ramificationIdx_below_dvd (R := 𝓞 K) r q)

set_option maxHeartbeats 600000 in

private theorem arithFrobAt_restrict_intermediateField (E : IntermediateField K L)
    (p : HeightOneSpectrum (𝓞 K)) (hp : Algebra.IsUnramifiedIn (𝓞 L) p.asIdeal)
    (q : Ideal.primesOver p.asIdeal (𝓞 L)) [Finite ((𝓞 L) ⧸ q.1)]
    [Finite ((𝓞 E) ⧸ q.1.under (𝓞 E))] :
    AlgEquiv.restrictNormalHom E (arithFrobAt (𝓞 K) Gal(L/K) q.1) =
      arithFrobAt (𝓞 K) Gal(E/K) (q.1.under (𝓞 E)) := by
  letI : Module.Finite (𝓞 K) (𝓞 L) := IsIntegralClosure.finite (𝓞 K) K L (𝓞 L)
  letI : Module.Finite (𝓞 K) (𝓞 E) := IsIntegralClosure.finite (𝓞 K) K E (𝓞 E)
  letI : FaithfulSMul (𝓞 K) (𝓞 L) := FaithfulSMul.of_field_isFractionRing (𝓞 K) (𝓞 L) K L
  letI : FaithfulSMul (𝓞 K) (𝓞 E) := FaithfulSMul.of_field_isFractionRing (𝓞 K) (𝓞 E) K E
  let r : Ideal (𝓞 E) := q.1.under (𝓞 E)
  letI : r.IsPrime := inferInstanceAs ((q.1.under (𝓞 E)).IsPrime)
  letI : q.1.LiesOver r := ⟨rfl⟩
  letI : r.LiesOver p.asIdeal := Ideal.LiesOver.tower_bot q.1 r p.asIdeal
  have hpE := isUnramifiedIn_intermediateField_of_isUnramifiedIn E p hp
  let σ := arithFrobAt (𝓞 K) Gal(L/K) q.1
  let τ := AlgEquiv.restrictNormalHom E σ
  have hσ : IsArithFrobAt (𝓞 K) σ q.1 := IsArithFrobAt.arithFrobAt _ _ _
  have hτ : IsArithFrobAt (𝓞 K) τ r := by
    intro x
    change τ • x - x ^ Nat.card (𝓞 K ⧸ r.under (𝓞 K)) ∈ r
    change algebraMap (𝓞 E) (𝓞 L) (τ • x - x ^ Nat.card (𝓞 K ⧸ r.under (𝓞 K))) ∈ q.1
    have hcomm : algebraMap (𝓞 E) (𝓞 L) (τ • x) = σ • algebraMap (𝓞 E) (𝓞 L) x := by
      apply RingOfIntegers.coe_injective
      exact AlgEquiv.restrictNormalHom_apply E σ (x : E)
    rw [map_sub, hcomm, map_pow, show r.under (𝓞 K) = q.1.under (𝓞 K) from Ideal.under_under _]
    exact hσ _
  have hτ' : IsArithFrobAt (𝓞 K) (arithFrobAt (𝓞 K) Gal(E/K) r) r := IsArithFrobAt.arithFrobAt _ _ _
  letI : PerfectField p.asIdeal.ResidueField := by
    letI : Finite ((𝓞 K) ⧸ p.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient p.ne_bot
    letI : Field ((𝓞 K) ⧸ p.asIdeal) := Ideal.Quotient.field p.asIdeal
    letI : Finite p.asIdeal.ResidueField := Finite.of_surjective _ p.asIdeal.bijective_algebraMap_quotient_residueField.surjective
    infer_instance
  have hcard : Nat.card (r.inertia Gal(E/K)) = 1 :=
    (Ideal.card_inertia_eq_ramificationIdxIn (G := Gal(E/K)) p.asIdeal r).trans
      ((Ideal.ramificationIdxIn_eq_ramificationIdx p.asIdeal r Gal(E/K)).trans
        (hpE.ramificationIdx_eq_one (𝔓 := r) inferInstance))
  have hinertia : r.inertia Gal(E/K) = ⊥ := Subgroup.eq_bot_of_card_eq _ hcard
  have hmem := hτ.mul_inv_mem_inertia hτ'
  rw [hinertia, Subgroup.mem_bot] at hmem
  exact mul_inv_eq_one.mp hmem

set_option maxHeartbeats 600000 in

theorem artinMap_restrict_intermediateField_primeIdealUnit (𝔪 : Modulus K)
    (E : IntermediateField K L) (φL : (FractionalIdeal (𝓞 K)⁰ K)ˣ →* Gal(L/K))
    (φE : (FractionalIdeal (𝓞 K)⁰ K)ˣ →* Gal(E/K))
    (hφL : 𝔪.IsArtinMapFor L φL) (hφE : 𝔪.IsArtinMapFor E φE)
    (𝔭 : HeightOneSpectrum (𝓞 K)) (h𝔭 : Algebra.IsUnramifiedIn (𝓞 L) 𝔭.asIdeal) :
    AlgEquiv.restrictNormalHom E (φL (HeightOneSpectrum.primeIdealUnit K 𝔭)) =
      φE (HeightOneSpectrum.primeIdealUnit K 𝔭) := by
  letI : Module.Finite (𝓞 K) (𝓞 L) := IsIntegralClosure.finite (𝓞 K) K L (𝓞 L)
  letI : Module.Finite (𝓞 K) (𝓞 E) := IsIntegralClosure.finite (𝓞 K) K E (𝓞 E)
  letI : FaithfulSMul (𝓞 K) (𝓞 L) := FaithfulSMul.of_field_isFractionRing (𝓞 K) (𝓞 L) K L
  letI : FaithfulSMul (𝓞 K) (𝓞 E) := FaithfulSMul.of_field_isFractionRing (𝓞 K) (𝓞 E) K E
  obtain ⟨q⟩ := Ideal.nonempty_primesOver (S := 𝓞 L) 𝔭.asIdeal
  let r : Ideal (𝓞 E) := q.1.under (𝓞 E)
  letI : r.IsPrime := inferInstanceAs ((q.1.under (𝓞 E)).IsPrime)
  letI : q.1.LiesOver r := ⟨rfl⟩
  letI : r.LiesOver 𝔭.asIdeal := Ideal.LiesOver.tower_bot q.1 r 𝔭.asIdeal
  let r' : Ideal.primesOver 𝔭.asIdeal (𝓞 E) := ⟨r, inferInstance, inferInstance⟩
  letI : Finite ((𝓞 L) ⧸ q.1) := Ring.HasFiniteQuotients.finiteQuotient (Ideal.ne_bot_of_liesOver_of_ne_bot 𝔭.ne_bot q.1)
  letI : Finite ((𝓞 E) ⧸ r) := Ring.HasFiniteQuotients.finiteQuotient (Ideal.ne_bot_of_liesOver_of_ne_bot 𝔭.ne_bot r)
  have hpE := isUnramifiedIn_intermediateField_of_isUnramifiedIn E 𝔭 h𝔭
  have hL := (hφL.2.2 𝔭 h𝔭).trans (generalizedFrobenius_eq_arithFrobAt K L 𝔭 q)
  have hE := (hφE.2.2 𝔭 hpE).trans (generalizedFrobenius_eq_arithFrobAt K E 𝔭 r')
  have eL := (Abelianization.equivOfComm (H := Gal(L/K))).injective hL
  have eE := (Abelianization.equivOfComm (H := Gal(E/K))).injective hE
  rw [eL,eE]
  exact arithFrobAt_restrict_intermediateField E 𝔭 h𝔭 q

theorem artinMap_restrict_intermediateField (𝔪 : Modulus K) (E : IntermediateField K L)
    (φL : (FractionalIdeal (𝓞 K)⁰ K)ˣ →* Gal(L/K))
    (φE : (FractionalIdeal (𝓞 K)⁰ K)ˣ →* Gal(E/K))
    (hφL : 𝔪.IsArtinMapFor L φL) (hφE : 𝔪.IsArtinMapFor E φE) :
    (AlgEquiv.restrictNormalHom E).comp (φL.comp (unramifiedIdealGroup K L).subtype) =
      φE.comp (unramifiedIdealGroup K L).subtype := by
  let F := (AlgEquiv.restrictNormalHom E).comp φL
  have hc : unramifiedIdealGroup K L ≤ F.eqLocus φE := by
    rw [unramifiedIdealGroup_closure]
    apply (Subgroup.closure_le _).mpr
    rintro a ⟨p,hp,rfl⟩
    exact artinMap_restrict_intermediateField_primeIdealUnit 𝔪 E φL φE hφL hφE p hp
  apply MonoidHom.ext
  intro a
  exact hc a.2

theorem artinMap_restrict_intermediateField_apply (𝔪 : Modulus K) (E : IntermediateField K L)
    (φL : (FractionalIdeal (𝓞 K)⁰ K)ˣ →* Gal(L/K))
    (φE : (FractionalIdeal (𝓞 K)⁰ K)ˣ →* Gal(E/K))
    (hφL : 𝔪.IsArtinMapFor L φL) (hφE : 𝔪.IsArtinMapFor E φE)
    (𝔞 : unramifiedIdealGroup K L) :
    AlgEquiv.restrictNormalHom E (φL (𝔞 : (FractionalIdeal (𝓞 K)⁰ K)ˣ)) =
      φE (𝔞 : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :=
  DFunLike.congr_fun (artinMap_restrict_intermediateField 𝔪 E φL φE hφL hφE) 𝔞

theorem unramifiedIdealGroup_le_intermediateField (E : IntermediateField K L) :
    unramifiedIdealGroup K L ≤ unramifiedIdealGroup K E := by
  intro a ha p hp
  exact ha p (fun h => hp (isUnramifiedIn_intermediateField_of_isUnramifiedIn E p h))

set_option maxHeartbeats 600000 in
-- Elaborate the induced Galois actions on both rings of integers.

theorem canonicalArtinMap_restrict_intermediateField (E : IntermediateField K L)
    (a : unramifiedIdealGroup K L) :
    ArtinAtModulus.canonicalArtinMap (K := K) (L := E)
        (Subgroup.inclusion (unramifiedIdealGroup_le_intermediateField E) a) =
      AlgEquiv.restrictNormalHom E (ArtinAtModulus.canonicalArtinMap (K := K) (L := L) a) := by
  let A := (ArtinAtModulus.canonicalArtinMap (K := K) (L := E)).comp
    (Subgroup.inclusion (unramifiedIdealGroup_le_intermediateField E))
  let B := (AlgEquiv.restrictNormalHom E).comp (ArtinAtModulus.canonicalArtinMap (K := K) (L := L))
  let S := A.eqLocus B
  have hS : unramifiedIdealGroup K L ≤ S.map (unramifiedIdealGroup K L).subtype := by
    refine (unramifiedIdealGroup_closure K L).trans_le ((Subgroup.closure_le _).mpr ?_)
    rintro _ ⟨p,hp,rfl⟩
    refine ⟨⟨_,primeIdealUnit_mem_unramifiedIdealGroup K L hp⟩,?_,rfl⟩
    letI : Module.Finite (𝓞 K) (𝓞 L) := IsIntegralClosure.finite (𝓞 K) K L (𝓞 L)
    letI : Module.Finite (𝓞 K) (𝓞 E) := IsIntegralClosure.finite (𝓞 K) K E (𝓞 E)
    letI : FaithfulSMul (𝓞 K) (𝓞 L) := FaithfulSMul.of_field_isFractionRing (𝓞 K) (𝓞 L) K L
    letI : FaithfulSMul (𝓞 K) (𝓞 E) := FaithfulSMul.of_field_isFractionRing (𝓞 K) (𝓞 E) K E
    obtain ⟨q⟩ := Ideal.nonempty_primesOver (S := 𝓞 L) p.asIdeal
    let r : Ideal (𝓞 E) := q.1.under (𝓞 E)
    letI : r.IsPrime := inferInstanceAs ((q.1.under (𝓞 E)).IsPrime)
    letI : q.1.LiesOver r := ⟨rfl⟩
    letI : r.LiesOver p.asIdeal := Ideal.LiesOver.tower_bot q.1 r p.asIdeal
    let r' : Ideal.primesOver p.asIdeal (𝓞 E) := ⟨r,inferInstance,inferInstance⟩
    letI : Finite ((𝓞 L) ⧸ q.1) := Ring.HasFiniteQuotients.finiteQuotient (Ideal.ne_bot_of_liesOver_of_ne_bot p.ne_bot q.1)
    letI : Finite ((𝓞 E) ⧸ r) := Ring.HasFiniteQuotients.finiteQuotient (Ideal.ne_bot_of_liesOver_of_ne_bot p.ne_bot r)
    have hpE := isUnramifiedIn_intermediateField_of_isUnramifiedIn E p hp
    change ArtinAtModulus.abelianIdealArtinMap ArtinAtModulus.canonicalGeneralizedArtinMap
      ⟨_,primeIdealUnit_mem_unramifiedIdealGroup K E hpE⟩ =
      AlgEquiv.restrictNormalHom E (ArtinAtModulus.abelianIdealArtinMap ArtinAtModulus.canonicalGeneralizedArtinMap
        ⟨_,primeIdealUnit_mem_unramifiedIdealGroup K L hp⟩)
    rw [ArtinAtModulus.abelianIdealArtinMap_apply_prime _ p hpE r',
      ArtinAtModulus.abelianIdealArtinMap_apply_prime _ p hp q]
    exact (arithFrobAt_restrict_intermediateField E p hp q).symm
  obtain ⟨z,hz,heq⟩ := hS a.property
  exact (Subtype.ext heq : z = a) ▸ hz

end NumberField
