/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch13.Notation_13_110
public import NumberFields_Keune_2023.Ch13.Proposition_13_63
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.NumberTheory.RamificationInertia.Galois
public import Mathlib.NumberTheory.RamificationInertia.Unramified

/-! # Lemma 13.54 · Keune, *Number Fields* -/

@[expose] public section

open scoped NumberField nonZeroDivisors Pointwise IsMulCommutative
open IsDedekindDomain

universe u

namespace NumberField.ArtinAtModulus

section Transport

variable {K F L M : Type u} [Field K] [Field F] [Field L] [Field M]
  [NumberField K] [NumberField F] [NumberField L] [NumberField M]
  [Algebra K F] [Algebra K L] [Algebra F M] [Algebra L M] [Algebra K M]
  [IsScalarTower K F M] [IsScalarTower K L M]
  [FiniteDimensional K F] [FiniteDimensional K L] [FiniteDimensional F M]
  [IsAbelianGalois K L] [IsAbelianGalois F M]

set_option maxHeartbeats 1000000 in
/-- Frobenius restriction at primes: conjugating residue Frobenius along the two scalar towers
amounts to raising the bottom Frobenius to the residue degree of the intermediate prime. -/
private theorem arithFrob_restrict_pow
    (res : Gal(M/F) →* Gal(L/K))
    (hres : ∀ σ : Gal(M/F), ∀ x : L, algebraMap L M (res σ x) = σ (algebraMap L M x))
    (p : HeightOneSpectrum (𝓞 K)) (r : HeightOneSpectrum (𝓞 F))
    [r.asIdeal.LiesOver p.asIdeal] (hp : Algebra.IsUnramifiedIn (𝓞 L) p.asIdeal)
    (Q : Ideal.primesOver r.asIdeal (𝓞 M))
    (S : Ideal.primesOver p.asIdeal (𝓞 L)) [Q.val.LiesOver S.val]
    [Finite ((𝓞 M) ⧸ Q.val)] [Finite ((𝓞 L) ⧸ S.val)] :
    res (arithFrobAt (𝓞 F) Gal(M/F) Q.val) =
      arithFrobAt (𝓞 K) Gal(L/K) S.val ^ r.asIdeal.inertiaDeg (𝓞 K) := by
  letI : Module.Finite (𝓞 K) (𝓞 F) := IsIntegralClosure.finite (𝓞 K) K F (𝓞 F)
  letI : Module.Finite (𝓞 K) (𝓞 L) := IsIntegralClosure.finite (𝓞 K) K L (𝓞 L)
  letI : Module.Finite (𝓞 F) (𝓞 M) := IsIntegralClosure.finite (𝓞 F) F M (𝓞 M)
  let σ := arithFrobAt (𝓞 F) Gal(M/F) Q.val
  let τ := arithFrobAt (𝓞 K) Gal(L/K) S.val
  have hσ : IsArithFrobAt (𝓞 F) σ Q.val := IsArithFrobAt.arithFrobAt _ _ _
  have hτ : IsArithFrobAt (𝓞 K) τ S.val := IsArithFrobAt.arithFrobAt _ _ _
  have hr : Q.val.under (𝓞 F) = r.asIdeal := (show Q.val.LiesOver r.asIdeal from inferInstance).over.symm
  have hs : S.val.under (𝓞 K) = p.asIdeal := (show S.val.LiesOver p.asIdeal from inferInstance).over.symm
  have hcard : Nat.card ((𝓞 K) ⧸ p.asIdeal) ^ r.asIdeal.inertiaDeg (𝓞 K) =
      Nat.card ((𝓞 F) ⧸ r.asIdeal) := Ideal.cardQuot_pow_inertiaDeg p.asIdeal r.asIdeal
  have hτpow (n : ℕ) (x : 𝓞 L) :
      Ideal.Quotient.mk S.val ((τ ^ n) • x) =
        (Ideal.Quotient.mk S.val x) ^ (Nat.card ((𝓞 K) ⧸ p.asIdeal) ^ n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', mul_smul]
      change Ideal.Quotient.mk S.val (τ • ((τ ^ n) • x)) = _
      have h := hτ.mk_apply ((τ ^ n) • x)
      change Ideal.Quotient.mk S.val (τ • ((τ ^ n) • x)) =
        Ideal.Quotient.mk S.val ((τ ^ n) • x) ^ Nat.card ((𝓞 K) ⧸ S.val.under (𝓞 K)) at h
      rw [h, hs, ih, ← pow_mul, pow_succ]
  have hres' (x : 𝓞 L) : Ideal.Quotient.mk S.val (res σ • x) =
      (Ideal.Quotient.mk S.val x) ^ Nat.card ((𝓞 F) ⧸ r.asIdeal) := by
    rw [← map_pow, Ideal.Quotient.eq]
    rw [show S.val = Q.val.under (𝓞 L) from (show Q.val.LiesOver S.val from inferInstance).over]
    change algebraMap (𝓞 L) (𝓞 M) (res σ • x - x ^ Nat.card ((𝓞 F) ⧸ r.asIdeal)) ∈ Q.val
    have hc : algebraMap (𝓞 L) (𝓞 M) (res σ • x) = σ • algebraMap (𝓞 L) (𝓞 M) x := by
      apply RingOfIntegers.coe_injective
      exact hres σ (x : L)
    rw [map_sub, map_pow, hc]
    have h := hσ (algebraMap (𝓞 L) (𝓞 M) x)
    change σ • algebraMap (𝓞 L) (𝓞 M) x - (algebraMap (𝓞 L) (𝓞 M) x) ^
      Nat.card ((𝓞 F) ⧸ Q.val.under (𝓞 F)) ∈ Q.val at h
    rw [hr] at h
    exact h
  let n := r.asIdeal.inertiaDeg (𝓞 K)
  have hn (x : 𝓞 L) : (res σ) • x - (τ ^ n) • x ∈ S.val := by
    apply Ideal.Quotient.eq.mp
    rw [hres', hτpow, hcard]
  have hmem : res σ * (τ ^ n)⁻¹ ∈ S.val.inertia Gal(L/K) := by
    intro x
    simpa [mul_smul] using hn ((τ ^ n)⁻¹ • x)
  have hIn : Nat.card (S.val.inertia Gal(L/K)) = 1 :=
    (Ideal.card_inertia_eq_ramificationIdxIn (G := Gal(L/K)) p.asIdeal S.val).trans
      ((Ideal.ramificationIdxIn_eq_ramificationIdx p.asIdeal S.val Gal(L/K)).trans
        (hp.ramificationIdx_eq_one (show S.val.LiesOver p.asIdeal from inferInstance)))
  rw [Subgroup.eq_bot_of_card_eq _ hIn, Subgroup.mem_bot] at hmem
  exact mul_inv_eq_one.mp hmem

set_option maxHeartbeats 1200000 in
/-- Transfer by norm at coprime ideals, whenever the restriction map on the Galois groups
commutes with the given embeddings. This also includes the tower case. -/
theorem restrictedArtinMap_norm_of_compatible_restriction
    (res : Gal(M/F) →* Gal(L/K))
    (hres : ∀ σ : Gal(M/F), ∀ x : L, algebraMap L M (res σ x) = σ (algebraMap L M x))
    (Φ : GeneralizedArtinMap K L) (Ψ : GeneralizedArtinMap F M)
    (m : Modulus K) (hm : ContainsRamifiedPrimes m L)
    (hm' : ContainsRamifiedPrimes (m.induce F) M)
    (a : (m.induce F).coprimeSubgroup) :
    res (restrictedArtinMap Ψ (m.induce F) hm' a) =
      restrictedArtinMap Φ m hm (m.normHom F a) := by
  classical
  let T := (m.induce F).coprimeSubgroup
  let A := res.comp (restrictedArtinMap Ψ (m.induce F) hm')
  let B := (restrictedArtinMap Φ m hm).comp (m.normHom F)
  let H := (A.eqLocus B).map T.subtype
  have ha : a.val ∈ H := by
    apply fractionalIdeal_mem_of_prime_factors
    intro r hr
    have hrM : ¬ r.asIdeal ∣ (m.induce F).finitePart := by
      intro hd
      exact hr (a.property r ((Modulus.finiteExponent_pos_iff_dvd _ _).mpr hd))
    let p : HeightOneSpectrum (𝓞 K) := ⟨r.asIdeal.comap (algebraMap (𝓞 K) (𝓞 F)),
      Ideal.comap_isPrime _ r.asIdeal, Ideal.IsIntegral.comap_ne_bot (𝓞 K) r.ne_bot⟩
    haveI : r.asIdeal.LiesOver p.asIdeal := ⟨rfl⟩
    haveI : r.asIdeal.IsMaximal := r.isMaximal
    haveI : p.asIdeal.IsMaximal := p.isMaximal
    have hpM : ¬ p.asIdeal ∣ m.finitePart := by
      intro hd
      apply hrM
      rw [Ideal.dvd_iff_le, Modulus.induce_finitePart, Ideal.map_le_iff_le_comap]
      exact Ideal.dvd_iff_le.mp hd
    have hp : Algebra.IsUnramifiedIn (𝓞 L) p.asIdeal := by
      by_contra h
      exact hpM (hm p h)
    have hr' : Algebra.IsUnramifiedIn (𝓞 M) r.asIdeal := by
      by_contra h
      exact hrM (hm' r h)
    have hrC : HeightOneSpectrum.primeIdealUnit F r ∈ T := by
      intro q hq
      change FractionalIdeal.count F q (r.asIdeal : FractionalIdeal (𝓞 F)⁰ F) = 0
      exact FractionalIdeal.count_maximal_coprime F q
        (fun h => hrM (h ▸ (Modulus.finiteExponent_pos_iff_dvd _ _).mp hq))
    have hpC : HeightOneSpectrum.primeIdealUnit K p ∈ m.coprimeSubgroup := by
      intro q hq
      change FractionalIdeal.count K q (p.asIdeal : FractionalIdeal (𝓞 K)⁰ K) = 0
      exact FractionalIdeal.count_maximal_coprime K q
        (fun h => hpM (h ▸ (Modulus.finiteExponent_pos_iff_dvd _ _).mp hq))
    let rU : T := ⟨HeightOneSpectrum.primeIdealUnit F r, hrC⟩
    let pU : m.coprimeSubgroup := ⟨HeightOneSpectrum.primeIdealUnit K p, hpC⟩
    refine ⟨rU, ?_, rfl⟩
    have hN : m.normHom F rU = pU ^ r.asIdeal.inertiaDeg (𝓞 K) := by
      apply Subtype.ext
      apply Units.ext
      change (relNorm K F (Units.mk0 (r.asIdeal : FractionalIdeal (𝓞 F)⁰ F) (by simpa using r.ne_bot))).val =
        ((HeightOneSpectrum.primeIdealUnit K p) ^ r.asIdeal.inertiaDeg (𝓞 K)).val
      rw [relNorm_coeIdeal K F r.asIdeal r.ne_bot,
        Ideal.relNorm_eq_pow_of_isMaximal r.asIdeal p.asIdeal, FractionalIdeal.coeIdeal_pow,
        Units.val_pow_eq_pow_val]
      rfl
    letI : Module.Finite (𝓞 K) (𝓞 L) := IsIntegralClosure.finite (𝓞 K) K L (𝓞 L)
    letI : Module.Finite (𝓞 F) (𝓞 M) := IsIntegralClosure.finite (𝓞 F) F M (𝓞 M)
    letI : FaithfulSMul (𝓞 K) (𝓞 L) := FaithfulSMul.of_field_isFractionRing (𝓞 K) (𝓞 L) K L
    letI : FaithfulSMul (𝓞 F) (𝓞 M) := FaithfulSMul.of_field_isFractionRing (𝓞 F) (𝓞 M) F M
    obtain ⟨Q⟩ := Ideal.nonempty_primesOver (S := 𝓞 M) r.asIdeal
    let s : Ideal (𝓞 L) := Q.val.under (𝓞 L)
    letI : s.IsPrime := inferInstanceAs ((Q.val.under (𝓞 L)).IsPrime)
    letI : Q.val.LiesOver s := ⟨rfl⟩
    letI : Q.val.LiesOver p.asIdeal := Ideal.LiesOver.trans Q.val r.asIdeal p.asIdeal
    letI : s.LiesOver p.asIdeal := Ideal.LiesOver.tower_bot Q.val s p.asIdeal
    let S : Ideal.primesOver p.asIdeal (𝓞 L) := ⟨s,inferInstance,inferInstance⟩
    letI : Finite ((𝓞 M) ⧸ Q.val) := Ring.HasFiniteQuotients.finiteQuotient
      (Ideal.ne_bot_of_liesOver_of_ne_bot r.ne_bot Q.val)
    letI : Finite ((𝓞 L) ⧸ s) := Ring.HasFiniteQuotients.finiteQuotient
      (Ideal.ne_bot_of_liesOver_of_ne_bot p.ne_bot s)
    change res (restrictedArtinMap Ψ (m.induce F) hm' rU) =
      restrictedArtinMap Φ m hm (m.normHom F rU)
    rw [hN, map_pow]
    change res (abelianIdealArtinMap Ψ ⟨_,primeIdealUnit_mem_unramifiedIdealGroup F M hr'⟩) =
      (abelianIdealArtinMap Φ ⟨_,primeIdealUnit_mem_unramifiedIdealGroup K L hp⟩) ^
        r.asIdeal.inertiaDeg (𝓞 K)
    rw [abelianIdealArtinMap_apply_prime _ r hr' Q, abelianIdealArtinMap_apply_prime _ p hp S]
    exact arithFrob_restrict_pow res hres p r hp Q S
  obtain ⟨b,hb,h⟩ := ha
  exact (Subtype.ext h : b = a) ▸ hb

end Transport

theorem restrictedArtinMap_baseChange_norm
    (K M : Type u) [Field K] [Field M] [NumberField K] [NumberField M] [Algebra K M]
    (K' L : IntermediateField K M) (hcompositum : K' ⊔ L = ⊤)
    [IsAbelianGalois K L] [IsAbelianGalois K' M]
    (Φ : GeneralizedArtinMap K L) (Ψ : GeneralizedArtinMap K' M)
    (m : Modulus K) (hm : ContainsRamifiedPrimes m L)
    (hm' : ContainsRamifiedPrimes (m.induce K') M)
    (a : (m.induce K').coprimeSubgroup) :
    AlgEquiv.restrictNormalHom L ((restrictedArtinMap Ψ (m.induce K') hm' a).restrictScalars K) =
      restrictedArtinMap Φ m hm (m.normHom K' a) := by
  let res : Gal(M/K') →* Gal(L/K) := (AlgEquiv.restrictNormalHom L).comp (AlgEquiv.restrictScalarsHom K)
  exact restrictedArtinMap_norm_of_compatible_restriction (K := K) (F := K') (L := L) (M := M) res
    (fun σ x => AlgEquiv.restrictNormalHom_apply L (σ.restrictScalars K) x)
    Φ Ψ m hm hm' a

end NumberField.ArtinAtModulus
