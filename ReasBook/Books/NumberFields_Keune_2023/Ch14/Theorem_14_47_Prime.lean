/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch14.Theorem_14_47_Unramified
public import Mathlib.FieldTheory.Finite.Basic

@[expose] public noncomputable section
universe u
open scoped NumberField nonZeroDivisors IsMulCommutative Pointwise
open IsDedekindDomain
namespace NumberField.NFReciprocity
open Modulus NFChange ArtinAtModulus
set_option backward.isDefEq.respectTransparency false
variable {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L] [FiniteDimensional K L]

section
variable {K F L M : Type u} [Field K] [Field F] [Field L] [Field M]
  [NumberField K] [NumberField F] [NumberField L] [NumberField M]
  [Algebra K F] [Algebra K L] [Algebra F M] [Algebra L M] [Algebra K M]
  [IsScalarTower K F M] [IsScalarTower K L M]
  [FiniteDimensional K F] [FiniteDimensional K L] [FiniteDimensional F M]
  [IsAbelianGalois K L] [IsAbelianGalois F M]

set_option maxHeartbeats 1000000 in
/-- Frobenius restriction at primes: conjugating residue Frobenius along the two scalar towers
amounts to raising the bottom Frobenius to the residue degree of the intermediate prime. -/
lemma prime_transfer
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

set_option maxHeartbeats 2000000 in
lemma transport_prime
    (p : HeightOneSpectrum (𝓞 K)) (r : HeightOneSpectrum (𝓞 F))
    [r.asIdeal.LiesOver p.asIdeal] (hp : Algebra.IsUnramifiedIn (𝓞 L) p.asIdeal)
    (hr : Algebra.IsUnramifiedIn (𝓞 M) r.asIdeal) :
    AlgEquiv.restrictNormalHom L
      ((full F M (HeightOneSpectrum.primeIdealUnit F r)).restrictScalars K) =
      full K L (HeightOneSpectrum.primeIdealUnit K p) ^ r.asIdeal.inertiaDeg (𝓞 K) := by
  letI := p.isMaximal
  letI := r.isMaximal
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
  rw [NFCyclo.prime r hr Q,NFCyclo.prime p hp S]
  exact prime_transfer (K := K) (F := F) (L := L) (M := M)
    ((AlgEquiv.restrictNormalHom L).comp (AlgEquiv.restrictScalarsHom K))
    (fun σ x => (σ.restrictScalars K).restrictNormal_commutes L x) p r hp Q S
end

set_option maxHeartbeats 2000000 in
lemma split [IsAbelianGalois K L] (p : HeightOneSpectrum (𝓞 K))
    (hp : Algebra.IsUnramifiedIn (𝓞 L) p.asIdeal)
    (he : full K L (HeightOneSpectrum.primeIdealUnit K p) = 1)
    (q : HeightOneSpectrum (𝓞 L)) [q.asIdeal.LiesOver p.asIdeal] :
    q.asIdeal.inertiaDeg (𝓞 K) = 1 := by
  letI := p.isMaximal
  letI := q.isMaximal
  letI : Module.Finite (𝓞 K) (𝓞 L) := IsIntegralClosure.finite (𝓞 K) K L (𝓞 L)
  letI : FaithfulSMul (𝓞 K) (𝓞 L) := FaithfulSMul.of_field_isFractionRing (𝓞 K) (𝓞 L) K L
  letI : Finite ((𝓞 K) ⧸ p.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient p.ne_bot
  letI : Finite ((𝓞 L) ⧸ q.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient q.ne_bot
  letI := Fintype.ofFinite ((𝓞 K) ⧸ p.asIdeal)
  letI : Field ((𝓞 K) ⧸ p.asIdeal) := Ideal.Quotient.field _
  letI : Field ((𝓞 L) ⧸ q.asIdeal) := Ideal.Quotient.field _
  letI : Module.Finite ((𝓞 K) ⧸ p.asIdeal) ((𝓞 L) ⧸ q.asIdeal) :=
    Module.Finite.of_restrictScalars_finite (𝓞 K) _ _
  let Q : Ideal.primesOver p.asIdeal (𝓞 L) := ⟨q.asIdeal,inferInstance,inferInstance⟩
  rw [NFCyclo.prime p hp Q] at he
  have hfr : FiniteField.frobeniusAlgEquivOfAlgebraic ((𝓞 K) ⧸ p.asIdeal) ((𝓞 L) ⧸ q.asIdeal) = 1 := by
    ext y
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective y
    have hh := (IsArithFrobAt.arithFrobAt (𝓞 K) Gal(L/K) Q.val).mk_apply x
    change Ideal.Quotient.mk q.asIdeal (arithFrobAt (𝓞 K) Gal(L/K) Q.val • x) =
      Ideal.Quotient.mk q.asIdeal x ^ Nat.card ((𝓞 K) ⧸ q.asIdeal.under (𝓞 K)) at hh
    rw [he,one_smul,← q.asIdeal.over_def p.asIdeal,Nat.card_eq_fintype_card] at hh
    exact hh.symm
  rw [← Ideal.inertiaDeg'_eq_inertiaDeg p.asIdeal q.asIdeal,Ideal.inertiaDeg'_algebraMap,
    ← FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic,hfr,orderOf_one]
end NumberField.NFReciprocity
