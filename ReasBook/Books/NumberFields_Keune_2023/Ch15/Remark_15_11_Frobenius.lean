/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch15.Remark_15_11_Conjugation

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
lemma frobenius (e : K ≃+* F) (σ : L ≃+* M)
    (hs : ∀ x : K, σ (algebraMap K L x) = algebraMap F M (e x))
    (p : HeightOneSpectrum (𝓞 K)) (hp : Algebra.IsUnramifiedIn (𝓞 L) p.asIdeal) :
    conjugate e σ hs (full K L (HeightOneSpectrum.primeIdealUnit K p)) =
      full F M (HeightOneSpectrum.primeIdealUnit F (primes e p)) := by
  letI : Module.Finite (𝓞 K) (𝓞 L) := IsIntegralClosure.finite (𝓞 K) K L (𝓞 L)
  letI : Module.Finite (𝓞 F) (𝓞 M) := IsIntegralClosure.finite (𝓞 F) F M (𝓞 M)
  letI : FaithfulSMul (𝓞 K) (𝓞 L) := FaithfulSMul.of_field_isFractionRing _ _ K L
  letI : FaithfulSMul (𝓞 F) (𝓞 M) := FaithfulSMul.of_field_isFractionRing _ _ F M
  letI := p.isMaximal
  let r := primes e p
  letI := r.isMaximal
  let f := RingOfIntegers.mapRingEquiv e
  let g := RingOfIntegers.mapRingEquiv σ
  obtain ⟨Q⟩ := Ideal.nonempty_primesOver (S := 𝓞 L) p.asIdeal
  let P := Q.val.comap g.symm
  letI : P.IsPrime := Ideal.comap_isPrime _ _
  have hc := int_ring_comp e.symm σ.symm (by
    ext y
    change algebraMap K L (e.symm y) = σ.symm (algebraMap F M y)
    apply σ.injective
    rw [hs,e.apply_symm_apply,σ.apply_symm_apply])
  have hP : P.LiesOver r.asIdeal := by
    constructor
    change p.asIdeal.comap f.symm.toRingHom = (Q.val.comap g.symm.toRingHom).comap (algebraMap (𝓞 F) (𝓞 M))
    have hQ : p.asIdeal = Q.val.comap (algebraMap (𝓞 K) (𝓞 L)) := Q.val.over_def p.asIdeal
    conv => lhs; rw [hQ]
    rw [Ideal.comap_comap,Ideal.comap_comap]
    exact congrArg (Q.val.comap ·) hc
  let S : Ideal.primesOver r.asIdeal (𝓞 M) := ⟨P,inferInstance,hP⟩
  letI : Finite (𝓞 L ⧸ Q.val) := Ring.HasFiniteQuotients.finiteQuotient
    (Ideal.ne_bot_of_liesOver_of_ne_bot p.ne_bot Q.val)
  letI : Finite (𝓞 M ⧸ S.val) := Ring.HasFiniteQuotients.finiteQuotient
    (Ideal.ne_bot_of_liesOver_of_ne_bot r.ne_bot S.val)
  have hu := unram_prime e σ hs p hp
  rw [NFCyclo.prime p hp Q,NFCyclo.prime r hu S]
  let τ := arithFrobAt (𝓞 K) Gal(L/K) Q.val
  let ρ := arithFrobAt (𝓞 F) Gal(M/F) S.val
  have ha : Q.val.under (𝓞 K) = p.asIdeal :=
    (show Q.val.LiesOver p.asIdeal from inferInstance).over.symm
  have hb : S.val.under (𝓞 F) = r.asIdeal := hP.over.symm
  have hn : Nat.card ((𝓞 K) ⧸ Q.val.under (𝓞 K)) = Nat.card ((𝓞 F) ⧸ S.val.under (𝓞 F)) := by
    rw [ha,hb]
    exact Nat.card_congr (Ideal.quotientEquiv _ _ f (prime_val e p)).toEquiv
  have hmem : conjugate e σ hs τ * ρ⁻¹ ∈ S.val.inertia Gal(M/F) := by
    have hdiff (y : 𝓞 M) : conjugate e σ hs τ • y - ρ • y ∈ S.val := by
      have hx := (IsArithFrobAt.arithFrobAt (𝓞 K) Gal(L/K) Q.val) (g.symm y)
      have hy := (IsArithFrobAt.arithFrobAt (𝓞 F) Gal(M/F) S.val) y
      change τ • g.symm y - (g.symm y) ^ Nat.card ((𝓞 K) ⧸ Q.val.under (𝓞 K)) ∈ Q.val at hx
      rw [hn] at hx
      have h₁ : conjugate e σ hs τ • y - y ^ Nat.card ((𝓞 F) ⧸ S.val.under (𝓞 F)) ∈ S.val := by
        change g.symm _ ∈ Q.val
        rw [map_sub,map_pow]
        have h₀ : g.symm (conjugate e σ hs τ • y) = τ • g.symm y := by
          apply RingOfIntegers.coe_injective
          exact σ.symm_apply_apply _
        rw [h₀]
        exact hx
      simpa using S.val.sub_mem h₁ hy
    intro x
    simpa [mul_smul] using hdiff (ρ⁻¹ • x)
  have hIn : Nat.card (S.val.inertia Gal(M/F)) = 1 :=
    (Ideal.card_inertia_eq_ramificationIdxIn (G := Gal(M/F)) r.asIdeal S.val).trans
      ((Ideal.ramificationIdxIn_eq_ramificationIdx r.asIdeal S.val Gal(M/F)).trans
        (hu.ramificationIdx_eq_one hP))
  rw [Subgroup.eq_bot_of_card_eq _ hIn,Subgroup.mem_bot] at hmem
  exact mul_inv_eq_one.mp hmem
end NumberField.NFTransport
