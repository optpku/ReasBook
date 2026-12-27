/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch2.Definition_2_23
public import NumberFields_Keune_2023.Ch3.Exercise_3_71_TotalRamification
public import NumberFields_Keune_2023.Ch17.Exercise_17_122_Discriminant
public import NumberFields_Keune_2023.Ch17.Theorem_17_69
public import NumberFields_Keune_2023.Ch7.Remark_7_42
public import Mathlib.RingTheory.RamificationInertia.Basic
public import Mathlib.RingTheory.Ideal.GoingUp
public import Mathlib.FieldTheory.Galois.Abelian
public import Mathlib.NumberTheory.NumberField.Discriminant.Basic
public import Mathlib.NumberTheory.NumberField.Discriminant.Different
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.RingTheory.DedekindDomain.Factorization
public import Mathlib.RingTheory.Ideal.Over

/-! # Lemma 9.2 · Keune, *Number Fields* -/

@[expose] public section

noncomputable section

open scoped NumberField

open Associates IsDedekindDomain UniqueFactorizationMonoid

universe u

namespace Ideal

variable {p : ℕ} {L : Type u} [Field L] [NumberField L] [IsAbelianGalois ℚ L]
  {K : IntermediateField ℚ L}

theorem count_discriminant_eq_padicValInt_sub (hp : p.Prime)
    (hdegL : Module.finrank ℚ L = p ^ 2) (hdegK : Module.finrank ℚ K = p)
    (hram : NumberField.TotallyRamified p L) (𝔭 : Ideal (𝓞 K)) [𝔭.IsMaximal]
    (h𝔭 : 𝔭.LiesOver (Ideal.span {(p : ℤ)})) :
    ((Associates.mk 𝔭).count (Associates.mk (discriminant (𝓞 K) K L)).factors : ℤ) =
      (padicValInt p (NumberField.discr L) : ℤ) -
        (p : ℤ) * (padicValInt p (NumberField.discr K) : ℤ) := by
  classical
  letI : Fact p.Prime := ⟨hp⟩
  let P : Ideal ℤ := Ideal.span {(p : ℤ)}
  have hpInt : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  letI : P.IsPrime := (Ideal.span_singleton_prime hpInt.ne_zero).mpr hpInt
  have hP0 : P ≠ ⊥ := by
    dsimp [P]
    simp [hp.ne_zero]
  letI : P.IsMaximal := (inferInstance : P.IsPrime).isMaximal hP0
  letI : Fintype (P.primesOver (𝓞 L)) := Fintype.ofFinite _
  have hval (Q : P.primesOver (𝓞 L)) :
      Q.val.ramificationIdx ℤ * Q.val.inertiaDeg ℤ = Module.finrank ℚ L := by
    obtain ⟨he,hf⟩ := hram Q.val Q.property
    rw [he,hf,mul_one]
  have hsum := Ideal.sum_ramification_inertia_eq_finrank P (𝓞 L)
  simp_rw [hval] at hsum
  rw [Finset.sum_const,Finset.card_univ,smul_eq_mul,NumberField.RingOfIntegers.rank] at hsum
  have hcard : Fintype.card (P.primesOver (𝓞 L)) = 1 := by
    apply Nat.eq_of_mul_eq_mul_right (Module.finrank_pos : 0 < Module.finrank ℚ L)
    rwa [one_mul]
  letI : Subsingleton (P.primesOver (𝓞 L)) := Fintype.card_le_one_iff_subsingleton.mp hcard.le
  letI : 𝔭.LiesOver P := h𝔭
  have lift (q : Ideal (𝓞 K)) [q.IsMaximal] [q.LiesOver P] :
      ∃ Q : P.primesOver (𝓞 L), Q.val.LiesOver q := by
    obtain ⟨Q,hQ,hQq⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 L) q
    letI : Q.IsPrime := hQ.isPrime
    letI : Q.LiesOver q := hQq
    exact ⟨⟨Q,hQ.isPrime, Ideal.LiesOver.trans Q q P⟩,hQq⟩
  obtain ⟨Q,hQ⟩ := lift 𝔭
  letI : Q.val.LiesOver 𝔭 := hQ
  have huniq (q : Ideal (𝓞 K)) [q.IsMaximal] [q.LiesOver P] : q = 𝔭 := by
    obtain ⟨Q',hQ'⟩ := lift q
    have he : Q' = Q := Subsingleton.elim _ _
    rw [he] at hQ'
    letI : Q.val.LiesOver q := hQ'
    exact (Ideal.LiesOver.over (P := Q.val) (p := q)).trans
      (Ideal.LiesOver.over (P := Q.val) (p := 𝔭)).symm
  have hfinert : 𝔭.inertiaDeg ℤ = 1 := by
    have he := (hram Q.val Q.property).2
    rw [Ideal.inertiaDeg_tower (R := ℤ) 𝔭 Q.val] at he
    exact Nat.eq_one_of_mul_eq_one_right he
  have hnormp : 𝔭.absNorm = p := by
    have h := Ideal.natAbs_pow_inertiaDeg (p : ℤ) 𝔭
    simpa [hfinert] using h.symm
  let I := discriminant (𝓞 K) K L
  have hI : I ≠ ⊥ := discriminant_ne_bot (𝓞 K) K L
  have h𝔭0 : 𝔭 ≠ ⊥ := Ideal.ne_bot_of_mem_primesOver hP0
    (show 𝔭 ∈ P.primesOver (𝓞 K) from ⟨inferInstance, h𝔭⟩)
  have h𝔭irr : Irreducible 𝔭 := (Ideal.prime_of_isPrime h𝔭0 inferInstance).irreducible
  let n := Multiset.count 𝔭 (normalizedFactors I)
  obtain ⟨J,hcopr,hIeq⟩ := Ideal.eq_prime_pow_mul_coprime hI 𝔭
  change I = 𝔭 ^ n * J at hIeq
  have hJ : J ≠ ⊥ := by
    intro h
    apply hI
    rw [hIeq,h, ← Ideal.zero_eq_bot,mul_zero]
  have hndvd : ¬𝔭 ∣ J := by
    intro h
    have hl := Ideal.dvd_iff_le.mp h
    rw [sup_of_le_left hl] at hcopr
    exact (inferInstance : 𝔭.IsMaximal).ne_top hcopr
  have hpnorm : ¬p ∣ J.absNorm := by
    intro h
    obtain ⟨q,hqm,hqover,hqJ⟩ := Ideal.exists_isMaximal_dvd_of_dvd_absNorm' hp J h
    letI : q.IsMaximal := hqm
    letI : q.LiesOver P := ⟨hqover.symm⟩
    rw [huniq q] at hqJ
    exact hndvd hqJ
  have hvalI : padicValNat p I.absNorm = n := by
    rw [hIeq,map_mul,map_pow,hnormp,
      padicValNat.mul (pow_ne_zero _ hp.ne_zero) (Ideal.absNorm_eq_zero_iff.not.mpr hJ),
      padicValNat.prime_pow, padicValNat.eq_zero_of_not_dvd hpnorm,add_zero]
  have hcount : (Associates.mk 𝔭).count (Associates.mk I).factors = n := by
    have hprime := Associates.irreducible_mk.mpr h𝔭irr
    have hJcount : (Associates.mk 𝔭).count (Associates.mk J).factors = 0 :=
      not_ne_iff.mp (mt (Associates.count_ne_zero_iff_dvd hJ h𝔭irr).mp hndvd)
    rw [hIeq,← Associates.mk_mul_mk,Associates.mk_pow,
      Associates.count_mul (pow_ne_zero _ (Associates.mk_ne_zero.mpr h𝔭0))
        (Associates.mk_ne_zero.mpr hJ) hprime,
      Associates.count_pow (Associates.mk_ne_zero.mpr h𝔭0) hprime,
      Associates.count_self hprime,hJcount,mul_one,add_zero]
  have hdeg : Module.finrank K L = p := by
    have h := Module.finrank_mul_finrank ℚ K L
    rw [hdegK,hdegL,pow_two] at h
    exact Nat.eq_of_mul_eq_mul_left hp.pos h
  have hd := Ideal.discriminant_tower (R := ℤ) (S := 𝓞 K) (K := ℚ) (L := K) (M := L)
  erw [Ideal.discriminant_eq_span_singleton_discr L, Ideal.discriminant_eq_span_singleton_discr K,hdeg] at hd
  have hd' := congrArg Ideal.absNorm hd
  simp only [map_mul,map_pow,Ideal.absNorm_span_singleton,Algebra.norm_self,Ideal.absNorm_relNorm] at hd'
  have hnorm : (NumberField.discr L).natAbs =
      (NumberField.discr K).natAbs ^ p * I.absNorm := hd'
  have habsK : (NumberField.discr K).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (NumberField.discr_ne_zero K)
  have habsI : I.absNorm ≠ 0 := Ideal.absNorm_eq_zero_iff.not.mpr hI
  have hv := congrArg (padicValNat p) hnorm
  rw [padicValNat.mul (pow_ne_zero _ habsK) habsI,padicValNat.pow,hvalI] at hv
  change ((Associates.mk 𝔭).count (Associates.mk I).factors : ℤ) =
    (padicValNat p (NumberField.discr L).natAbs : ℤ) -
      (p : ℤ) * (padicValNat p (NumberField.discr K).natAbs : ℤ)
  rw [hcount,hv,Nat.cast_add,Nat.cast_mul]
  ring

end Ideal
