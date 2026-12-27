/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.Tactic
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.NumberTheory.RamificationInertia.Galois
public import Mathlib.RingTheory.DedekindDomain.Different
public import Mathlib.NumberTheory.NumberField.Basic
public import NumberFields_Keune_2023.Ch8.Proposition_8_80

@[expose] public noncomputable section

open Ideal Module
open scoped NumberField

namespace NumberField

set_option maxHeartbeats 1700000 in
lemma galois_card_ef {R K L S : Type*}
    [CommRing R] [IsDedekindDomain R]
    [Field K] [Field L]
    [CommRing S] [IsDedekindDomain S]
    [Algebra R K] [IsFractionRing R K]
    [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
    [Algebra R S] [Algebra S L] [Algebra R L]
    [IsScalarTower R S L] [IsScalarTower R K L]
    [IsIntegralClosure S R L] [Module.Finite R S]
    [IsFractionRing S L] [Module.IsTorsionFree R L]
    (p : Ideal R) [p.IsMaximal]
    (q : Ideal S) [q.IsPrime] [q.LiesOver p] :
    (p.primesOver S).ncard *
      (q.ramificationIdx R * q.inertiaDeg R) = finrank K L := by
  letI : MulSemiringAction Gal(L/K) S := IsIntegralClosure.MulSemiringAction R K L S
  haveI : Module.IsTorsionFree R S := IsIntegralClosure.isTorsionFree R L
  letI : IsGaloisGroup Gal(L/K) R S :=
    IsGaloisGroup.of_isFractionRing _ _ _ K L
  have h :=
    Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn
      p S Gal(L/K)
  rw [Ideal.ramificationIdxIn_eq_ramificationIdx p q Gal(L/K),
      Ideal.inertiaDegIn_eq_inertiaDeg p q Gal(L/K)] at h
  simpa only [Nat.mul_assoc,
    IsGalois.card_aut_eq_finrank] using h

set_option maxHeartbeats 1700000 in
lemma split_card_iff (K L : Type*)
    [Field K] [Field L] [NumberField K] [NumberField L]
    [Algebra K L] [IsGalois K L]
    (S : Type*) [CommRing S] [IsDedekindDomain S]
    [Algebra (𝓞 K) S] [Algebra S L]
    [IsScalarTower (𝓞 K) S L]
    [IsIntegralClosure S (𝓞 K) L]
    [Module.Finite (𝓞 K) S] [IsFractionRing S L]
    (p : Ideal (𝓞 K)) [p.IsMaximal] :
    (∀ q ∈ p.primesOver S,
      q.ramificationIdx (𝓞 K) = 1 ∧ q.inertiaDeg (𝓞 K) = 1) ↔
      (p.primesOver S).ncard = finrank K L := by
  have hpos : 0 < finrank K L := Module.finrank_pos
  constructor
  · intro hsplit
    have hne : (p.primesOver S).Nonempty := by
      letI : MulSemiringAction Gal(L/K) S := IsIntegralClosure.MulSemiringAction (𝓞 K) K L S
      haveI : Module.IsTorsionFree (𝓞 K) S := IsIntegralClosure.isTorsionFree (𝓞 K) L
      letI : IsGaloisGroup Gal(L/K) (𝓞 K) S :=
        IsGaloisGroup.of_isFractionRing _ _ _ K L
      have hcard :=
        Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn
          p S Gal(L/K)
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      have hz : 0 = finrank K L := by
        simpa only [hempty, Set.ncard_empty, Nat.zero_mul,
           IsGalois.card_aut_eq_finrank] using hcard
      exact (Nat.ne_of_gt hpos) hz.symm
    obtain ⟨q, hq⟩ := hne
    have hq' : q.IsPrime ∧ q.LiesOver p := hq
    letI : q.IsPrime := hq'.1
    letI : q.LiesOver p := hq'.2
    obtain ⟨he, hf⟩ := hsplit q hq
    have hef := galois_card_ef (K := K) (L := L) p q
    simpa only [he, hf, Nat.mul_one] using hef
  · intro hcard q hq
    have hq' : q.IsPrime ∧ q.LiesOver p := hq
    letI : q.IsPrime := hq'.1
    letI : q.LiesOver p := hq'.2
    have hef := galois_card_ef (K := K) (L := L) p q
    rw [hcard] at hef
    have hone : q.ramificationIdx (𝓞 K) * q.inertiaDeg (𝓞 K) = 1 := by
      apply Nat.eq_of_mul_eq_mul_left hpos
      rw [Nat.mul_one]
      exact hef
    exact ⟨Nat.eq_one_of_mul_eq_one_right hone, Nat.eq_one_of_mul_eq_one_left hone⟩

set_option maxHeartbeats 1700000 in
lemma card_ef_int (K L : Type*)
    [Field K] [Field L] [NumberField K] [NumberField L]
    [Algebra K L] [IsGalois K L]
    (p : Ideal (𝓞 K)) [p.IsMaximal]
    (q : Ideal (𝓞 L)) [q.IsPrime] [q.LiesOver p] :
    (p.primesOver (𝓞 L)).ncard *
      (q.ramificationIdx (𝓞 K) * q.inertiaDeg (𝓞 K)) = finrank K L := by
  exact galois_card_ef (K := K) (L := L) p q

end NumberField

namespace NumberField

open Ideal Module
open scoped NumberField

variable (K L : Type*) [Field K] [Field L]
    [NumberField K] [NumberField L] [Algebra K L] [IsGalois K L]

set_option maxHeartbeats 1700000 in
lemma finite_bad :
    {q : Ideal (𝓞 L) | q.IsMaximal ∧ q.ramificationIdx (𝓞 K) ≠ 1}.Finite := by
  have hd : differentIdeal (𝓞 K) (𝓞 L) ≠ ⊥ :=
    differentIdeal_ne_bot
  have hn : 0 < Ideal.absNorm (differentIdeal (𝓞 K) (𝓞 L)) := by
    apply Nat.pos_of_ne_zero
    exact fun h => hd (Ideal.absNorm_eq_zero_iff.mp h)
  refine (Ideal.finite_setOf_absNorm_le (S := 𝓞 L)
    (Ideal.absNorm (differentIdeal (𝓞 K) (𝓞 L)))).subset ?_
  intro q hq
  rcases hq with ⟨hmax, hram⟩
  letI : q.IsMaximal := hmax
  letI : q.IsPrime := hmax.isPrime
  have hdvd : q ∣ differentIdeal (𝓞 K) (𝓞 L) := by
    by_contra hndvd
    letI : Algebra.IsUnramifiedAt (𝓞 K) q :=
      (not_dvd_differentIdeal_iff
        (A := 𝓞 K) (B := 𝓞 L) (P := q)).mp hndvd
    apply hram
    exact Ideal.ramificationIdx_eq_one (R := 𝓞 K) (q := q)
  have hle : differentIdeal (𝓞 K) (𝓞 L) ≤ q :=
    Ideal.dvd_iff_le.mp hdvd
  change Ideal.absNorm q ≤ Ideal.absNorm (differentIdeal (𝓞 K) (𝓞 L))
  exact Nat.le_of_dvd hn (Ideal.absNorm_dvd_absNorm_of_le hle)

def fullPrimes (K L : Type*) [Field K] [Field L]
    [NumberField K] [NumberField L] [Algebra K L] : Set (Ideal (𝓞 K)) :=
  {p | p.IsMaximal ∧ (p.primesOver (𝓞 L)).ncard = finrank K L}

def aboveFull (K L : Type*) [Field K] [Field L]
    [NumberField K] [NumberField L] [Algebra K L] : Set (Ideal (𝓞 L)) :=
  {q | q.IsMaximal ∧ q.under (𝓞 K) ∈ fullPrimes K L}

set_option maxHeartbeats 1700000 in
lemma good_subset :
    {q : Ideal (𝓞 L) | q.IsMaximal ∧ q.inertiaDeg ℤ = 1} ⊆
      aboveFull K L ∪
        {q : Ideal (𝓞 L) | q.IsMaximal ∧ q.ramificationIdx (𝓞 K) ≠ 1} := by
  intro q hq
  rcases hq with ⟨hmax, hfq⟩
  letI : q.IsMaximal := hmax
  letI : q.IsPrime := hmax.isPrime
  by_cases he : q.ramificationIdx (𝓞 K) = 1
  · left
    let p : Ideal (𝓞 K) := q.under (𝓞 K)
    letI : q.LiesOver p := by
      infer_instance
    have hp : p.IsMaximal := by
      dsimp [p]
      infer_instance
    letI : p.IsMaximal := hp
    have ht : p.inertiaDeg ℤ * q.inertiaDeg (𝓞 K) = 1 := by
      calc
        p.inertiaDeg ℤ * q.inertiaDeg (𝓞 K) = q.inertiaDeg ℤ :=
          (Ideal.inertiaDeg_tower (R := ℤ) (S := 𝓞 K)
            (q := p) (r := q)).symm
        _ = 1 := hfq
    have hf : q.inertiaDeg (𝓞 K) = 1 := by
      apply Nat.dvd_one.mp
      rw [← ht]
      exact dvd_mul_left _ _
    have hcard : (p.primesOver (𝓞 L)).ncard = finrank K L := by
      simpa only [he, hf, one_mul, mul_one] using
        (card_ef_int K L p q)
    change q.IsMaximal ∧ p ∈ fullPrimes K L
    exact ⟨hmax, hp, hcard⟩
  · right
    exact ⟨hmax, he⟩

set_option maxHeartbeats 1700000 in
lemma norm_full (p : Ideal (𝓞 K)) (hp : p ∈ fullPrimes K L)
    (q : Ideal (𝓞 L)) (hq : q ∈ p.primesOver (𝓞 L)) :
    absNorm q = absNorm p := by
  rcases hp with ⟨hpmax, hcard⟩
  rcases hq with ⟨hqprime, hlies⟩
  letI : p.IsMaximal := hpmax
  letI : q.IsPrime := hqprime
  letI : q.LiesOver p := hlies
  have hef : finrank K L *
      (q.ramificationIdx (𝓞 K) * q.inertiaDeg (𝓞 K)) = finrank K L := by
    rw [← hcard]
    simpa only [hcard] using (card_ef_int K L p q)
  have hpos : 0 < finrank K L := Module.finrank_pos
  have hef_one : q.ramificationIdx (𝓞 K) * q.inertiaDeg (𝓞 K) = 1 := by
    apply Nat.eq_of_mul_eq_mul_left hpos
    simpa only [mul_one] using hef
  have hf : q.inertiaDeg (𝓞 K) = 1 := by
    apply Nat.dvd_one.mp
    rw [← hef_one]
    exact dvd_mul_left _ _
  calc
    absNorm q = absNorm p ^ q.inertiaDeg (𝓞 K) :=
      (Ideal.absNorm_pow_inertiaDeg (p := p) (q := q)).symm
    _ = absNorm p := by rw [hf, pow_one]

end NumberField

namespace NumberField

open Ideal Module
open scoped NumberField

variable (K L : Type*) [Field K] [Field L]
  [NumberField K] [NumberField L] [Algebra K L] [IsGalois K L]

set_option maxHeartbeats 1700000 in
noncomputable def fullPrimesSigmaEquiv :
    (Σ p : ↥(fullPrimes K L), ↥(p.val.primesOver (𝓞 L))) ≃
      ↥(aboveFull K L) where
  toFun := fun x => by
    rcases x with ⟨p, q⟩
    letI : p.val.IsMaximal := p.property.1
    letI : q.val.IsPrime := q.property.1
    letI : q.val.LiesOver p.val := q.property.2
    have hover : p.val = q.val.under (𝓞 K) :=
      Ideal.LiesOver.over
    refine ⟨q.val, ?_, ?_⟩
    · exact Ideal.IsMaximal.of_liesOver_isMaximal
        (p := p.val) (P := q.val)
    · rw [← hover]
      exact p.property
  invFun := fun q => by
    letI : q.val.IsMaximal := q.property.1
    refine ⟨⟨q.val.under (𝓞 K), q.property.2⟩,
      ⟨q.val, ?_, ?_⟩⟩
    · infer_instance
    · exact ⟨rfl⟩
  left_inv := by
    rintro ⟨⟨p, hp⟩, ⟨q, hq⟩⟩
    letI : q.LiesOver p := hq.2
    have hover : p = q.under (𝓞 K) := Ideal.LiesOver.over
    subst p
    rfl
  right_inv := by
    rintro ⟨q, hq⟩
    rfl

set_option maxHeartbeats 1700000 in
lemma full_series {s : ℝ} (hs : 1 < s) :
    primeDirichletSeries L (aboveFull K L) s =
      (finrank K L : ℝ) * primeDirichletSeries K (fullPrimes K L) s := by
  classical
  let e := fullPrimesSigmaEquiv K L
  let f : ↥(aboveFull K L) → ℝ :=
    fun q => (absNorm q.val : ℝ) ^ (-s)
  have hf : Summable f :=
    (summable_inverse_absNorm_rpow L hs).subtype (aboveFull K L)
  have he : Summable (fun x => f (e x)) :=
    hf.comp_injective e.injective
  change (∑' q : ↥(aboveFull K L), f q) =
    (finrank K L : ℝ) *
      ∑' p : ↥(fullPrimes K L), (absNorm p.val : ℝ) ^ (-s)
  rw [← e.tsum_eq f, he.tsum_sigma, ← tsum_mul_left]
  refine tsum_congr fun p => ?_
  have hc : Nat.card ↥(p.val.primesOver (𝓞 L)) = finrank K L := by
    rw [Nat.card_coe_set_eq]
    exact p.property.2
  have hne : Nat.card ↥(p.val.primesOver (𝓞 L)) ≠ 0 := by
    rw [hc]
    exact ne_of_gt (Module.finrank_pos (R := K) (M := L))
  letI : Finite ↥(p.val.primesOver (𝓞 L)) :=
    Nat.finite_of_card_ne_zero hne
  letI : Fintype ↥(p.val.primesOver (𝓞 L)) :=
    Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card] at hc
  rw [tsum_fintype]
  calc
    _ = ∑ _q : ↥(p.val.primesOver (𝓞 L)),
          (absNorm p.val : ℝ) ^ (-s) := by
      refine Finset.sum_congr rfl ?_
      intro q _
      change (absNorm q.val : ℝ) ^ (-s) =
        (absNorm p.val : ℝ) ^ (-s)
      rw [norm_full K L p.val p.property q.val q.property]
    _ = (finrank K L : ℝ) * (absNorm p.val : ℝ) ^ (-s) := by
      rw [Finset.sum_const, Finset.card_univ, hc, nsmul_eq_mul]

end NumberField
