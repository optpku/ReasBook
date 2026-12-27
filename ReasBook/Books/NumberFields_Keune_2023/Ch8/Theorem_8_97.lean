/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.ReasLib.NumberTheory.NumberField.CyclicDensity
public import NumberFields_Keune_2023.ReasLib.NumberTheory.NumberField.FrobeniusFiber
public import NumberFields_Keune_2023.Ch8.Corollary_8_98_DirichletDensity
public import Mathlib.RingTheory.Unramified.Locus
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.Data.Nat.Totient
public import Mathlib.FieldTheory.Galois.Abelian

/-! # Theorem 8.39 · Keune, *Number Fields* -/

@[expose] public section

open scoped NumberField

namespace NumberField.CyclicCount

open Module Filter Ideal
open scoped NumberField Pointwise

variable (K L : Type*) [Field K] [Field L]
  [NumberField K] [NumberField L] [Algebra K L] [IsAbelianGalois K L]

set_option maxHeartbeats 1800000 in
lemma cumulative (H : Subgroup Gal(L/K)) :
    HasDirichletDensity K
      {p | p ∈ goodPrimes K L ∧ decomp K L p ≤ H}
      ((Nat.card H : ℝ) / finrank K L) := by
  let P : Set (Ideal (𝓞 K)) :=
    {p | p.IsMaximal ∧
      Ideal.SplitsCompletely p (IntermediateField.fixedField H)}
  let Q : Set (Ideal (𝓞 K)) :=
    {p | p ∈ P ∧ ¬ Algebra.IsUnramifiedIn (𝓞 L) p}
  have hQP : Q ⊆ P := by
    intro p hp
    exact hp.1
  have hQmax : ∀ p ∈ Q, p.IsMaximal := by
    intro p hp
    exact hp.1.1
  have hQfin : Q.Finite := by
    apply (finite_exceptions K L).subset
    intro p hp
    exact ⟨hp.1.1, hp.2⟩
  have hQ : HasDirichletDensity K Q 0 :=
    NumberField.hasDirichletDensity_zero_of_finite Q hQmax hQfin
  haveI : IsGalois K (IntermediateField.fixedField H) := inferInstance
  have hP : HasDirichletDensity K P
      (1 / (finrank K (IntermediateField.fixedField H) : ℝ)) := by
    exact NumberField.split_density K L (IntermediateField.fixedField H)
  have hset :
      {p | p ∈ goodPrimes K L ∧ decomp K L p ≤ H} = P \ Q := by
    ext p
    constructor
    · rintro ⟨⟨hp, hu⟩, hd⟩
      letI : p.IsMaximal := hp
      have hs : Ideal.SplitsCompletely p
          (IntermediateField.fixedField H) :=
        (decomp_le_iff K L p H).mp hd
      exact ⟨⟨hp, hs⟩, fun hq => hq.2 hu⟩
    · rintro ⟨hp, hnq⟩
      have hm : p.IsMaximal := hp.1
      letI : p.IsMaximal := hm
      have hu : Algebra.IsUnramifiedIn (𝓞 L) p := by
        by_contra h
        exact hnq ⟨hp, h⟩
      exact ⟨⟨hm, hu⟩, (decomp_le_iff K L p H).mpr hp.2⟩
  have hcard : (Nat.card H : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.card_pos (α := H)).ne'
  have hratio :
      (1 / (finrank K (IntermediateField.fixedField H) : ℝ)) =
        (Nat.card H : ℝ) / finrank K L := by
    rw [← Module.finrank_mul_finrank K (IntermediateField.fixedField H) L,
      IntermediateField.finrank_fixedField_eq_card H, Nat.cast_mul]
    rw [mul_comm, ← div_div, div_self hcard]
  rw [hset, ← hratio]
  simpa only [sub_zero] using (density_diff K hQP hP hQ)

set_option maxHeartbeats 1800000 in
private lemma frob_condition_iff
    (p : Ideal (𝓞 K)) (q : Ideal (𝓞 L)) [hqp : q.LiesOver p]
    (σ : L ≃ₐ[K] L) :
    IsArithFrobAt (𝓞 K) σ q ↔
      ∀ x : 𝓞 L, ∃ y : 𝓞 L,
        (y : L) = σ (x : L) ∧ y - x ^ Ideal.absNorm p ∈ q := by
  have hu : q.under (𝓞 K) = p := by
    obtain ⟨h⟩ := hqp
    exact h.symm
  have hn : Ideal.absNorm p = Nat.card (𝓞 K ⧸ p) := by
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]
  change (∀ x : 𝓞 L,
    σ • x - x ^ Nat.card (𝓞 K ⧸ q.under (𝓞 K)) ∈ q) ↔ _
  rw [hu, ← hn]
  constructor
  · intro hf x
    exact ⟨σ • x, rfl, hf x⟩
  · intro hf x
    obtain ⟨y, hy, hmem⟩ := hf x
    have he : y = σ • x := by
      apply Subtype.ext
      exact hy
    rw [← he]
    exact hmem

set_option maxHeartbeats 1800000 in
private lemma frob_at_good_prime
    (p : Ideal (𝓞 K)) [hp : p.IsMaximal]
    (hu : Algebra.IsUnramifiedIn (𝓞 L) p)
    (q : Ideal (𝓞 L)) [hq : q.IsMaximal] [hqp : q.LiesOver p] :
    (∃ σ : L ≃ₐ[K] L, IsArithFrobAt (𝓞 K) σ q) ∧
    (∀ σ : L ≃ₐ[K] L, IsArithFrobAt (𝓞 K) σ q →
      Subgroup.zpowers σ = decomp K L p) := by
  have hunder : q.under (𝓞 K) = p := by
    obtain ⟨h⟩ := hqp
    exact h.symm
  haveI : NeZero p := ⟨Ring.ne_bot_of_isMaximal_of_not_isField hp (RingOfIntegers.not_isField K)⟩
  haveI : NeZero q := ⟨Ring.ne_bot_of_isMaximal_of_not_isField hq (RingOfIntegers.not_isField L)⟩
  haveI : Finite (𝓞 K ⧸ p) := Nat.finite_of_card_ne_zero (by simpa only [Ideal.absNorm_apply, Submodule.cardQuot_apply] using! (Ideal.absNorm_eq_zero_iff.not.mpr (NeZero.ne p)))
  haveI : Finite (𝓞 L ⧸ q) := Nat.finite_of_card_ne_zero (by simpa only [Ideal.absNorm_apply, Submodule.cardQuot_apply] using! (Ideal.absNorm_eq_zero_iff.not.mpr (NeZero.ne q)))
  haveI : (q.under (𝓞 K)).IsMaximal := by
    rw [hunder]
    exact hp
  haveI : Finite (𝓞 K ⧸ q.under (𝓞 K)) := by
    rw [hunder]
    infer_instance
  haveI : Algebra.IsUnramifiedAt (𝓞 K) q :=
    hu q (inferInstance : q.IsPrime) hqp
  constructor
  · exact ⟨_, IsArithFrobAt.arithFrobAt (𝓞 K) Gal(L/K) q⟩
  · intro σ hf
    rw [decomp_eq K L p q]
    haveI : IsGaloisGroup Gal(L/K) (𝓞 K) (𝓞 L) := IsGaloisGroup.of_isFractionRing _ _ _ K L
    haveI : FaithfulSMul Gal(L/K) (𝓞 L) := IsGaloisGroup.faithful (𝓞 K)
    exact frob_generates (R := 𝓞 K) q σ hf

set_option maxHeartbeats 1800000 in
lemma frob_fiber_iff (p : Ideal (𝓞 K))
    (Z : Subgroup Gal(L/K)) :
    (p ∈ goodPrimes K L ∧ decomp K L p = Z) ↔
      p.IsMaximal ∧ Algebra.IsUnramifiedIn (𝓞 L) p ∧
      ∃ (q : Ideal (𝓞 L)) (σ : L ≃ₐ[K] L),
        q.IsMaximal ∧ q.LiesOver p ∧
        (∀ x : 𝓞 L, ∃ y : 𝓞 L,
          (y : L) = σ (x : L) ∧ y - x ^ Ideal.absNorm p ∈ q) ∧
        Subgroup.zpowers σ = Z := by
  constructor
  · rintro ⟨⟨hp, hu⟩, hd⟩
    letI : p.IsMaximal := hp
    obtain ⟨q, hq, hqp⟩ := above_exists K L p
    letI : q.IsMaximal := hq
    letI : q.LiesOver p := hqp
    obtain ⟨hex, hgen⟩ := frob_at_good_prime K L p hu q
    obtain ⟨σ, hf⟩ := hex
    refine ⟨hp, hu, q, σ, hq, hqp, ?_, ?_⟩
    · exact (frob_condition_iff K L p q σ).mp hf
    · exact (hgen σ hf).trans hd
  · rintro ⟨hp, hu, q, σ, hq, hqp, hcong, hz⟩
    letI : p.IsMaximal := hp
    letI : q.IsMaximal := hq
    letI : q.LiesOver p := hqp
    have hf : IsArithFrobAt (𝓞 K) σ q :=
      (frob_condition_iff K L p q σ).mpr hcong
    have hgen : Subgroup.zpowers σ = decomp K L p :=
      (frob_at_good_prime K L p hu q).2 σ hf
    exact ⟨⟨hp, hu⟩, hgen.symm.trans hz⟩

end NumberField.CyclicCount

namespace NumberField
open CyclicCount

universe u

variable (K L : Type u) [Field K] [Field L] [NumberField K] [NumberField L]
  [Algebra K L]

set_option maxHeartbeats 1800000 in
/-- For an abelian extension, the density of the unramified primes whose
Frobenius generates a fixed cyclic subgroup Z is φ(|Z|)/[L:K]. -/
theorem hasDirichletDensity_frobenius_generates [IsAbelianGalois K L]
    (Z : Subgroup (L ≃ₐ[K] L)) [IsCyclic Z] :
    HasDirichletDensity K
      {p : Ideal (𝓞 K) | p.IsMaximal ∧ Algebra.IsUnramifiedIn (𝓞 L) p ∧
        ∃ (q : Ideal (𝓞 L)) (σ : L ≃ₐ[K] L),
          q.IsMaximal ∧ q.LiesOver p ∧ (∀ x : 𝓞 L, ∃ y : 𝓞 L, (y : L) = σ (x : L) ∧
            y - x ^ Ideal.absNorm p ∈ q) ∧
            Subgroup.zpowers σ = Z}
      ((Nat.totient (Nat.card Z) : ℝ) / Module.finrank K L) := by
  have h := exact_density K (goodPrimes K L) (fun _ hp => hp.1)
    (decomp K L) (Module.finrank K L) (cumulative K L) Z
  rw [cyclic_fiber Z] at h
  simp_rw [frob_fiber_iff K L] at h
  exact h

end NumberField
