/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.RingTheory.DedekindDomain.SInteger
public import Mathlib.RingTheory.DedekindDomain.Factorization
public import Mathlib.RingTheory.DedekindDomain.Ideal.Basic
public import NumberFields_Keune_2023.Ch6.Proposition_6_41_IdealValuation
public import NumberFields_Keune_2023.Ch6.Exercise_6_67_Localization
public import Mathlib.RingTheory.Ideal.Maps

/-! # Proposition 6.25 · Keune, *Number Fields* -/

@[expose] public section

noncomputable section

universe u v

namespace IsDedekindDomain

variable {R : Type u} [CommRing R] [IsDedekindDomain R]

open scoped nonZeroDivisors
open FractionalIdeal

private theorem loc_le_one_iff (P : Set (HeightOneSpectrum R)) (K : Type v) [Field K]
    [Algebra R K] [IsFractionRing R K] (x : K) :
    x ∈ localizationAt P K ↔ ∀ p ∈ P, p.valuation K x ≤ 1 := by
  change (∀ p, p ∉ Pᶜ → p.valuation K x ≤ 1) ↔ _
  simp

omit [IsDedekindDomain R] in
private theorem idealValuation_le_one_clean (p : HeightOneSpectrum R) (a : Ideal R) :
    p.idealValuation a ≤ 1 := by
  rw [HeightOneSpectrum.idealValuation, ← WithZero.exp_zero, WithZero.exp_le_exp]
  exact neg_nonpos.mpr (Int.natCast_nonneg _)

private theorem valuation_algebraMap_le_of_mem (p : HeightOneSpectrum R)
    (K : Type v) [Field K] [Algebra R K] [IsFractionRing R K]
    (a : Ideal R) {x : R} (hx : x ∈ a) :
    p.valuation K (algebraMap R K x) ≤ p.idealValuation a := by
  rw [p.valuation_of_algebraMap, HeightOneSpectrum.idealValuation,
    HeightOneSpectrum.intValuation_le_pow_iff_mem]
  refine (Ideal.dvd_iff_le.mp ?_) hx
  exact pow_dvd_of_le_multiplicity le_rfl

private theorem exists_valuation_eq_idealValuation (p : HeightOneSpectrum R)
    (K : Type v) [Field K] [Algebra R K] [IsFractionRing R K]
    (a : Ideal R) (ha : a ≠ ⊥) :
    ∃ x ∈ a, p.valuation K (algebraMap R K x) = p.idealValuation a := by
  let n := multiplicity p.asIdeal a
  have hfinite := FiniteMultiplicity.of_prime_left p.prime ha
  have hnot : ¬ a ≤ p.asIdeal ^ (n + 1) := by
    rw [← Ideal.dvd_iff_le, pow_dvd_iff_le_emultiplicity, hfinite.emultiplicity_eq_multiplicity]
    change ¬ ((n + 1 : ℕ) : ℕ∞) ≤ (n : ℕ∞)
    exact_mod_cast Nat.not_succ_le_self n
  obtain ⟨x, hx, hxn⟩ := Set.not_subset.mp hnot
  have hnonzero : x ≠ 0 := fun h => hxn (h ▸ Submodule.zero_mem _)
  refine ⟨x, hx, le_antisymm (valuation_algebraMap_le_of_mem p K a hx) ?_⟩
  have hn' : ¬ p.intValuation x ≤ WithZero.exp (-((n + 1 : ℕ) : ℤ)) :=
    fun h => hxn ((p.intValuation_le_pow_iff_mem x (n + 1)).mp h)
  rw [p.intValuation_eq_exp_neg_multiplicity hnonzero, WithZero.exp_le_exp] at hn'
  rw [p.valuation_of_algebraMap, p.intValuation_eq_exp_neg_multiplicity hnonzero,
    HeightOneSpectrum.idealValuation, WithZero.exp_le_exp]
  dsimp [n] at hn'
  omega

theorem map_localizationAt_eq_setOf_idealValuation_le (P : Set (HeightOneSpectrum R)) (K : Type v)
    [Field K] [Algebra R K] [IsFractionRing R K] (𝔞 : Ideal R) (h𝔞 : 𝔞 ≠ ⊥) :
    (𝔞.map (algebraMap R (localizationAt P K)) : Set (localizationAt P K)) =
      {x : localizationAt P K | ∀ p ∈ P, p.valuation K x ≤ p.idealValuation 𝔞} := by
  let S := localizationAt P K
  let J : Ideal S :=
    { carrier := {x : S | ∀ p ∈ P, p.valuation K (x : K) ≤ p.idealValuation 𝔞}
      zero_mem' := fun _ _ => by simp
      add_mem' := fun hx hy p hp => (p.valuation K).map_add _ _ |>.trans
          (max_le (hx p hp) (hy p hp))
      smul_mem' := fun x y hy p hp => by
        change p.valuation K ((x : K) * (y : K)) ≤ p.idealValuation 𝔞
        rw [map_mul]
        exact (mul_le_of_le_one_left' ((loc_le_one_iff P K (x : K)).mp x.2 p hp)).trans (hy p hp) }
  change (𝔞.map (algebraMap R S) : Set S) = J
  ext x
  constructor
  · have hle : 𝔞.map (algebraMap R S) ≤ J := by
      rw [Ideal.map_le_iff_le_comap]
      intro r hr p hp
      exact valuation_algebraMap_le_of_mem p K 𝔞 hr
    exact fun hx => hle hx
  · intro hx
    let A : FractionalIdeal R⁰ K := 𝔞
    have hA : A ≠ 0 := FractionalIdeal.coeIdeal_ne_zero.mpr h𝔞
    have h1 : (1 : K) ∈ A * A⁻¹ := by
      rw [mul_inv_cancel₀ hA]
      exact FractionalIdeal.one_mem_one R⁰
    have hmult (b : K) (hb : b ∈ A⁻¹) : (x : K) * b ∈ S := by
      apply (loc_le_one_iff P K _).mpr
      intro p hp
      obtain ⟨r, hr, hv⟩ := exists_valuation_eq_idealValuation p K 𝔞 h𝔞
      have hmem := (FractionalIdeal.mem_inv_iff hA).mp hb (algebraMap R K r)
        (FractionalIdeal.mem_coeIdeal_of_mem R⁰ hr)
      obtain ⟨z, hz⟩ := (FractionalIdeal.mem_one_iff R⁰).mp hmem
      have hval : p.valuation K b * p.idealValuation 𝔞 ≤ 1 := by
        rw [← hv, ← map_mul, ← hz]
        exact p.valuation_le_one (K := K) z
      rw [mul_comm, map_mul]
      exact (mul_le_mul_right (hx p hp) _).trans hval
    let I := 𝔞.map (algebraMap R S)
    have hpred : ∃ y : S, y ∈ I ∧ (y : K) = (x : K) * 1 := by
      refine FractionalIdeal.mul_induction_on h1 ?_ ?_
      · intro y hy z hz
        obtain ⟨r, hr, rfl⟩ := (FractionalIdeal.mem_coeIdeal R⁰).mp hy
        refine ⟨⟨(x : K) * z, hmult z hz⟩ * algebraMap R S r,
          I.mul_mem_left _ (Ideal.mem_map_of_mem _ hr), ?_⟩
        change (x : K) * z * algebraMap R K r = (x : K) * (algebraMap R K r * z)
        ac_rfl
      · intro y z hy hz
        obtain ⟨y', hy', hy⟩ := hy
        obtain ⟨z', hz', hz⟩ := hz
        refine ⟨y' + z', I.add_mem hy' hz', ?_⟩
        change (y' : K) + (z' : K) = (x : K) * (y + z)
        rw [hy, hz, mul_add]
    obtain ⟨y, hy, he⟩ := hpred
    have he' : y = x := Subtype.ext (by simpa only [mul_one] using he)
    exact he' ▸ hy

theorem mem_map_localizationAt_iff (P : Set (HeightOneSpectrum R)) (K : Type v) [Field K]
    [Algebra R K] [IsFractionRing R K] (𝔞 : Ideal R) (h𝔞 : 𝔞 ≠ ⊥) (x : localizationAt P K) :
    x ∈ 𝔞.map (algebraMap R (localizationAt P K)) ↔
      ∀ p ∈ P, p.valuation K x ≤ p.idealValuation 𝔞 := by
  change x ∈ (𝔞.map (algebraMap R (localizationAt P K)) : Set _) ↔ _
  rw [map_localizationAt_eq_setOf_idealValuation_le P K 𝔞 h𝔞]
  rfl

theorem image_map_localizationAt_eq_setOf_idealValuation_le (P : Set (HeightOneSpectrum R))
    (K : Type v) [Field K] [Algebra R K] [IsFractionRing R K] (𝔞 : Ideal R) (h𝔞 : 𝔞 ≠ ⊥) :
    (fun x : localizationAt P K ↦ (x : K)) ''
        ((𝔞.map (algebraMap R (localizationAt P K)) : Set (localizationAt P K))) =
      {x : K | ∀ p ∈ P, p.valuation K x ≤ p.idealValuation 𝔞} := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact (mem_map_localizationAt_iff P K 𝔞 h𝔞 y).mp hy
  · intro hx
    have hs : x ∈ localizationAt P K :=
      (loc_le_one_iff P K x).mpr fun p hp => (hx p hp).trans
        (idealValuation_le_one_clean p 𝔞)
    exact ⟨⟨x, hs⟩, (mem_map_localizationAt_iff P K 𝔞 h𝔞 ⟨x, hs⟩).mpr hx, rfl⟩

end IsDedekindDomain

end
