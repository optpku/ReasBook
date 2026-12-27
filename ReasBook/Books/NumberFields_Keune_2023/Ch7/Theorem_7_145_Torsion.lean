/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
public import Mathlib.RingTheory.ClassGroup.ExtendedHom
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Tactic

@[expose] public noncomputable section
open scoped NumberField ComplexConjugate

namespace NumberFieldText.Ch7

variable {L : Type*} [Field L] [NumberField L]
  {m : ℕ} [NeZero m] [IsCyclotomicExtension {m} ℚ L]

set_option maxHeartbeats 1600000 in
lemma cy_twist (ζ : L) (hζ : IsPrimitiveRoot ζ m) (u : 𝓞 L)
    (hu : ∀ φ : L →+* ℂ, ‖φ (u : L)‖ = 1) :
    ∃ k : ℕ, (u : L) = ζ ^ k * ζ ^ k ∨
      (u : L) = ζ * (ζ ^ k * ζ ^ k) ∨
      (u : L) = -ζ * (ζ ^ k * ζ ^ k) := by
  -- Kronecker's theorem gives a positive power equal to one.
  obtain ⟨n, hn, hun⟩ :=
    NumberField.Embeddings.pow_eq_one_of_norm_eq_one L ℂ u.isIntegral_coe hu
  have hun' : u ^ n = 1 := by
    apply IsFractionRing.injective (𝓞 L) L
    rw [map_pow, map_one]
    exact hun
  have hfin : IsOfFinOrder u :=
    isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, hun'⟩
  have hunit : IsUnit u := hfin.isUnit
  obtain ⟨v, hv⟩ := hunit
  -- Regard the corresponding unit as a torsion unit.
  have hvn : v ^ n = 1 := by
    apply Units.ext
    simpa [hv] using hun'
  have htor : v ∈ NumberField.Units.torsion L := by
    change IsOfFinOrder v
    exact isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, hvn⟩
  rw [← NumberField.Units.rootsOfUnity_eq_torsion L] at htor
  have hpowO : u ^ NumberField.Units.torsionOrder L = 1 := by
    rw [← hv]
    first
    | exact htor
    | have hvpow : v ^ NumberField.Units.torsionOrder L = 1 := htor
      simpa using congrArg (fun w : (𝓞 L)ˣ => (w : 𝓞 L)) hvpow
  have hpow : (u : L) ^ NumberField.Units.torsionOrder L = 1 := by
    simpa using congrArg (fun x : 𝓞 L => (x : L)) hpowO
  rw [IsCyclotomicExtension.Rat.torsionOrder_eq (K := L) (n := m)] at hpow
  -- The negative sign can occur only when m is odd.
  have hsign : (u : L) ^ m = 1 ∨
      (Odd m ∧ (u : L) ^ m = -1) := by
    by_cases hm : Even m
    · left
      simpa [hm] using hpow
    · rw [if_neg hm, mul_comm 2 m, pow_mul] at hpow
      rcases sq_eq_one_iff.mp hpow with hp | hp
      · exact Or.inl hp
      · exact Or.inr ⟨Nat.not_even_iff_odd.mp hm, hp⟩
  -- Every m-th root of unity is a power of ζ.
  have hroot (x : L) (hx : x ^ m = 1) :
      ∃ i : ℕ, ζ ^ i = x := by
    have h : ∃ i < m, ζ ^ i = x := by
      apply hζ.eq_pow_of_pow_eq_one
      assumption
    obtain ⟨i, _, hi⟩ := h
    exact ⟨i, hi⟩
  rcases hsign with hp | ⟨hm, hp⟩
  · -- Positive case: split the exponent according to its parity.
    obtain ⟨i, hi⟩ := hroot (u : L) hp
    rcases Nat.even_or_odd i with he | ho
    · obtain ⟨k, hk⟩ := he
      refine ⟨k, Or.inl ?_⟩
      rw [← hi, hk, pow_add]
    · obtain ⟨k, hk⟩ := ho
      refine ⟨k, Or.inr (Or.inl ?_)⟩
      rw [← hi, show i = 1 + (k + k) by omega,
        pow_add, pow_one, pow_add]
  · -- Negative case: -u is an m-th root of unity.
    have hneg : (-(u : L)) ^ m = 1 := by
      rw [hm.neg_pow, hp, neg_neg]
    obtain ⟨i, hi⟩ := hroot (-(u : L)) hneg
    -- Adding the odd number m changes parity without changing ζ^i.
    have hj : ∃ j : ℕ, Odd j ∧ ζ ^ j = -(u : L) := by
      rcases Nat.even_or_odd i with he | ho
      · refine ⟨i + m, ?_, ?_⟩
        · obtain ⟨a, ha⟩ := he
          obtain ⟨b, hb⟩ := hm
          exact ⟨a + b, by omega⟩
        · rw [pow_add, hζ.pow_eq_one, mul_one, hi]
      · exact ⟨i, ho, hi⟩
    obtain ⟨j, hjodd, hjpow⟩ := hj
    obtain ⟨k, hk⟩ := hjodd
    refine ⟨k, Or.inr (Or.inr ?_)⟩
    have hju : (u : L) = -(ζ ^ j) := by
      rw [hjpow, neg_neg]
    rw [hju, show j = 1 + (k + k) by omega,
      pow_add, pow_one, pow_add, neg_mul]

end NumberFieldText.Ch7
