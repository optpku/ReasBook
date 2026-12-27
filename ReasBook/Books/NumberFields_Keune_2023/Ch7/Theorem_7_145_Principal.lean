/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch7.Theorem_7_145_Normalization
public import NumberFields_Keune_2023.Ch7.Theorem_7_145_Descent
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
public import Mathlib.RingTheory.ClassGroup.ExtendedHom
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Tactic

@[expose] public noncomputable section
namespace NumberFieldText.Ch7

open scoped NumberField ComplexConjugate

variable {L : Type*} [Field L] [NumberField L] {m : ℕ} [NeZero m]
    [IsCyclotomicExtension {m} ℚ L]

set_option maxHeartbeats 1600000 in
lemma cy_principal {A : Type*} [CommRing A] [Algebra A (𝓞 L)]
    (hA : Function.Injective (algebraMap A (𝓞 L)))
    (ζ : L) (hζ : IsPrimitiveRoot ζ m) (hm : 2 < m)
    (hreal : ∀ (φ : L →+* ℂ) (a : A),
      conj (φ ((algebraMap A (𝓞 L) a : 𝓞 L) : L)) =
        φ ((algebraMap A (𝓞 L) a : 𝓞 L) : L))
    (hg : ∀ w : 𝓞 L, ∃ a b : A,
      w = algebraMap A (𝓞 L) a + algebraMap A (𝓞 L) b * hζ.toInteger)
    (I : Ideal A) (hw0 : I.map (algebraMap A (𝓞 L)) ≠ ⊥)
    (hw : (I.map (algebraMap A (𝓞 L))).IsPrincipal) :
    I.IsPrincipal := by
  let f : A →+* 𝓞 L := algebraMap A (𝓞 L)
  let e (ψ : L →+* ℂ) : 𝓞 L →+* ℂ :=
    ψ.comp (algebraMap (𝓞 L) L)
  have heζ (ψ : L →+* ℂ) : e ψ hζ.toInteger = ψ ζ := by
    rfl
  have hR (ψ : L →+* ℂ) (a : A) :
      conj (e ψ (f a)) = e ψ (f a) := hreal ψ a
  have hζ0 : ζ ≠ 0 := by
    intro hz
    have hp := hζ.pow_eq_one
    rw [hz, zero_pow (NeZero.ne m)] at hp
    exact zero_ne_one hp
  have he0 (ψ : L →+* ℂ) : ψ ζ ≠ 0 := by
    exact fun h => hζ0 (ψ.injective (h.trans (map_zero ψ).symm))
  obtain ⟨w, hwgen⟩ := hw.principal
  change I.map f = Ideal.span {w} at hwgen
  have hwne : w ≠ 0 := by
    intro h
    apply hw0
    rw [hwgen, h, Ideal.span_singleton_eq_bot]
  have hwmem : w ∈ I.map f := by
    rw [hwgen]
    exact Ideal.subset_span (Set.mem_singleton w)
  obtain ⟨a, ha, b, hb, hwab⟩ := cy_coeff hζ.toInteger hg I w hwmem
  change w = f a + f b * hζ.toInteger at hwab
  let w' : 𝓞 L := f a + f b * hζ.toInteger ^ (m - 1)
  have hw'mem : w' ∈ I.map f := by
    exact (I.map f).add_mem (Ideal.mem_map_of_mem f ha)
      ((I.map f).mul_mem_right _ (Ideal.mem_map_of_mem f hb))
  have hdiv : w ∣ w' := by
    rw [hwgen] at hw'mem
    exact Ideal.mem_span_singleton.mp hw'mem
  have hstar : ∀ ψ : L →+* ℂ, ψ (w' : L) = conj (ψ (w : L)) := by
    intro ψ
    have hpow : (ψ ζ) ^ (m - 1) = (ψ ζ)⁻¹ := by
      have hp : (ψ ζ) ^ (m - 1) * ψ ζ = 1 := by
        rw [← pow_succ, show m - 1 + 1 = m by omega,
          ← map_pow, hζ.pow_eq_one, map_one]
      calc
        (ψ ζ) ^ (m - 1) = (ψ ζ) ^ (m - 1) * (ψ ζ * (ψ ζ)⁻¹) := by
          rw [mul_inv_cancel₀ (he0 ψ), mul_one]
        _ = (ψ ζ)⁻¹ := by rw [← mul_assoc, hp, one_mul]
    change e ψ w' = conj (e ψ w)
    dsimp only [w']
    rw [hwab, map_add, map_mul, map_pow, heζ, hpow,
      map_add, map_mul, heζ, map_add, map_mul,
      hR ψ a, hR ψ b, cy_conj ζ hζ ψ]
  let φₐ : L →ₐ[ℚ] ℂ := by
    apply IsAlgClosed.lift
  let φ : L →+* ℂ := φₐ.toRingHom
  have hz0 : φ ζ ≠ 0 := he0 φ
  have hz : φ ζ ≠ (φ ζ)⁻¹ := by
    intro heq
    have hp : ζ ^ 2 = 1 := by
      apply φ.injective
      rw [map_pow, map_one, pow_two]
      calc
        φ ζ * φ ζ = φ ζ * (φ ζ)⁻¹ := congrArg (fun t => φ ζ * t) heq
        _ = 1 := mul_inv_cancel₀ hz0
    have hd : m ∣ 2 := hζ.dvd_of_pow_eq_one 2 hp
    exact (not_le_of_gt hm) (Nat.le_of_dvd (by decide : 0 < 2) hd)
  have hinj : Function.Injective (fun a : A => e φ (f a)) := by
    intro a b hab
    apply hA
    apply Subtype.ext
    exact φ.injective hab
  have hi : ∀ a b : A, f a + f b * hζ.toInteger = 0 →
      a = 0 ∧ b = 0 := by
    intro a b hab
    have h1 := congrArg (e φ) hab
    rw [map_add, map_mul, heζ, map_zero] at h1
    have h2 := congrArg (fun t : ℂ => conj t) h1

    rw [map_add, map_mul, hR φ a, hR φ b, cy_conj ζ hζ φ,
      map_zero] at h2
    have hmul : e φ (f b) * (φ ζ - (φ ζ)⁻¹) = 0 := by
      rw [mul_sub]
      exact sub_eq_zero.mpr (add_left_cancel (h1.trans h2.symm))
    have hb0 : e φ (f b) = 0 :=
      (mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr hz)
    have ha0 : e φ (f a) = 0 := by
      simpa only [hb0, zero_mul, add_zero] using h1
    constructor
    · apply hinj
      change e φ (f a) = e φ (f 0)
      rw [ha0, map_zero, map_zero]
    · apply hinj
      change e φ (f b) = e φ (f 0)
      rw [hb0, map_zero, map_zero]
  obtain ⟨u, hspan, hu⟩ := cy_normgen ζ hζ w w' hwne hdiv hstar φ
  have hugen : I.map f = Ideal.span {u} := hwgen.trans hspan.symm
  have humem : u ∈ I.map f := by
    rw [hugen]
    exact Ideal.subset_span (Set.mem_singleton u)
  obtain ⟨a', ha', b', _, huab⟩ := cy_coeff hζ.toInteger hg I u humem
  change u = f a' + f b' * hζ.toInteger at huab
  change conj (e φ u) = e φ u ∨
    φ ζ * conj (e φ u) = e φ u ∨
    φ ζ * conj (e φ u) = -e φ u at hu
  rw [huab, map_add, map_mul, heζ] at hu
  have hd := cy_dichotomy (φ ζ) (e φ (f a')) (e φ (f b'))
    hz hz0 (hR φ a') (hR φ b') (cy_conj ζ hζ φ) hu
  have hb' : b' = 0 ∨ b' = a' ∨ b' = -a' := by
    rcases hd with h | h | h
    · left
      apply hinj
      change e φ (f b') = e φ (f 0)
      rw [h, map_zero, map_zero]
    · exact Or.inr (Or.inl (hinj h))
    · right
      right
      apply hinj
      change e φ (f b') = e φ (f (-a'))
      rw [map_neg, map_neg, h]
  have hle : I.map f ≤ Ideal.span {f a'} := by
    rw [hugen]
    apply Ideal.span_le.mpr
    apply Set.singleton_subset_iff.mpr
    rw [huab]
    have ha'mem : f a' ∈ Ideal.span {f a'} :=
      Ideal.subset_span (Set.mem_singleton _)
    have hb'mem : f b' ∈ Ideal.span {f a'} := by
      rcases hb' with h | h | h
      · rw [h, map_zero]
        exact (Ideal.span {f a'}).zero_mem
      · rw [h]
        exact ha'mem
      · rw [h, map_neg]
        exact (Ideal.span {f a'}).neg_mem ha'mem
    exact (Ideal.span {f a'}).add_mem ha'mem
      ((Ideal.span {f a'}).mul_mem_right _ hb'mem)
  have hI : I = Ideal.span {a'} :=
    cy_descent hζ.toInteger hg hi I a' ha' hle
  exact ⟨⟨a', hI⟩⟩

end NumberFieldText.Ch7
