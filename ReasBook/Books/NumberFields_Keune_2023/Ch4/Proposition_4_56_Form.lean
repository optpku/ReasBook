/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch4.Proposition_4_56_Ideal
public import NumberFields_Keune_2023.Ch4.Corollary_4_60_ClassMap
public import Mathlib.Tactic

@[expose] public noncomputable section
open scoped NumberField nonZeroDivisors

namespace NumberField.Quadratic

variable {K : Type*} [Field K] [NumberField K]

set_option maxHeartbeats 1800000 in
lemma nf_assoc (D a b c : ℤ) (ω : 𝓞 K) (z : K)
    (ha : 0 < a) (hd : b ^ 2 - 4 * a * c = D)
    (hz : z = (2 * (ω : K) - (D : K) - (b : K)) / (2 * (a : K)))
    (hf : ∃ I : FractionalIdeal (𝓞 K)⁰ K,
      (I : Submodule (𝓞 K) K).restrictScalars ℤ =
        Submodule.span ℤ ({(1 : K), z} : Set K)) :
    nfRep ⟨formIdeal D ω a b, formIdeal_mem_nonZeroDivisors D ω a b ha⟩
      (a : K) z := by
  -- The square of an integer has the same parity as the integer.
  have hbmod : b % 2 = 0 ∨ b % 2 = 1 := by
    omega
  have hbsq : b^2 % 2 = b % 2 := by
    rw [pow_two, Int.mul_emod]
    rcases hbmod with h | h <;> simp [h]
  have hpar : (D + b) % 2 = 0 := by
    have hd' : D = b^2 - 4 * (a * c) := by
      rw [← hd]
      ring
    omega
  have hhalf : 2 * ((D + b) / 2) = D + b := by
    omega
  have hhalfK : (2 : K) * (((D + b) / 2 : ℤ) : K) =
      (D : K) + (b : K) := by
    exact_mod_cast hhalf
  have haK : (a : K) ≠ 0 := Int.cast_ne_zero.mpr ha.ne'
  have hcast (n : ℤ) :
      algebraMap (𝓞 K) K (algebraMap ℤ (𝓞 K) n) = (n : K) := by
    simp
  -- Identify the second scaled generator with the integral generator.
  have hgen : (a : K) * z =
      algebraMap (𝓞 K) K (formGenerator D ω b) := by
    rw [hz, formGenerator, map_sub, hcast]
    change (a : K) * ((2 * (ω : K) - (D : K) - (b : K)) /
      (2 * (a : K))) = (ω : K) - (((D + b) / 2 : ℤ) : K)
    have hD : (D : K) =
        2 * (((D + b) / 2 : ℤ) : K) - (b : K) := by
      linear_combination -hhalfK
    rw [hD]
    field_simp
    ring
  have hint : IsIntegral ℤ ((a : K) * z) := by
    rw [hgen]
    exact (formGenerator D ω b).property
  obtain ⟨J, hJ⟩ := (scale_frac z a ha hint).mp hf
  -- The underlying ℤ-submodule of the image of an integral ideal.
  let M (L : Ideal (𝓞 K)) : Submodule ℤ K :=
    (Submodule.map (Algebra.ofId (𝓞 K) K).toLinearMap
      (L : Submodule (𝓞 K) (𝓞 K))).restrictScalars ℤ
  change Submodule.span ℤ ({(a : K), (a : K) * z} : Set K) = M J at hJ
  -- Membership of an integral element in the image reflects membership
  -- in the original ideal, by injectivity of the fraction-ring map.
  have hmem (L : Ideal (𝓞 K)) (x : 𝓞 K) :
      algebraMap (𝓞 K) K x ∈ M L ↔ x ∈ L := by
    change algebraMap (𝓞 K) K x ∈
      (Submodule.map (Algebra.ofId (𝓞 K) K).toLinearMap
        (L : Submodule (𝓞 K) (𝓞 K))).restrictScalars ℤ ↔ x ∈ L
    rw [← scale_frac_coeIdeal_mem, FractionalIdeal.mem_coeIdeal]
    constructor
    · rintro ⟨y, hy, hxy⟩
      have heq : y = x := IsFractionRing.injective (𝓞 K) K hxy
      rwa [← heq]
    · intro hx
      exact ⟨x, hx, rfl⟩
  -- Both generators of formIdeal lie in J.
  have hle₁ : formIdeal D ω a b ≤ J := by
    unfold formIdeal
    apply Ideal.span_le.mpr
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · apply (hmem J _).mp
      rw [hcast, ← hJ]
      apply Submodule.subset_span
      simp
    · apply (hmem J _).mp
      rw [← hgen, ← hJ]
      apply Submodule.subset_span
      simp
  -- Conversely, the scaled ℤ-span lies in the image of formIdeal.
  have hspan : Submodule.span ℤ ({(a : K), (a : K) * z} : Set K) ≤
      M (formIdeal D ω a b) := by
    apply Submodule.span_le.mpr
    intro y hy
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
    rcases hy with rfl | rfl
    · rw [← hcast a]
      apply (hmem (formIdeal D ω a b) _).mpr
      unfold formIdeal
      apply Ideal.subset_span
      simp
    · rw [hgen]
      apply (hmem (formIdeal D ω a b) _).mpr
      unfold formIdeal
      apply Ideal.subset_span
      simp
  have hle₂ : J ≤ formIdeal D ω a b := by
    intro x hx
    apply (hmem (formIdeal D ω a b) x).mp
    apply hspan
    rw [hJ]
    exact (hmem J x).mpr hx
  have heq : J = formIdeal D ω a b := le_antisymm hle₂ hle₁
  -- Transport the equality of ℤ-submodules back to nfRep.
  intro y
  change y ∈ (formIdeal D ω a b : FractionalIdeal (𝓞 K)⁰ K) ↔
    y ∈ Submodule.span ℤ ({(a : K), (a : K) * z} : Set K)
  rw [scale_frac_coeIdeal_mem]
  change y ∈ M (formIdeal D ω a b) ↔
    y ∈ Submodule.span ℤ ({(a : K), (a : K) * z} : Set K)
  rw [← heq, hJ]

end NumberField.Quadratic
