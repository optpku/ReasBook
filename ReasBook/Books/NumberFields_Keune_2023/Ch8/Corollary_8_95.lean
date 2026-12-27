/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.ReasLib.NumberTheory.NumberField.KroneckerDensity
public import NumberFields_Keune_2023.Ch7.Theorem_7_86
public import NumberFields_Keune_2023.Ch7.Theorem_7_84_SplitsCompletely
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.NumberTheory.NumberField.Basic

/-! # Corollary 8.38 · Keune, *Number Fields* -/

@[expose] public section

open scoped NumberField

namespace NumberField

universe u
section

open Module Filter
open scoped NumberField

variable (K E : Type*) [Field K] [Field E]
  [NumberField K] [NumberField E] [Algebra K E]
  [Algebra (𝓞 K) E] [IsScalarTower (𝓞 K) K E]

set_option maxHeartbeats 2000000 in
theorem intermediateField_le_iff_splitPrimes_superset_of_isGalois
    [IsGalois K E]
    (L₁ L₂ : IntermediateField K E)
    [IsGalois K L₁] [IsGalois K L₂] :
    L₁ ≤ L₂ ↔
      {p : Ideal (𝓞 K) | p.IsMaximal ∧ Ideal.SplitsCompletely p L₂} ⊆
      {p : Ideal (𝓞 K) | p.IsMaximal ∧ Ideal.SplitsCompletely p L₁} := by
  constructor
  · intro h p hp
    haveI : p.IsMaximal := hp.1
    have hp₀ : p ≠ ⊥ :=
      Ring.ne_bot_of_isMaximal_of_not_isField hp.1
        (RingOfIntegers.not_isField K)
    exact ⟨hp.1, Ideal.SplitsCompletely.of_le hp₀ h hp.2⟩
  · intro h
    have hsets :
        {p : Ideal (𝓞 K) | p.IsMaximal ∧
          Ideal.SplitsCompletely p (L₁ ⊔ L₂)} =
        {p : Ideal (𝓞 K) | p.IsMaximal ∧
          Ideal.SplitsCompletely p L₂} := by
      apply Set.Subset.antisymm
      · intro p hp
        haveI : p.IsMaximal := hp.1
        have hp₀ : p ≠ ⊥ :=
          Ring.ne_bot_of_isMaximal_of_not_isField hp.1
            (RingOfIntegers.not_isField K)
        exact ⟨hp.1, Ideal.SplitsCompletely.of_le hp₀ le_sup_right hp.2⟩
      · intro p hp
        haveI : p.IsMaximal := hp.1
        have hp₀ : p ≠ ⊥ :=
          Ring.ne_bot_of_isMaximal_of_not_isField hp.1
            (RingOfIntegers.not_isField K)
        exact ⟨hp.1, Ideal.splitsCompletely_sup hp₀ L₁ L₂ (h hp).2 hp.2⟩
    have hd₁ := split_density K E (L₁ ⊔ L₂)
    have hd₂ := split_density K E L₂
    rw [hsets] at hd₁
    have hd :
        1 / (finrank K ↥(L₁ ⊔ L₂) : ℝ) =
        1 / (finrank K L₂ : ℝ) :=
      tendsto_nhds_unique hd₁ hd₂
    simp only [one_div, inv_inj] at hd
    have hrank : finrank K ↥(L₁ ⊔ L₂) = finrank K L₂ := by
      exact_mod_cast hd
    have heq : L₂ = L₁ ⊔ L₂ :=
      IntermediateField.eq_of_le_of_finrank_eq le_sup_right hrank.symm
    exact sup_eq_right.mp heq.symm

end

set_option maxHeartbeats 2000000 in
/-- Within a common overfield, inclusion of finite Galois extensions is equivalent
to reverse inclusion of their sets of completely split primes. -/
theorem intermediateField_le_iff_splitPrimes_superset
    (K E : Type u) [Field K] [Field E] [NumberField K] [NumberField E] [Algebra K E]
    [Algebra (𝓞 K) E] [IsScalarTower (𝓞 K) K E]
    (L₁ L₂ : IntermediateField K E) [IsGalois K L₁] [IsGalois K L₂] :
    L₁ ≤ L₂ ↔
      {p : Ideal (𝓞 K) | p.IsMaximal ∧ Ideal.SplitsCompletely p L₂} ⊆
      {p : Ideal (𝓞 K) | p.IsMaximal ∧ Ideal.SplitsCompletely p L₁} := by
  let D : IntermediateField K E := L₁ ⊔ L₂
  haveI : IsGalois K D := by
    unfold D
    infer_instance
  have h₁ : L₁ ≤ D := le_sup_left
  have h₂ : L₂ ≤ D := le_sup_right
  let A : IntermediateField K D := IntermediateField.restrict h₁
  let B : IntermediateField K D := IntermediateField.restrict h₂
  let e₁ : L₁ ≃ₐ[K] A := IntermediateField.restrict_algEquiv h₁
  let e₂ : L₂ ≃ₐ[K] B := IntermediateField.restrict_algEquiv h₂
  haveI : IsGalois K A := IsGalois.of_algEquiv e₁
  haveI : IsGalois K B := IsGalois.of_algEquiv e₂
  have hle : L₁ ≤ L₂ ↔ A ≤ B := by
    constructor
    · intro h x hx
      exact (IntermediateField.mem_restrict h₂ x).mpr
        (h ((IntermediateField.mem_restrict h₁ x).mp hx))
    · intro h x hx
      let y : D := ⟨x, h₁ hx⟩
      have hy : y ∈ A := (IntermediateField.mem_restrict h₁ y).mpr hx
      exact (IntermediateField.mem_restrict h₂ y).mp (h hy)
  have hsets₁ :
      {p : Ideal (𝓞 K) | p.IsMaximal ∧ Ideal.SplitsCompletely p L₁} =
      {p : Ideal (𝓞 K) | p.IsMaximal ∧ Ideal.SplitsCompletely p A} := by
    ext p
    simp only [Set.mem_setOf_eq]
    constructor
    · intro hp
      haveI : p.IsMaximal := hp.1
      exact ⟨hp.1, (split_equiv K E D L₁ A e₁ p).mp hp.2⟩
    · intro hp
      haveI : p.IsMaximal := hp.1
      exact ⟨hp.1, (split_equiv K E D L₁ A e₁ p).mpr hp.2⟩
  have hsets₂ :
      {p : Ideal (𝓞 K) | p.IsMaximal ∧ Ideal.SplitsCompletely p L₂} =
      {p : Ideal (𝓞 K) | p.IsMaximal ∧ Ideal.SplitsCompletely p B} := by
    ext p
    simp only [Set.mem_setOf_eq]
    constructor
    · intro hp
      haveI : p.IsMaximal := hp.1
      exact ⟨hp.1, (split_equiv K E D L₂ B e₂ p).mp hp.2⟩
    · intro hp
      haveI : p.IsMaximal := hp.1
      exact ⟨hp.1, (split_equiv K E D L₂ B e₂ p).mpr hp.2⟩
  rw [hle, hsets₁, hsets₂]
  exact intermediateField_le_iff_splitPrimes_superset_of_isGalois K D A B

end NumberField
