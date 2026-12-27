/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.Tactic
public import Mathlib.NumberTheory.NumberField.ExistsRamified
public import Mathlib.NumberTheory.RamificationInertia.Unramified
public import Mathlib.NumberTheory.RamificationInertia.Galois
public import Mathlib.FieldTheory.Galois.Abelian
public import Mathlib.RingTheory.Nakayama
public import NumberFields_Keune_2023.Ch9.Lemma_9_2
public import NumberFields_Keune_2023.Ch7.Theorem_7_84_SplitsCompletely

@[expose] public noncomputable section
open scoped NumberField
namespace NFUnique
set_option maxHeartbeats 1500000 in
lemma unr_iff (L : Type*) [Field L] [NumberField L] [IsGalois ℚ L]
    (F : IntermediateField ℚ L) (q : ℕ) (hq : q.Prime) :
    Algebra.IsUnramifiedIn (𝓞 F) (Ideal.span ({(q:ℤ)} : Set ℤ)) ↔
      ∀ P ∈ (Ideal.span ({(q:ℤ)} : Set ℤ)).primesOver (𝓞 L),
        P.inertia Gal(L/ℚ) ≤ F.fixingSubgroup := by
  let J : Ideal ℤ := Ideal.span {(q:ℤ)}
  have hp := Nat.prime_iff_prime_int.mp hq
  have h : J ≠ ⊥ := Ideal.span_singleton_eq_bot.not.mpr hp.ne_zero
  letI hi : J.IsPrime := (Ideal.span_singleton_prime hp.ne_zero).mpr hp
  letI : J.IsMaximal := hi.isMaximal h
  rw [Algebra.isUnramifiedIn_iff_forall_ramificationIdx_eq_one,
      ← Ideal.primesOver_unramified_iff_inertia_le_fixingSubgroup (S := 𝓞 L) h F]
  exact ⟨fun a P b => @a P b.1 b.2, fun a P b c => a P ⟨b,c⟩⟩
end NFUnique
