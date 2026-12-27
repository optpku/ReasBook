/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.ReasLib.NumberTheory.AbsoluteResidueDegree
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm

@[expose] public section

noncomputable section

universe u

open scoped NumberField

namespace NumberField

noncomputable def absoluteResidueDegree (K : Type u) [Field K] [NumberField K]
    (I : Ideal (𝓞 K)) : ℕ :=
  I.inertiaDeg ℤ

/-- Defining equation of `NumberField.absoluteResidueDegree`: on every ideal `I` of `𝓞 K` its value
is mathlib's canonical `Ideal.inertiaDeg I ℤ`. -/
theorem absoluteResidueDegree_def (K : Type u) [Field K] [NumberField K] (I : Ideal (𝓞 K)) :
    absoluteResidueDegree K I = I.inertiaDeg ℤ :=
  rfl

theorem absoluteResidueDegree_of_isPrime (K : Type u) [Field K] [NumberField K]
    (𝔭 : Ideal (𝓞 K)) [𝔭.IsPrime] :
    absoluteResidueDegree K 𝔭 = 𝔭.inertiaDeg ℤ :=
  rfl

theorem absoluteResidueDegree_eq_one_iff_absNorm_prime (K : Type u) [Field K] [NumberField K]
    (𝔭 : Ideal (𝓞 K)) [𝔭.IsMaximal] :
    absoluteResidueDegree K 𝔭 = 1 ↔ Nat.Prime (Ideal.absNorm 𝔭) :=
  by
    letI : 𝔭.LiesOver (𝔭.under ℤ) := ⟨rfl⟩
    have hp : (𝔭.under ℤ).IsPrime := Ideal.isPrime_of_liesOver 𝔭 (𝔭.under ℤ)
    have hp0 : (𝔭.under ℤ) ≠ ⊥ := by
      intro h
      haveI : 𝔭.LiesOver (⊥ : Ideal ℤ) := h ▸ (inferInstance : 𝔭.LiesOver (𝔭.under ℤ))
      exact (NeZero.ne 𝔭) (Ideal.eq_bot_of_liesOver_bot ℤ 𝔭)
    have hn := (Int.prime_absNorm _).mpr (Ideal.prime_of_isPrime hp0 hp)
    change 𝔭.inertiaDeg ℤ = 1 ↔ _
    rw [← Ideal.absNorm_pow_inertiaDeg (𝔭.under ℤ) 𝔭]
    constructor
    · intro h
      simpa [h] using hn
    · intro h
      exact (h.pow_eq_iff.mp rfl).2

end NumberField
