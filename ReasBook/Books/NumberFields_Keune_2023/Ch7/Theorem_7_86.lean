/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch4.Exercise_4_153_Splitting
public import NumberFields_Keune_2023.Ch7.Theorem_7_84_SplitsCompletely
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.RingTheory.DedekindDomain.Basic
public import Mathlib.RingTheory.Ideal.Quotient.HasFiniteQuotients
public import Mathlib.RingTheory.Localization.FractionRing

/-! # Theorem 7.50 · Keune, *Number Fields* -/

@[expose] public section

noncomputable section

universe u v w

namespace Ideal

variable {R : Type u} {K : Type v} {L : Type w} [CommRing R] [IsDedekindDomain R]
  [Ring.HasFiniteQuotients R] [Field K] [Algebra R K] [IsFractionRing R K] [Field L]
  [Algebra K L] [Algebra R L] [IsScalarTower R K L] [FiniteDimensional K L] [IsGalois K L]

theorem isRamified_sup {p : Ideal R} [p.IsMaximal] (hp : p ≠ ⊥) (L₁ L₂ : IntermediateField K L)
    (h₁ : ¬ IsRamified p L₁) (h₂ : ¬ IsRamified p L₂) : ¬ IsRamified p (L₁ ⊔ L₂) :=
  by
    have hf (F : IntermediateField K L) :
        ¬ IsRamified p F ↔ ∀ q ∈ p.primesOver (integralClosure R L),
          q.inertia Gal(L/K) ≤ F.fixingSubgroup := by
      unfold IsRamified
      push Not
      exact primesOver_unramified_iff_inertia_le_fixingSubgroup hp F
    rw [hf] at h₁ h₂ ⊢
    intro q hq
    rw [IntermediateField.fixingSubgroup_sup]
    exact le_inf (h₁ q hq) (h₂ q hq)

theorem splitsCompletely_sup {p : Ideal R} [p.IsMaximal] (hp : p ≠ ⊥) (L₁ L₂ : IntermediateField K L)
    (h₁ : SplitsCompletely p L₁) (h₂ : SplitsCompletely p L₂) :
    SplitsCompletely p (L₁ ⊔ L₂) :=
  by
    rw [splitsCompletely_def, primesOver_split_iff_stabilizer_le_fixingSubgroup (S := integralClosure R L) hp] at h₁ h₂ ⊢
    intro q hq
    rw [IntermediateField.fixingSubgroup_sup]
    exact le_inf (h₁ q hq) (h₂ q hq)

theorem isRamified_of_isRamified_sup {p : Ideal R} [p.IsMaximal] (hp : p ≠ ⊥) {L₁ L₂ : IntermediateField K L}
    (h : IsRamified p (L₁ ⊔ L₂)) : IsRamified p L₁ ∨ IsRamified p L₂ :=
  by
    by_contra h'
    push Not at h'
    exact isRamified_sup hp L₁ L₂ h'.1 h'.2 h

end Ideal
