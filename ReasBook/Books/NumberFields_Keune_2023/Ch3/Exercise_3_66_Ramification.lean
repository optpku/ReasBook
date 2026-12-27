/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.Ideal.Over
public import Mathlib.RingTheory.RamificationInertia.Ramification
public import Mathlib.NumberTheory.RamificationInertia.Unramified

@[expose] public section

noncomputable section

universe u

open scoped NumberField

namespace NumberField

noncomputable def Ramifies (p : ℕ) (K : Type u) [Field K] [NumberField K] : Prop :=
  ∃ 𝔮 ∈ (Ideal.span ({(p : ℤ)} : Set ℤ)).primesOver (𝓞 K), 𝔮.ramificationIdx ℤ ≠ 1

/-- The defining condition of `NumberField.Ramifies`: `p` ramifies in `K` exactly when some prime
ideal `𝔮` of `𝓞 K` above `(p) ⊆ ℤ` has ramification index different from `1`.  The defining
condition can thus be used without unfolding the definition. -/
theorem ramifies_def (p : ℕ) (K : Type u) [Field K] [NumberField K] :
    Ramifies p K ↔
      ∃ 𝔮 ∈ (Ideal.span ({(p : ℤ)} : Set ℤ)).primesOver (𝓞 K), 𝔮.ramificationIdx ℤ ≠ 1 := Iff.rfl

theorem ramifies_iff_not_isUnramifiedIn (p : ℕ) [Fact p.Prime] (K : Type u) [Field K]
    [NumberField K] :
    Ramifies p K ↔ ¬ Algebra.IsUnramifiedIn (𝓞 K) (Ideal.span ({(p : ℤ)} : Set ℤ)) := by
  classical
  rw [Algebra.isUnramifiedIn_iff_forall_ramificationIdx_eq_one]
  constructor
  · rintro ⟨q, hq, hne⟩ hunr
    letI : q.IsPrime := hq.1
    exact hne (hunr q hq.2)
  · intro h
    by_contra hn
    apply h
    intro q hq hlo
    by_contra hne
    exact hn ⟨q, ⟨hq, hlo⟩, hne⟩

end NumberField
