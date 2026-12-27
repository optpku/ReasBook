/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.Ideal.Over
public import Mathlib.RingTheory.RamificationInertia.Inertia
public import Mathlib.RingTheory.RamificationInertia.Ramification

@[expose] public section

noncomputable section

universe u

open scoped NumberField

namespace NumberField

noncomputable def TotallyRamified (p : ℕ) (K : Type u) [Field K] [NumberField K] : Prop :=
  ∀ 𝔮 ∈ (Ideal.span ({(p : ℤ)} : Set ℤ)).primesOver (𝓞 K),
    𝔮.ramificationIdx ℤ = Module.finrank ℚ K ∧ 𝔮.inertiaDeg ℤ = 1

end NumberField
