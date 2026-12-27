/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.NumberTheory.DirichletCharacter.Basic
public import Mathlib.Analysis.Complex.Basic

/-! # Lemma 9.28 · Keune, *Number Fields* -/

@[expose] public section

namespace DirichletCharacter

/-- A character induced from both levels factors through their gcd. -/
theorem factorsThrough_gcd_of_two {N M₁ M₂ : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) (h₁ : χ.FactorsThrough M₁) (h₂ : χ.FactorsThrough M₂) :
    χ.FactorsThrough (Nat.gcd M₁ M₂) := by
  apply χ.factorsThrough_conductor.mono
  · exact Nat.dvd_gcd (χ.conductor_dvd_of_mem_conductorSet h₁)
      (χ.conductor_dvd_of_mem_conductorSet h₂)
  · exact (Nat.gcd_dvd_left M₁ M₂).trans h₁.dvd

end DirichletCharacter
