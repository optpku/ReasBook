/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.NumberTheory.Zsqrtd.GaussianInt
public import Mathlib.SetTheory.Cardinal.NatCard

@[expose] public section

noncomputable section

namespace NumberField

def E (n : ℕ) : ℕ :=
  Nat.card {p : ℤ × ℤ // p.1 ^ 2 + p.2 ^ 2 = (n : ℤ)} / 4

theorem E_def (n : ℕ) :
    E n = Nat.card {p : ℤ × ℤ // p.1 ^ 2 + p.2 ^ 2 = (n : ℤ)} / 4 := rfl

theorem card_repPairs_eq_card_gaussianInt_norm (n : ℕ) :
    Nat.card {p : ℤ × ℤ // p.1 ^ 2 + p.2 ^ 2 = (n : ℤ)} =
      Nat.card {z : GaussianInt // z.norm.natAbs = n}  := by
  have norm_eq (z : GaussianInt) : z.norm = z.re ^ 2 + z.im ^ 2 := by
    simp [Zsqrtd.norm, pow_two]
  apply Nat.card_congr
  exact {
    toFun := fun p ↦ ⟨⟨p.1.1, p.1.2⟩, by
      apply Nat.cast_injective (R := ℤ)
      rw [GaussianInt.abs_natCast_norm, norm_eq]
      exact p.2⟩
    invFun := fun z ↦ ⟨(z.1.re,z.1.im), by
      rw [← norm_eq, ← GaussianInt.abs_natCast_norm, z.2]⟩
    left_inv := fun _ ↦ rfl
    right_inv := fun _ ↦ rfl }

end NumberField
