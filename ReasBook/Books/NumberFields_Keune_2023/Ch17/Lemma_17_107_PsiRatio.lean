/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.Data.Real.Basic
public import Mathlib.SetTheory.Cardinal.NatCard

@[expose] public section

noncomputable section

universe u

namespace NumberField

namespace Ramification

noncomputable def psiRatio {G : Type u} [Group G] (V : ℤ → Subgroup G) (ψ : ℤ → ℤ)
    (i : ℤ) : ℝ :=
  (Nat.card (V (ψ i)) : ℝ) / (Nat.card (V (ψ i + 1)) : ℝ)

theorem psiRatio_eq_one_of_eq {G : Type u} [Group G] [Finite G] (V : ℤ → Subgroup G) (ψ : ℤ → ℤ)
    (i : ℤ) (h : V (ψ i) = V (ψ i + 1)) : psiRatio V ψ i = 1 := by
  unfold psiRatio
  rw [h]
  have hp : 0 < Nat.card (V (ψ i + 1)) := Nat.card_pos
  have hn : (Nat.card (V (ψ i + 1)) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt hp)
  exact div_self hn

end Ramification

end NumberField
