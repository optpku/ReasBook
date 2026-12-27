/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.Order.Monotone.Defs

@[expose] public section

universe u

namespace NumberField

namespace Ramification

variable {G : Type u} [Group G]

def upperRamification (V : ℤ → Subgroup G) (ψ : ℤ → ℤ) (i : ℤ) : Subgroup G :=
  V (ψ i)

/-- Defining formula of the upper-numbered family: `V_F ^ (i)(E) = V_(ψ(i))`, i.e.
`upperRamification V ψ i = V (ψ i)`. -/
theorem upperRamification_apply (V : ℤ → Subgroup G) (ψ : ℤ → ℤ) (i : ℤ) :
    upperRamification V ψ i = V (ψ i) := by
  rfl

/-- Membership in the upper-numbered family: a Galois automorphism `σ` lies in
`V_F ^ (i)(E) = V_(ψ(i))` if and only if it lies in the lower-numbered group `V_(ψ(i))`. -/
theorem mem_upperRamification_iff (V : ℤ → Subgroup G) (ψ : ℤ → ℤ) (i : ℤ) (σ : G) :
    σ ∈ upperRamification V ψ i ↔ σ ∈ V (ψ i) := by
  rfl

theorem upperRamification_antitone (V : ℤ → Subgroup G) (ψ : ℤ → ℤ) (hV : Antitone V)
    (hψ : Monotone ψ) : Antitone (upperRamification V ψ) := by
  intro i j hij
  change V (ψ j) ≤ V (ψ i)
  exact hV (hψ hij)

theorem upperRamification_neg_one (V : ℤ → Subgroup G) (ψ : ℤ → ℤ) (hVtop : V (-1) = ⊤)
    (hψ : ψ (-1) = -1) : upperRamification V ψ (-1) = ⊤ := by
  change V (ψ (-1)) = ⊤
  rw [hψ, hVtop]

end Ramification

end NumberField
