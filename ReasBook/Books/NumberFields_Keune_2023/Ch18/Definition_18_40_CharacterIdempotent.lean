/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.MonoidAlgebra.Defs
public import Mathlib.Data.Complex.Basic
public import Mathlib.SetTheory.Cardinal.Finite

@[expose] public section

noncomputable section

universe u

namespace NumberField

open Classical in

def characterIdempotent {G : Type u} [Group G] [Fintype G] (χ : G →* ℂˣ) :
    MonoidAlgebra ℂ G :=
  (Nat.card G : ℂ)⁻¹ • ∑ σ : G, MonoidAlgebra.single σ⁻¹ (χ σ : ℂ)

open Classical in

theorem characterIdempotent_coeff {G : Type u} [Group G] [Fintype G] (χ : G →* ℂˣ) (g : G) :
    (characterIdempotent χ).coeff g = (Nat.card G : ℂ)⁻¹ * ((χ g)⁻¹ : ℂ) := by
  classical
  let ev : MonoidAlgebra ℂ G →+ ℂ :=
    { toFun := fun x => x.coeff g
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  unfold characterIdempotent
  change (Nat.card G : ℂ)⁻¹ * ev (∑ σ : G, MonoidAlgebra.single σ⁻¹ (χ σ : ℂ)) = _
  rw [map_sum, Finset.sum_eq_single g⁻¹]
  · change (Nat.card G : ℂ)⁻¹ * Finsupp.single (g⁻¹)⁻¹ (χ g⁻¹ : ℂ) g = _
    simp
  · intro σ _ hσ
    have hne : σ⁻¹ ≠ g := fun h => hσ (inv_eq_iff_eq_inv.mp h)
    change Finsupp.single σ⁻¹ (χ σ : ℂ) g = 0
    simp [Ne.symm hne]
  · simp

end NumberField
