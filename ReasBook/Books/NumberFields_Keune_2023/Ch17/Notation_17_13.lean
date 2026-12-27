/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch17.Lemma_17_21_Filtration
public import NumberFields_Keune_2023.Ch17.Lemma_17_107_Herbrand
public import Mathlib.Data.ENat.Lattice
public import Mathlib.NumberTheory.LocalField.Basic

@[expose] public section

noncomputable section

open scoped ENat

universe u

namespace NumberField

namespace Ramification

variable {G : Type u} [Group G]

open Classical in

noncomputable def ramificationIndexTop (V : ℤ → Subgroup G) (σ : G) : ℕ∞ :=
  ⨅ i : ℕ, if σ ∈ V (i : ℤ) then (⊤ : ℕ∞) else (i : ℕ∞)

end Ramification

end NumberField
