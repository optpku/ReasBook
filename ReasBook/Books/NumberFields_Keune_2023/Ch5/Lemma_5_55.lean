/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem
public import NumberFields_Keune_2023.Ch5.Remark_5_88_Mesh

/-! # Lemma 5.32 · Keune, *Number Fields* -/

@[expose] public section

universe u

open NumberField NumberField.InfinitePlace
open NumberField.Units.dirichletUnitTheorem
open scoped NumberField

namespace NumberField.Units

noncomputable section

variable (K : Type u) [Field K] [NumberField K]

theorem exists_unit_psiUnit_neg (w₁ : InfinitePlace K) :
    ∃ ε : (𝓞 K)ˣ, ∀ w : InfinitePlace K, w ≠ w₁ → psiUnit K ε w < 0 := by
  obtain ⟨ε, hε⟩ := exists_unit K w₁
  refine ⟨ε, fun w hw ↦ ?_⟩
  rw [psiUnit_apply]
  exact mul_neg_of_pos_of_neg (by exact_mod_cast (mult_pos (w := w))) (hε w hw)

end

end NumberField.Units
