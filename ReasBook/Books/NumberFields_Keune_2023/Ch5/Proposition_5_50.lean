/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch5.Proposition_5_50_Kernel

/-! # Proposition 5.28 · Keune, *Number Fields* -/

@[expose] public section

universe u

open NumberField NumberField.InfinitePlace
open NumberField.Units.dirichletUnitTheorem
open scoped NumberField

namespace NumberField.Units

noncomputable section

variable (K : Type u) [Field K] [NumberField K]

theorem psiUnitHom_ker : (psiUnitHom K).ker = (torsion K).toAddSubgroup := le_antisymm (ker_psiUnitHom_le_torsion K) (torsion_le_ker_psiUnitHom K)

theorem psiUnit_eq_zero_iff (ε : (𝓞 K)ˣ) :
    psiUnit K ε = 0 ↔ ε ∈ torsion K := mem_psiUnitHom_ker K (Additive.ofMul ε)

end

end NumberField.Units
