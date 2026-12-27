/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch15.Proposition_15_57_RealCriterion
public import NumberFields_Keune_2023.Ch15.Exercise_15_134_Kummer
public import NumberFields_Keune_2023.Ch13.Proposition_13_104_Conductor
public import NumberFields_Keune_2023.Ch20.Theorem_20_36_Modulus
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification

/-! # Proposition 15.38 · Keune, *Number Fields* -/

@[expose] public section

noncomputable section

universe u

namespace NumberField.InfinitePlace

variable {K L : Type u} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [FiniteDimensional K L]

theorem isUnramifiedIn_of_isKummerExtension_of_notMem_infinitePart {n : ℕ} (hn : n ≠ 0)
    (hK : IsKummerExtension n K L) (𝔣 : Modulus K) (h𝔣 : 𝔣.IsExtensionConductor L)
    (w : InfinitePlace K) (hw : w ∉ 𝔣.infinitePart) : w.IsUnramifiedIn L := by
  letI := hK.isAbelianGalois
  exact NFSplit.infinite_full 𝔣 h𝔣.1 w hw

end NumberField.InfinitePlace
