/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch15.Proposition_15_57
public import Mathlib.FieldTheory.Galois.Abelian

/-! # Theorem 15.40 · Keune, *Number Fields* -/

@[expose] public section

namespace NumberField.InfinitePlace

universe u

/-- An infinite place outside the conductor of an abelian extension is
unramified in the extension. -/
theorem isUnramifiedIn_of_isAbelianGalois_of_notMem_infinitePart
    {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L]
    [Algebra K L] [IsAbelianGalois K L]
    (f : Modulus K) (hf : f.IsExtensionConductor L)
    (w : InfinitePlace K) (hw : w ∉ f.infinitePart) : w.IsUnramifiedIn L := by
  exact NFSplit.infinite_full f hf.1 w hw

end NumberField.InfinitePlace
