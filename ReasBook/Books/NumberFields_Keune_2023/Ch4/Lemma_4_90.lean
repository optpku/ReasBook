/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch4.Lemma_4_90_InfiniteContinuedFraction
public import Mathlib.Algebra.ContinuedFractions.Computation.ApproximationCorollaries
public import Mathlib.Algebra.Order.Floor.Defs

/-! # Lemma 4.48 · Keune, *Number Fields* -/

@[expose] public section

namespace ContinuedFraction

theorem floor_cfValue (a : ℕ → ℤ) (ha : ∀ n : ℕ, 0 < a (n + 1)) :
    ⌊cfValue a⌋ = a 0 := Int.floor_eq_iff.mpr ⟨(cfValue_mem_Ioo a ha).1.le,(cfValue_mem_Ioo a ha).2⟩

end ContinuedFraction
