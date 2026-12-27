/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch10.Definition_10_18
public import Mathlib.NumberTheory.Ostrowski

/-! # Theorem 10.8 · Keune, *Number Fields* -/

@[expose] public section

namespace Rat.AbsoluteValue

theorem equiv_real_of_isArchimedean (f : AbsoluteValue ℚ ℝ) (hf : f.IsArchimedean) :
    f.IsEquiv Rat.AbsoluteValue.real := by
  apply Rat.AbsoluteValue.equiv_real_of_unbounded
  obtain ⟨n, _, hn⟩ := hf
  exact fun h ↦ (not_lt_of_ge (h n)) hn

theorem isArchimedean_iff_not_forall_le_one (f : AbsoluteValue ℚ ℝ) :
    f.IsArchimedean ↔ ¬ ∀ n : ℕ, f n ≤ 1 := by
  constructor
  · rintro ⟨n, _, hn⟩ h
    exact (not_lt_of_ge (h n)) hn
  · intro h
    obtain ⟨n, hn⟩ := Classical.not_forall.mp h
    refine ⟨n, ?_, lt_of_not_ge hn⟩
    rintro rfl
    exact hn (by simp)

end Rat.AbsoluteValue
