/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch4.Theorem_4_103_Involution
public import NumberFields_Keune_2023.Ch4.Definition_4_101
public import NumberFields_Keune_2023.Ch4.Example_4_117_Involution
public import NumberFields_Keune_2023.Ch4.Theorem_4_102_ContinuedFraction
public import Mathlib.Algebra.Ring.Periodic

/-! # Theorem 4.60 · Keune, *Number Fields* -/

@[expose] public section

noncomputable section

namespace RealQuadratic

theorem negInvConj_isReduced' {γ : ℝ} (hγ : IsReduced γ) : IsReduced (negInvConj γ) :=
  negInvConj_isReduced hγ

theorem digits_negInvConj_reverse {γ : ℝ} (hγ : IsReduced γ) {n : ℕ} (hn : 0 < n)
    (hper : Function.Periodic (ContinuedFraction.digits γ) n) (k : ℕ) :
    ContinuedFraction.digits (negInvConj γ) k =
      ContinuedFraction.digits γ ((n - 1 - k % n) % n) :=
  cf_reverse hγ hn hper k

end RealQuadratic
