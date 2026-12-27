/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch10.Proposition_10_23_ValuationRing

/-! # Proposition 10.9 · Keune, *Number Fields* -/

@[expose] public section

noncomputable section

universe u

namespace AbsoluteValue

variable {K : Type u} [Field K]

theorem closedUnitBall_isLocalRing (v : AbsoluteValue K ℝ) (hv : v.IsNonarchimedean) :
    IsLocalRing (closedUnitBallValuationSubring_of_isNonarchimedean v hv) := inferInstance

theorem mem_maximalIdeal_closedUnitBall_iff (v : AbsoluteValue K ℝ) (hv : v.IsNonarchimedean)
    (x : closedUnitBallValuationSubring_of_isNonarchimedean v hv) :
    x ∈ IsLocalRing.maximalIdeal (closedUnitBallValuationSubring_of_isNonarchimedean v hv) ↔
      v (x : K) < 1 :=
  v.mem_maximalIdeal_closedUnitBallValuationSubring_iff (v.isNonarchimedeanOfProject hv) x

end AbsoluteValue
