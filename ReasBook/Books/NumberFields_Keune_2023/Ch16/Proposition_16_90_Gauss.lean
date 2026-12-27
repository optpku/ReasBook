/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch16.Proposition_16_55_GaussianLambda
public import Mathlib.Tactic.LinearCombination
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

@[expose] public noncomputable section
universe u
open scoped WithZero

namespace GaussianInt.Quartic
set_option backward.isDefEq.respectTransparency false
local notation "ℓ" => NumberField.gaussianLambda
local notation "ι₄" => (Zsqrtd.sqrtd : GaussianInt)

variable {E : Type u} [Field E]

/-- Eigenvector of the permutation z ↦ z² of the primitive fifth roots. -/
def gauss (i z : E) := z - z^4 - i * (z^2 - z^3)

lemma gauss_square_action {i z : E} (hi : i ^ 2 = -1) (hz : z ^ 5 = 1) :
    gauss i (z^2) = i * gauss i z := by
  unfold gauss
  linear_combination (i*z-z^3) * hz + (z^2-z^3) * hi

set_option maxHeartbeats 900000 in
lemma gauss_fourth {i z : E} (hi : i ^ 2 = -1) (h : IsPrimitiveRoot z 5) :
    gauss i z ^ 4 = 5 * (-1 + 2*i)^2 := by
  have hz := h.pow_eq_one
  have hm : z^4+z^3+z^2+z+1 = 0 := by
    apply (mul_eq_zero.mp (show (z^4+z^3+z^2+z+1)*(z-1) = 0 from by
      linear_combination hz)).resolve_right
    exact sub_ne_zero.mpr (h.ne_one (by decide))
  let t := z+z^4-z^2-z^3
  have h1 : (z-z^4)^2 - (z^2-z^3)^2 = -t := by
    dsimp [t]
    linear_combination (z^3-z) * hz
  have h2 : (z-z^4)*(z^2-z^3) = -t := by
    dsimp [t]
    linear_combination (z^2-z) * hz
  have h3 : t^2 = 5 := by
    dsimp [t]
    linear_combination (z^3-2*z^2-z+4) * hz - hm
  have hs : gauss i z ^ 2 = (-1+2*i)*t := by
    unfold gauss
    linear_combination h1 - 2*i*h2 + (z^2-z^3)^2 * hi
  change gauss i z ^ (2*2:ℕ) = _
  rw [pow_mul,hs,mul_pow,h3,mul_comm]

end GaussianInt.Quartic
