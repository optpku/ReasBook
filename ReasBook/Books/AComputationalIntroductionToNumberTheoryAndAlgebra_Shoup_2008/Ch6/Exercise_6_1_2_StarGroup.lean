/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Order.Positive.Field
public import Mathlib.Algebra.Group.TransferInstance
public import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

namespace Ch6

/-- The carrier for the operation in Shoup, Exercise 6.2. -/
def StarCarrier := {x : ℝ // 1 < x}

/-- The book's proposed multiplication. -/
noncomputable def star (a b : ℝ) : ℝ := a*b-a-b+2

theorem star_mem (a b : ℝ) (ha : 1<a) (hb : 1<b) : 1<star a b := by
  have h := mul_pos (sub_pos.mpr ha) (sub_pos.mpr hb)
  unfold star
  linarith

/-- Subtracting one turns the proposed multiplication into multiplication of positive reals. -/
noncomputable def starEquiv : StarCarrier ≃ {x : ℝ // 0<x} where
  toFun a := ⟨a.val - 1, sub_pos.mpr a.property⟩
  invFun b := ⟨1 + b.val, lt_add_of_pos_right _ b.property⟩
  left_inv a := by apply Subtype.ext; change 1 + (a.val - 1) = a.val; ring
  right_inv b := by apply Subtype.ext; change 1 + b.val - 1 = b.val; ring

noncomputable instance instStarCommGroup : CommGroup StarCarrier := starEquiv.commGroup

theorem star_mul_apply (a b : StarCarrier) : (a*b).val=star a.val b.val := by
  change 1+(a.val-1)*(b.val-1)=star a.val b.val
  unfold star
  ring

theorem star_one_val : (1 : StarCarrier).val=2 := by
  change (1:ℝ)+1=2
  norm_num

theorem star_inv_val (a : StarCarrier) : a⁻¹.val=1+(a.val-1)⁻¹ := rfl

theorem star_comm (a b : StarCarrier) : a*b=b*a := mul_comm a b

noncomputable def starEquivMul : StarCarrier ≃* {x : ℝ // 0<x} := starEquiv.mulEquiv

end Ch6
