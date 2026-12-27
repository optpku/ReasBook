/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Order.Interval.Finset.Defs
public import NumberFields_Keune_2023.Ch3.Definition_3_18

@[expose] public section

namespace ZMod

noncomputable instance instDecidablePredIsSquare (n : ℕ) [NeZero n] :
    DecidablePred (IsSquare : ZMod n → Prop) :=
  fun a ↦ decidable_of_iff (∃ r, a = r * r) (isSquare_iff_exists_mul_self a).symm

noncomputable instance instDecidablePredIsQuadraticResidue (p : ℕ) [NeZero p] :
    DecidablePred (IsQuadraticResidue p) := fun a ↦ by
  unfold IsQuadraticResidue
  infer_instance

noncomputable def QuadrantResidueCount (p n : ℕ) [NeZero p] : ℕ :=
  ((Finset.Icc ((p - n + 1 : ℕ) : ℤ) ((p - 1 : ℕ) : ℤ)).filter
      (fun a : ℤ ↦ IsQuadraticResidue p a)).card

noncomputable def partResidueCount (p : ℕ) [NeZero p] (L U : ℤ) : ℕ :=
  ((Finset.Icc L U).filter (fun a : ℤ ↦ IsQuadraticResidue p a)).card

end ZMod
