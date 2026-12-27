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
public import NumberFields_Keune_2023.Ch3.Remark_3_20_ResidueCount

@[expose] public section

namespace ZMod

open Finset

noncomputable instance instDecidablePredIsQuadraticNonresidue (p : ℕ) [NeZero p] :
    DecidablePred (IsQuadraticNonresidue p) := fun a ↦ by
  unfold IsQuadraticNonresidue
  infer_instance

noncomputable def residueExcess (p : ℕ) [NeZero p] (L U : ℤ) : ℤ :=
  (((Icc L U).filter (fun a : ℤ ↦ IsQuadraticResidue p a)).card : ℤ) -
    (((Icc L U).filter (fun a : ℤ ↦ IsQuadraticNonresidue p a)).card : ℤ)

noncomputable def residueExcess_firstHalf (p : ℕ) [NeZero p] : ℤ :=
  residueExcess p 1 (((p - 1) / 2 : ℕ) : ℤ)

end ZMod
