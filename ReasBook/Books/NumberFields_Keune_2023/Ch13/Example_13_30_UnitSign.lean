/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch4.Exercise_4_169_NarrowClassGroup
public import Mathlib.Algebra.Group.TypeTags.Basic
public import Mathlib.GroupTheory.QuotientGroup.Defs
public import Mathlib.Data.ZMod.Basic

@[expose] public section

open scoped NumberField nonZeroDivisors

noncomputable section

universe u

namespace NumberField

variable (K : Type u) [Field K] [NumberField K]

abbrev RealPlace : Type u := { w : InfinitePlace K // w.IsReal }

def unitSignAt (v : Kˣ) (w : RealPlace K) : Multiplicative (ZMod 2) :=
  if 0 < w.1.embedding_of_isReal w.2 (v : K) then 1 else Multiplicative.ofAdd 1

omit [NumberField K] in
theorem unitSignAt_eq_one_iff (v : Kˣ) (w : RealPlace K) :
    unitSignAt K v w = 1 ↔ 0 < w.1.embedding_of_isReal w.2 (v : K) := by
  by_cases h : 0 < w.1.embedding_of_isReal w.2 (v : K) <;> simp [unitSignAt, h]

def unitSign : Kˣ →* (RealPlace K → Multiplicative (ZMod 2)) where
  toFun v := fun w ↦ unitSignAt K v w
  map_one' := by
    funext w
    exact (unitSignAt_eq_one_iff K 1 w).2 (by simp)
  map_mul' a b := by
    funext w
    let f := w.1.embedding_of_isReal w.2
    have ha : f (a : K) ≠ 0 := (map_ne_zero f).2 a.ne_zero
    have hb : f (b : K) ≠ 0 := (map_ne_zero f).2 b.ne_zero
    change unitSignAt K (a * b) w = unitSignAt K a w * unitSignAt K b w
    unfold unitSignAt
    change (if 0 < f ((a : K) * (b : K)) then 1 else Multiplicative.ofAdd 1) =
      (if 0 < f (a : K) then 1 else Multiplicative.ofAdd 1) *
        (if 0 < f (b : K) then 1 else Multiplicative.ofAdd 1)
    rw [map_mul]
    rcases ha.lt_or_gt with ha | ha <;> rcases hb.lt_or_gt with hb | hb
    · rw [if_pos (mul_pos_of_neg_of_neg ha hb), if_neg ha.not_gt, if_neg hb.not_gt]
      decide
    · simp [ha.not_gt, hb, (mul_neg_of_neg_of_pos ha hb).not_gt]
    · simp [ha, hb.not_gt, (mul_neg_of_pos_of_neg ha hb).not_gt]
    · simp [ha, hb, mul_pos ha hb]

open scoped Classical in

noncomputable instance realPlaceFintype : Fintype (RealPlace K) := inferInstance

end NumberField
