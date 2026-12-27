/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.Algebra.Order.Ring.IsNonarchimedean
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.RingTheory.Valuation.ValuationRing

@[expose] public section

universe u

namespace AbsoluteValue

variable {K : Type u} [Field K]

def integer (v : AbsoluteValue K ℝ)
    (h : _root_.IsNonarchimedean (fun x : K => v x)) : Subring K where
  carrier := { x | v x ≤ 1 }
  zero_mem' := by simp
  one_mem' := by simp
  add_mem' {x y} hx hy := by
    simp only [Set.mem_setOf_eq] at hx hy ⊢
    exact (h x y).trans (max_le hx hy)
  mul_mem' {x y} hx hy := by
    simp only [Set.mem_setOf_eq] at hx hy ⊢
    rw [AbsoluteValue.map_mul]
    exact mul_le_one₀ hx (v.nonneg y) hy
  neg_mem' {x} hx := by
    simp only [Set.mem_setOf_eq] at hx ⊢
    rwa [AbsoluteValue.map_neg]

theorem mem_integer_iff (v : AbsoluteValue K ℝ) (h : _root_.IsNonarchimedean (fun x : K => v x))
    (x : K) : x ∈ v.integer h ↔ v x ≤ 1 :=
  Iff.rfl

theorem integer_one_mem (v : AbsoluteValue K ℝ) (h : _root_.IsNonarchimedean (fun x : K => v x)) :
    (1 : K) ∈ v.integer h :=
  one_mem _

theorem integer_zero_mem (v : AbsoluteValue K ℝ) (h : _root_.IsNonarchimedean (fun x : K => v x)) :
    (0 : K) ∈ v.integer h :=
  zero_mem _

theorem integer_mul_mem (v : AbsoluteValue K ℝ) (h : _root_.IsNonarchimedean (fun x : K => v x))
    {x y : K} (hx : x ∈ v.integer h) (hy : y ∈ v.integer h) : x * y ∈ v.integer h :=
  mul_mem hx hy

theorem integer_add_mem (v : AbsoluteValue K ℝ) (h : _root_.IsNonarchimedean (fun x : K => v x))
    {x y : K} (hx : x ∈ v.integer h) (hy : y ∈ v.integer h) : x + y ∈ v.integer h :=
  add_mem hx hy

theorem integer_neg_mem (v : AbsoluteValue K ℝ) (h : _root_.IsNonarchimedean (fun x : K => v x))
    {x : K} (hx : x ∈ v.integer h) : -x ∈ v.integer h :=
  neg_mem hx

theorem integer_coe_lt_one (v : AbsoluteValue K ℝ) (h : _root_.IsNonarchimedean (fun x : K => v x))
    (x : v.integer h) : v (x : K) ≤ 1 :=
  x.2

end AbsoluteValue
