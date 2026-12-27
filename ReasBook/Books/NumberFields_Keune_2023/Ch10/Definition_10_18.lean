/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.Algebra.Order.AbsoluteValue.Basic
public import Mathlib.Analysis.AbsoluteValue.Equivalence

@[expose] public section

universe u

namespace AbsoluteValue

variable {K : Type u} [Field K]

def IsArchimedean (v : AbsoluteValue K ℝ) : Prop :=
  ∃ n : ℕ, n ≠ 0 ∧ 1 < v (n : K)

def IsNonarchimedean (v : AbsoluteValue K ℝ) : Prop :=
  v.IsNontrivial ∧ ∀ n : ℤ, v (n : K) ≤ 1

end AbsoluteValue
