/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Analysis.Convex.Basic

@[expose] public section

universe u

open scoped Pointwise

namespace Set

def IsSymmetric {α : Type u} [Neg α] (s : Set α) : Prop := ∀ ⦃x : α⦄, x ∈ s → -x ∈ s

end Set
