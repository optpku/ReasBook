/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.Algebra.Group.Subgroup.Map
public import Mathlib.Algebra.Group.TypeTags.Basic
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
public import Mathlib.RingTheory.ClassGroup.Basic
public import Mathlib.RingTheory.Norm.Defs

@[expose] public section

noncomputable section

universe u

open scoped NumberField nonZeroDivisors

namespace NumberField

variable {K : Type u}

def IsTotallyPositive [Field K] (α : K) : Prop :=
  ∀ (w : InfinitePlace K) (hw : w.IsReal), 0 < w.embedding_of_isReal hw α

end NumberField
