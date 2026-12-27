/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic

universe u

namespace NumberField

variable (K : Type u) [Field K] [NumberField K]

public abbrev Prime : Type u :=
  FinitePlace K ⊕ InfinitePlace K

public def Prime.finite (w : FinitePlace K) : Prime K := Sum.inl w

public def Prime.infinite (w : InfinitePlace K) : Prime K := Sum.inr w

public def Prime.IsFinite {K : Type u} [Field K] [NumberField K] (p : Prime K) : Prop :=
  ∃ w : FinitePlace K, p = Prime.finite K w

public def Prime.IsInfinite {K : Type u} [Field K] [NumberField K] (p : Prime K) : Prop :=
  ∃ w : InfinitePlace K, p = Prime.infinite K w

public def Prime.IsRealInfinite {K : Type u} [Field K] [NumberField K] (p : Prime K) : Prop :=
  ∃ w : InfinitePlace K, p = Prime.infinite K w ∧ w.IsReal

public def Prime.IsComplexInfinite {K : Type u} [Field K] [NumberField K] (p : Prime K) : Prop :=
  ∃ w : InfinitePlace K, p = Prime.infinite K w ∧ w.IsComplex

public theorem Prime.isFinite_finite {K : Type u} [Field K] [NumberField K]
    (w : FinitePlace K) : (Prime.finite K w).IsFinite :=
  ⟨w, rfl⟩

end NumberField
