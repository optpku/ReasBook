/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm

@[expose] public section

noncomputable section

universe u

open scoped NumberField nonZeroDivisors

open Ideal

namespace NumberField.Ideal

noncomputable def countOfNorm (K : Type u) [Field K] [NumberField K] (n : ℕ) : ℕ :=
  Nat.card {I : (Ideal (𝓞 K))⁰ // absNorm (I : Ideal (𝓞 K)) = n}

noncomputable def countOfNormLe (K : Type u) [Field K] [NumberField K] (N : ℕ) : ℕ :=
  ∑ n ∈ Finset.Icc 1 N, countOfNorm K n

noncomputable def counting_jK (K : Type u) [Field K] [NumberField K] (n : ℕ) : ℕ :=
  Nat.card {I : Ideal (𝓞 K) // absNorm I = n}

end NumberField.Ideal
