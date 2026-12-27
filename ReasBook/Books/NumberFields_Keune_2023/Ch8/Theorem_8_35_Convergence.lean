/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.NumberTheory.LSeries.Basic

@[expose] public section

noncomputable section

namespace NumberTheory.LSeries

open Filter

open scoped Topology

open Classical in

def OrderedHasSum (f : ℕ → ℂ) (s a : ℂ) : Prop :=
  Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.Icc 1 N, LSeries.term f s n) atTop (𝓝 a)

def Converges (f : ℕ → ℂ) (s : ℂ) : Prop :=
  ∃ a : ℂ, OrderedHasSum f s a

noncomputable def orderedSum (f : ℕ → ℂ) (s : ℂ) : ℂ :=
  @dite ℂ (Converges f s) (Classical.propDecidable (Converges f s))
    (fun h ↦ Classical.choose h) (fun _ ↦ 0)

end NumberTheory.LSeries
