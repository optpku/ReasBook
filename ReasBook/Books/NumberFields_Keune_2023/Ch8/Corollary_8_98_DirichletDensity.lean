/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.NumberField.DedekindZeta
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm
public import Mathlib.Topology.Order.Basic

@[expose] public section

noncomputable section

universe u

open Filter

open scoped Topology NumberField

namespace NumberField

noncomputable def primeDirichletSeries (K : Type u) [Field K] [NumberField K]
    (P : Set (Ideal (𝓞 K))) (s : ℝ) : ℝ :=
  ∑' p : {p : Ideal (𝓞 K) // p ∈ P}, (Ideal.absNorm (p : Ideal (𝓞 K)) : ℝ) ^ (-s)

def HasDirichletDensity (K : Type u) [Field K] [NumberField K]
    (P : Set (Ideal (𝓞 K))) (δ : ℝ) : Prop :=
  Tendsto
    (fun s : ℝ ↦
      primeDirichletSeries K P s / primeDirichletSeries K {p : Ideal (𝓞 K) | p.IsMaximal} s)
    (𝓝[>] 1) (𝓝 δ)

end NumberField
