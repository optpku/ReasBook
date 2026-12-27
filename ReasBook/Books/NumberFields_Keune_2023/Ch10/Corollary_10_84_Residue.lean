/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.Topology.Algebra.Valued.ValuedField
public import Mathlib.Topology.Algebra.UniformRing
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Mathlib.RingTheory.Valuation.Integers
public import Mathlib.RingTheory.Valuation.ValuationRing

@[expose] public section

noncomputable section

open scoped Valued WithZero

universe u

namespace Valued

variable (K : Type u) [Field K] [Valued K ℤᵐ⁰]

lemma mem_integer_completion_coe (x : 𝒪[K]) :
    ((x : K) : UniformSpace.Completion K) ∈ 𝒪[UniformSpace.Completion K] := by
  rw [Valuation.mem_integer_iff, valuedCompletion_apply (K := K)]
  exact (Valuation.mem_integer_iff (R := K) (v := Valued.v) (r := (x : K))).mp x.2

def integerHomCompletion : 𝒪[K] →+* 𝒪[UniformSpace.Completion K] :=
  ((UniformSpace.Completion.coeRingHom.comp (Subring.subtype 𝒪[K])).codRestrict
    𝒪[UniformSpace.Completion K] (mem_integer_completion_coe K))

end Valued
