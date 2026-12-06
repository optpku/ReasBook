/-
Authors: Yankun Wang
-/

module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Partial sums of a step family

The position after `n` steps of a walk whose increments are given by a family
`Y : ℕ → Ω → ℝ`. This module is independent of any probability structure and is imported by the
Exercises on simple random walks.
-/

open MeasureTheory

universe u

@[expose] public section

namespace Ch8

/-- The position after `n` steps, `walkSum Y n ω = Y 0 ω + Y 1 ω + ⋯ + Y (n - 1) ω`, i.e. the
partial sum `∑ i ∈ Finset.range n, Y i ω` of a step family `Y : ℕ → Ω → ℝ`. -/
noncomputable def walkSum {Ω : Type u} (Y : ℕ → Ω → ℝ) (n : ℕ) : Ω → ℝ :=
  fun ω ↦ ∑ i ∈ Finset.range n, Y i ω

/-- The defining equation of `walkSum`: `walkSum Y n ω = ∑ i ∈ Finset.range n, Y i ω`. -/
theorem walkSum_apply {Ω : Type u} (Y : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    walkSum Y n ω = ∑ i ∈ Finset.range n, Y i ω := rfl

/-- The walk has not moved before the first step: `walkSum Y 0 = 0`. -/
theorem walkSum_zero {Ω : Type u} (Y : ℕ → Ω → ℝ) : walkSum Y 0 = fun _ ↦ 0 := rfl

end Ch8

end
