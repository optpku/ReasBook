/-
Authors: Yankun Wang
-/

module

public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
public import Mathlib.Data.Set.SymmDiff

/-!
# Exercise 8.1.2: comparing probabilities of events agreeing off a fixed event

For events `𝒜`, `ℬ`, `𝒞` of a probability space `(Ω, μ)`, writing `P[S] = μ.real S` for the
probability of an event `S`, if `𝒜` and `ℬ` coincide after intersecting with the complement of
`𝒞`, i.e. `𝒜 ∩ 𝒞ᶜ = ℬ ∩ 𝒞ᶜ`, then their probabilities differ by at most the probability of `𝒞`:

`|P[𝒜] - P[ℬ]| ≤ P[𝒞]`.

The source's events are measurable subsets of a probability space, so `𝒜`, `ℬ`, `𝒞` carry
`MeasurableSet` side conditions and `μ` is a probability measure.
-/

open MeasureTheory

open scoped symmDiff

public section

universe u

namespace ProbabilityTheory

/-- Exercise 8.1.2. For events `𝒜`, `ℬ`, `𝒞` of a probability space `(Ω, μ)` with
`𝒜 ∩ 𝒞ᶜ = ℬ ∩ 𝒞ᶜ`, one has `|P[𝒜] - P[ℬ]| ≤ P[𝒞]`, i.e.
`|μ.real 𝒜 - μ.real ℬ| ≤ μ.real 𝒞`, where `μ.real` is the real-valued measure `P[·]`. -/
theorem measureReal_abs_sub_le_of_compl_inter_eq {Ω : Type u} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {𝒜 ℬ 𝒞 : Set Ω} (h𝒜 : MeasurableSet 𝒜)
    (hℬ : MeasurableSet ℬ) (h𝒞 : MeasurableSet 𝒞) (h : 𝒜 ∩ 𝒞ᶜ = ℬ ∩ 𝒞ᶜ) :
    |μ.real 𝒜 - μ.real ℬ| ≤ μ.real 𝒞 := sorry

/-- If the symmetric difference `𝒜 ∆ ℬ` is contained in `𝒞`, then the real-valued measures of
`𝒜` and `ℬ` differ by at most the measure of `𝒞`. -/
theorem measureReal_abs_sub_le_of_subset_symmDiff {Ω : Type u} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {𝒜 ℬ 𝒞 : Set Ω} (h𝒜 : MeasurableSet 𝒜)
    (hℬ : MeasurableSet ℬ) (h𝒞 : MeasurableSet 𝒞) (h : 𝒜 ∆ ℬ ⊆ 𝒞) :
    |μ.real 𝒜 - μ.real ℬ| ≤ μ.real 𝒞 := sorry

/-
Canonical reuse. The measure-theoretic core is Mathlib's symmetric-difference bound
`MeasureTheory.abs_measureReal_sub_le_measureReal_symmDiff`, which gives
`|μ.real s - μ.real t| ≤ μ.real (s ∆ t)`. The hypothesis `𝒜 ∩ 𝒞ᶜ = ℬ ∩ 𝒞ᶜ` forces
`𝒜 ∆ ℬ ⊆ 𝒞` via `Set.inter_symmDiff_distrib_left` together with `Set.symmDiff_eq_empty`, so the
bound follows from `MeasureTheory.measureReal_mono`. The normalization `P[univ] = 1` refers to
`MeasureTheory.probReal_univ`.
-/
#check @MeasureTheory.abs_measureReal_sub_le_measureReal_symmDiff
#check @MeasureTheory.measureReal_mono
#check @Set.inter_symmDiff_distrib_left
#check @Set.symmDiff_eq_empty
#check @MeasureTheory.Measure.real

end ProbabilityTheory
