/-
Authors: Yankun Wang
-/

module

public import Mathlib.MeasureTheory.Measure.MeasureSpace
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-!
# Exercise 8.12.1 (book Exercise 8.72): continuity from below

For an increasing family of events `A i` with union `⋃ i, A i`, the probabilities `P (A i)`
converge to `P (⋃ i, A i)`. Mathlib's canonical owner of this result is
`MeasureTheory.tendsto_measure_iUnion_atTop`; the declarations below are the source-facing
`ℕ`-indexed specialization for a probability measure, in the measure's native `ℝ≥0∞` form and in
real form via `ENNReal.toReal`.

The source indexes the events by `i ≥ 1`; here `A : ℕ → Set Ω` is a zero-based reindexing of that
family, which does not change the monotone union or the limit.
-/

noncomputable section

public section

universe u

open MeasureTheory Filter
open scoped ENNReal Topology

namespace MeasureTheory

/-- Exercise 8.12.1 (1) (book Exercise 8.72) — continuity from below: if `A : ℕ → Set Ω` is monotone
(`A i ⊆ A (i + 1)`, the Lean form of the source's `𝒜ᵢ ⊆ 𝒜ᵢ₊₁`) and `P` is a probability measure,
then `P (A n)` tends to `P (⋃ n, A n)`, the probability of `𝒜 := ⋃ᵢ 𝒜ᵢ`. This is the
`ℕ`-indexed specialization of `MeasureTheory.tendsto_measure_iUnion_atTop`. -/
theorem measure_iUnion_tendsto_nat {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {A : ℕ → Set Ω} (hA : Monotone A) (hmeas : ∀ n, MeasurableSet (A n)) :
    Tendsto (fun n ↦ P (A n)) atTop (𝓝 (P (⋃ n, A n))) :=
  sorry

/-- Exercise 8.12.1 (2) (book Exercise 8.72) — the real-valued form of continuity from below:
the real numbers `(P (A n)).toReal` tend to `(P (⋃ n, A n)).toReal`. All values are finite
because `P` is a probability measure, so this is the source's numerical statement
`P[𝒜] = lim P[𝒜ᵢ]`. -/
theorem measure_iUnion_tendsto_nat_toReal {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {A : ℕ → Set Ω} (hA : Monotone A) (hmeas : ∀ n, MeasurableSet (A n)) :
    Tendsto (fun n ↦ (P (A n)).toReal) atTop (𝓝 ((P (⋃ n, A n)).toReal)) :=
  sorry

end MeasureTheory

/-!
Canonical reuse: the source statement is the `ℕ`-indexed instance of mathlib's general
continuity-from-below theorem for measures on any countably generated `atTop` index.
-/
#check @MeasureTheory.tendsto_measure_iUnion_atTop

end
