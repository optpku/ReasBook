/-
Authors: Yankun Wang
-/

module

public import Mathlib.Probability.Distributions.Geometric
public import Mathlib.Probability.HasLaw
public import Mathlib.Data.PNat.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.MeasureTheory.MeasurableSpace.Constructions

/-!
# The geometric law on the positive integers and its tail

The reusable owner behind Exercise 8.12.3. Mathlib's `geometricMeasure p` counts the failures
before the first success on `ℕ`; the source instead works with a positive-integer-valued random
variable. The law `geometricLawOnOfTail q` is the corresponding law on `ℕ+` whose success
probability is `1 - q`, so that its atom mass at `k : ℕ+` is `q ^ (k - 1) - q ^ k`.

The source-tail event `{ω | i ≤ X ω}`, its real mass, the atom formula, the normalization, the
degenerate case `q = 1`, and the tail characterization of the law live here; the labeled
source-facing theorem stays in `Ch8/Exercise_8_12_3.lean`.

`ℕ+` is definitionally the subtype `{n : ℕ // 0 < n}`, so the measurable space below is exactly
the canonical subtype measurable space; it is made a reducible instance so that the `ℕ`-indexed
`geometricMeasure` and the `ℕ+`-indexed law use the same measurable structure.
-/

open MeasureTheory ProbabilityTheory

open scoped ENNReal

@[expose] public section

/-- Measurable space on the positive integers `ℕ+`, namely the canonical subtype measurable space
of `{n : ℕ // 0 < n}`. It is reducible so that `ℕ+`-valued functions and the `ℕ`-indexed
`geometricMeasure` share one measurable structure. -/
@[reducible] instance instMeasurableSpacePNat : MeasurableSpace ℕ+ :=
  Subtype.instMeasurableSpace

namespace ProbabilityTheory

/-- The `ℕ+`-indexed geometric law with failure parameter `q : unitInterval`: the pushforward of
`geometricMeasure` with success probability `1 - q` along `n ↦ n + 1`, so that the mass at
`k : ℕ+` is `q ^ (k - 1) - q ^ k = q ^ (k - 1) * (1 - q)`, the source's geometric distribution
with success probability `p = 1 - q`. For `q = 1` (success probability `0`) this is the degenerate
law at `1`. -/
noncomputable def geometricLawOnOfTail (q : unitInterval) : Measure ℕ+ :=
  Measure.map (fun n : ℕ ↦ (⟨n + 1, Nat.succ_pos n⟩ : ℕ+))
    (geometricMeasure (unitInterval.symm q))

/-- Defining equation of `geometricLawOnOfTail`: it is the pushforward of `geometricMeasure`
with success probability `1 - q` along `n ↦ n + 1`. -/
theorem geometricLawOnOfTail_def (q : unitInterval) :
    geometricLawOnOfTail q =
      Measure.map (fun n : ℕ ↦ (⟨n + 1, Nat.succ_pos n⟩ : ℕ+))
        (geometricMeasure (unitInterval.symm q)) := sorry

/-- The source-tail event `{ω | i ≤ X ω}` that `X` is at least `i`, for a positive-integer-valued
random variable `X : Ω → ℕ+`. -/
def tailEvent {Ω : Type*} (X : Ω → ℕ+) (i : ℕ+) : Set Ω := {ω | i ≤ X ω}

/-- Membership form of `tailEvent`: `ω` lies in it exactly when `i ≤ X ω`. -/
theorem mem_tailEvent_iff {Ω : Type*} (X : Ω → ℕ+) (i : ℕ+) (ω : Ω) :
    ω ∈ tailEvent X i ↔ i ≤ X ω := sorry

/-- The `ℕ+`-indexed geometric law is a probability measure: it is the image of the probability
measure `geometricMeasure` with success probability `1 - q` under `n ↦ n + 1`. -/
instance isProbabilityMeasure_geometricLawOnOfTail (q : unitInterval) :
    IsProbabilityMeasure (geometricLawOnOfTail q) :=
  Measure.isProbabilityMeasure_map (measurable_of_countable _).aemeasurable

/-- Atom formula of the `ℕ+`-indexed geometric law: the mass at `k : ℕ+` is
`q ^ (k - 1) - q ^ k`, the source's `q ^ (k - 1) * (1 - q)`. -/
theorem geometricLawOnOfTail_singleton (q : unitInterval) (hq : (q : ℝ) < 1) (k : ℕ+) :
    geometricLawOnOfTail q {k} =
      ENNReal.ofReal ((q : ℝ) ^ ((k : ℕ) - 1) - (q : ℝ) ^ (k : ℕ)) := sorry

/-- Real form of the atom formula: the real mass at `k : ℕ+` is `q ^ (k - 1) - q ^ k`. -/
theorem geometricLawOnOfTail_apply (q : unitInterval) (hq : (q : ℝ) < 1) (k : ℕ+) :
    (geometricLawOnOfTail q).real {k} =
      (q : ℝ) ^ ((k : ℕ) - 1) - (q : ℝ) ^ (k : ℕ) := sorry

/-- Normalization of the `ℕ+`-indexed geometric law: its atoms sum to `1`. -/
theorem geometricLawOnOfTail_hasSum (q : unitInterval) :
    HasSum (fun k : ℕ+ ↦ geometricLawOnOfTail q {k}) 1 := sorry

/-- The degenerate case `q = 1`: the geometric law with success probability `0` is the point mass
at `1`. -/
theorem geometricLawOnOfTail_one :
    geometricLawOnOfTail 1 = Measure.dirac (1 : ℕ+) := sorry

/-- Characterization: the law of a positive-integer-valued random variable `X` is
`geometricLawOnOfTail q` exactly when its tail masses are `P[X ≥ i] = q ^ (i - 1)` for every
`i : ℕ+`. -/
theorem hasLaw_geometricLawOnOfTail_iff {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (X : Ω → ℕ+) (hX : AEMeasurable X P)
    (q : unitInterval) (hq : (q : ℝ) < 1) :
    HasLaw X (geometricLawOnOfTail q) P ↔
      ∀ i : ℕ+, P (tailEvent X i) = ENNReal.ofReal ((q : ℝ) ^ ((i : ℕ) - 1)) := sorry

end ProbabilityTheory
