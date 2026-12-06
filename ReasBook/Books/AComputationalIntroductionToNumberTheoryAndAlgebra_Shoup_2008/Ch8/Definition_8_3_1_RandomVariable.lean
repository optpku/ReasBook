/-
Authors: Yankun Wang
-/

module

public import Mathlib.MeasureTheory.Measure.MeasureSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Data.Set.Finite.Basic

/-!
# Random variables and the event `X = s`

The reusable owners behind Definition 8.3.1 of the book. A random variable on a finite sample space
`Ω` with values in an arbitrary set `S` is a plain function `X : Ω → S` against an ambient
probability distribution `P : PMF Ω`; no mathlib owner is needed for the bare function or for
`PMF Ω`, so the primary reusable content is

* `ProbabilityTheory.rvEvent X s`, the source's event "`X = s`", i.e. the preimage `X ⁻¹' {s}`;
* `ProbabilityTheory.rvEvent_toMeasure_eq_sum`, the source's identity
  `P[X = s] = ∑_{ω ∈ X⁻¹({s})} P(ω)` on a finite sample space, stated over `Finset.univ`;
* `ProbabilityTheory.PMF.map_apply_singleton_eq_fiber_sum`, the same identity for the point mass
  `(p.map X) s` of the law of `X`, i.e. of `p.toMeasure (rvEvent X s)`, written as a sum over all of
  `Ω` with an indicator;
* `ProbabilityTheory.rvEvent_toMeasure_toReal_eq_sum`, the real-valued reading of the same point
  mass, and `ProbabilityTheory.rvRealEvent_eq_empty_of_notMem_range` /
  `ProbabilityTheory.rvRealEvent_eq_univ_iff`, describing when a real-valued event is empty or
  everything.

These are genuinely primitive across §8.3 (point masses `P[X = s]`, distributions, independence), so
they live in this directly importable module; the labeled source-facing entry in
`Ch8/Definition_8_3_1.lean` is a thin consumer.
-/

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

@[expose] public section

namespace ProbabilityTheory

universe u v

/-- `rvEvent X s` is the source's event "`X = s`" for a random variable `X : Ω → S` and a value
`s : S`: the set of sample points `ω` with `X ω = s`, i.e. the preimage `X ⁻¹' {s}`. This is the
concrete event data whose measure is the point mass `P[X = s]`. -/
def rvEvent {Ω : Type u} {S : Type v} (X : Ω → S) (s : S) : Set Ω := X ⁻¹' {s}

/-- Defining equation of `rvEvent`: the event "`X = s`" is the set of points `ω` with `X ω = s`. -/
theorem rvEvent_def {Ω : Type u} {S : Type v} (X : Ω → S) (s : S) : rvEvent X s = {ω | X ω = s} :=
  by rfl

/-- Membership form of `rvEvent`: `ω` lies in the event "`X = s`" exactly when `X ω = s`. -/
theorem mem_rvEvent_iff {Ω : Type u} {S : Type v} (X : Ω → S) (s : S) (ω : Ω) :
    ω ∈ rvEvent X s ↔ X ω = s := by rfl

/-- Point-mass form on a finite sample space: the mass
`P[X = s] = p.toMeasure (X ⁻¹' {s})` of the event that `X : Ω → S` takes the value `s` is the sum
`∑_{ω : Ω, X ω = s} P(ω)` of the distribution `p` over the exact finite carrier `Finset.univ`
filtered by `X ω = s`, matching the source's `P[X = s] = ∑_{ω ∈ X⁻¹({s})} P(ω)`. The
`ENNReal`-valued sum is the `ℝ≥0∞` reading of the probability distribution. -/
theorem rvEvent_toMeasure_eq_sum {Ω : Type u} {S : Type v} [MeasurableSpace Ω] [MeasurableSpace S]
    [Fintype Ω] [MeasurableSingletonClass Ω] [MeasurableSingletonClass S] [DecidableEq S] (p : PMF Ω) (X : Ω → S) (s : S) :
    p.toMeasure (rvEvent X s) = ∑ ω ∈ Finset.univ.filter (fun ω ↦ X ω = s), p ω := by
  rw [p.toMeasure_apply_fintype, Finset.sum_filter]
  refine Finset.sum_congr rfl (fun ω _ => ?_)
  by_cases h : X ω = s <;> simp [rvEvent, h]

/-- Real-valued point mass on a finite sample space: the real number `P[X = s]` cast out of the
`ℝ≥0∞`-valued probability is the finite sum `∑_{ω : Ω, X ω = s} (p ω).toReal` of the point masses of
`p` over the fiber of `s`. -/
theorem rvEvent_toMeasure_toReal_eq_sum {Ω : Type u} {S : Type v} [MeasurableSpace Ω]
    [MeasurableSpace S] [Fintype Ω] [MeasurableSingletonClass Ω] [MeasurableSingletonClass S] [DecidableEq S] (p : PMF Ω)
    (X : Ω → S) (s : S) :
    (p.toMeasure (rvEvent X s)).toReal =
      ∑ ω ∈ Finset.univ.filter (fun ω ↦ X ω = s), (p ω).toReal := by
  rw [rvEvent_toMeasure_eq_sum]
  exact ENNReal.toReal_sum (fun ω _ => p.apply_ne_top ω)

/-- Passage from the finite-sum form to the law `p.map X` of `X`: on a finite sample space, the
point mass of `s` under `p.map X` is the same sum of `p ω` over the fiber `{ω | X ω = s}`, written
over all of `Ω` with an indicator. This is mathlib's `PMF.map_apply` combined with the finiteness
of `Ω`, and is the source's `P[X = s] = ∑_{ω ∈ X⁻¹({s})} P(ω)` read as the law of `X`. -/
theorem PMF.map_apply_singleton_eq_fiber_sum {Ω : Type u} {S : Type v} [Fintype Ω] [DecidableEq S]
    (p : PMF Ω) (X : Ω → S) (s : S) :
    (p.map X) s = ∑ ω : Ω, if s = X ω then p ω else 0 := by
  classical
  rw [PMF.map_apply, tsum_fintype]
  congr 1
  funext ω
  by_cases h : s = X ω <;> simp [h]

/-- Specification form of `PMF.map_apply_singleton_eq_fiber_sum`: the point mass of `s` under the
law `p.map X` of `X` is the sum of `p` over the finite fiber `{ω | X ω = s}`. -/
theorem PMF.map_apply_singleton_eq_fiber_sum_spec {Ω : Type u} {S : Type v} [Fintype Ω]
    [DecidableEq S] (p : PMF Ω) (X : Ω → S) (s : S) :
    (p.map X) s = ∑ ω ∈ Finset.univ.filter (fun ω ↦ X ω = s), p ω := by
  rw [PMF.map_apply_singleton_eq_fiber_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl (fun ω _ => ?_)
  by_cases h : X ω = s <;> simp [h, Ne.symm]

/-- Equality of the two presentations of the source's point mass: the probability of the event
"`X = s`" equals the point mass of `s` under the law `p.map X` of `X`. -/
theorem toMeasure_rvEvent_eq_map_apply {Ω : Type u} {S : Type v} [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] [MeasurableSpace S] (p : PMF Ω) (X : Ω → S) (s : S) :
    p.toMeasure (rvEvent X s) = (p.map X) s := by
  rw [p.toMeasure_apply_eq_tsum, PMF.map_apply]
  refine tsum_congr (fun ω => ?_)
  by_cases h : X ω = s <;> simp [rvEvent, h, Ne.symm]

/-- For a real-valued random variable `X : Ω → ℝ`, the event `X = s` is empty when `s` is outside
the range of `X`. (Inside the range it is the nonempty fiber `X ⁻¹' {s}`, which need not be all of
`Ω` unless `X` is constant at `s`.) -/
theorem rvRealEvent_eq_empty_of_notMem_range {Ω : Type u} (X : Ω → ℝ) {s : ℝ}
    (hs : s ∉ Set.range X) : rvEvent X s = ∅ := by
  exact Set.eq_empty_iff_forall_notMem.mpr (fun ω h => hs ⟨ω, h⟩)

/-- For a real-valued random variable `X : Ω → ℝ`, the event `X = s` is all of `Ω` exactly when
`X` is constantly `s`; in particular `X = s` is `Set.univ` whenever `s` lies in the range and `X`
has a single value. -/
theorem rvRealEvent_eq_univ_iff {Ω : Type u} (X : Ω → ℝ) (s : ℝ) :
    rvEvent X s = Set.univ ↔ ∀ ω, X ω = s := by
  rw [Set.eq_univ_iff_forall]
  rfl

end ProbabilityTheory
