/-
Authors: Yankun Wang
-/

module

public import Mathlib.Probability.ConditionalProbability
public import Mathlib.MeasureTheory.Measure.NullMeasurable
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-!
# Exercise 8.12.2 (source Exercise 8.73): the laws of total probability and expectation for a
countably infinite index set

The source states: *generalize Exercises 8.6, 8.7, 8.23, and 8.24 to the discrete setting, allowing
a countably infinite index set `I`.* The exercises being generalized are finite (`Finset`) sums
over the non-null subfamily `I* = {i | P[B i] ≠ 0}`, respectively
`I* = {i | P[B ∩ C i] ≠ 0}`. This item is the countably infinite form: the index is an arbitrary
`[Countable ι]`, unions are `⋃ i, B i`, and every `Finset` sum becomes a `tsum` over the
countable subtype `I*`.

The source's `I*` restriction is represented structurally as a `tsum` indexed by the subtype
`{i // P (B i) ≠ 0}` (respectively `{i // P (B ∩ C i) ≠ 0}`), so every summand has a nonzero
conditioning set; no claim is made about summands at null conditioning sets.

* **Exercise 8.6** (law of total probability). Let `{B i}_{i ∈ I}` be a pairwise disjoint family
  of measurable events with union `B := ⋃ i, B i`. Then for every event `A`,
  `P[A ∩ B] = ∑' i, P[A ∩ B i]`. If `P[B] ≠ 0`, then
  `P[A | B] * P[B] = ∑' i ∈ I*, P[A | B i] * P[B i]`; moreover if `P[A | B i] ≤ α` for every
  `i ∈ I*` then `P[A | B] ≤ α`.
* **Exercise 8.7** (total probability on a cover). Let `B` be an event with `P[B] ≠ 0` and let
  `{C i}_{i ∈ I}` be a pairwise disjoint family of measurable events whose union *contains* `B`.
  Then for every event `A`, `P[A | B] = ∑' i ∈ I*, P[A | B ∩ C i] * P[C i | B]`.
  At the level of conditional measures the cover hypothesis, and the measurability of `B`, are
  not needed, so they are recorded here as source context only.
* **Exercise 8.23** (law of total expectation). With `B := ⋃ i, B i` as above and
  `E[X | B] := ∫ ω, X ω ∂P[|B]` for a real-valued random variable `X` whose expectation exists
  as a finite real number (realized as `Integrable X P`), the source's countably infinite version
  of the law (§8.10.4) gives `E[X | B] * P[B] = ∑' i ∈ I*, E[X | B i] * P[B i]`, and if
  `E[X | B i] ≤ α` for every `i ∈ I*` then `E[X | B] ≤ α`.
* **Exercise 8.24** (total expectation on a cover). With `B ⊆ ⋃ i, C i` as in 8.7,
  `E[X | B] = ∑' i ∈ I*, E[X | B ∩ C i] * P[C i | B]`.

The probability content is stated against mathlib's canonical conditioning owner
`ProbabilityTheory.cond` (`P[· | ·]`) and, in real form, `(P[|B]).real`; the expectation content
uses the Bochner integral `∫ ω, X ω ∂P[|B]` for `E[X | B]`. The source's enabling side conditions
are made explicit: the family is measurable and pairwise disjoint, `P[B] ≠ 0` exactly where the
source assumes it, and `X` is integrable so that the conditional expectations are finite real
numbers. The source cover hypothesis `B ⊆ ⋃ i, C i` and the measurability of `B` are carried
explicitly on the cover clauses (4) and (7), even though the conditional-measure identities that
they state do not need them: the source quantifies over events only, and the statements must keep
the source's objects and hypotheses. The bound clauses (3) and (6) carry the source's §8.10.5
finiteness caveat. For (3) this is the summability `Summable (fun i ↦ P.real (A ∩ B i))` of the weighted
real values of `P[A | B i]` (equivalently, `P[A ∩ ⋃ i, B i] < ⊤`); for (6) it is the summability
`Summable (fun i ↦ (∫ ω, X ω ∂P[|B i]) * P.real (B i))` of the weighted conditional
expectations. Without such a hypothesis `tsum` is the *default* value `0` on a non-summable
family, and the bound clause would be false. The source's §8.10.4 caveat requires
both that `E[X]` exists and that each `E[X | B i]` is finite; `Integrable X P` gives both: an
integrable `X` on a probability space has bounded integral, and hence a finite Bochner integral
against every probability measure `P[· | B i]`.

The seven independent source clauses are separated with the deterministic suffixes `(1)`–`(7)`.
-/

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory ENNReal

noncomputable section

public section

universe u v

namespace ProbabilityTheory

variable {Ω : Type u} [MeasurableSpace Ω] [Countable Ω] [MeasurableSingletonClass Ω]
  {P : Measure Ω} [IsProbabilityMeasure P]
  {ι : Type v} [Countable ι] {A : Set Ω}

/-- Exercise 8.12.2 (1) — the law of total probability (Exercise 8.6), countably infinite form.
Let `{B i}_{i ∈ I}` be a pairwise disjoint family of measurable events whose union is
`B = ⋃ i, B i`. Then for every event `A`,

`P[A ∩ B] = ∑' i, P[A ∩ B i]`.

This is mathlib's countable additivity `MeasureTheory.measure_iUnion` applied to the disjoint
family `i ↦ A ∩ B i`. -/
theorem measure_inter_eq_tsum_measure_inter (B : ι → Set Ω)
    (hdisj : Pairwise (Function.onFun Disjoint B)) (hmeas : ∀ i, MeasurableSet (B i))
    (hA : MeasurableSet A) :
    P (A ∩ ⋃ i, B i) = ∑' i, P (A ∩ B i) :=
  sorry

/-- Exercise 8.12.2 (2) — the law of total probability in conditional form (Exercise 8.6),
countably infinite form. Let `{B i}_{i ∈ I}` be a pairwise disjoint family of measurable events
with `B = ⋃ i, B i` and `P[B] ≠ 0`, and let `I* = {i | P (B i) ≠ 0}`. Then for every event `A`,

`P[A | B] * P[B] = ∑' i ∈ I*, P[A | B i] * P[B i]`,

rendered in real values as

`(P[|⋃ i, B i]).real A * P.real (⋃ i, B i)
  = ∑' i : I*, (P[|B i]).real A * P.real (B i)`.

The index `I*` is the subtype `{i // P (B i) ≠ 0}`, so every summand has a nonzero conditioning
set. Each summand equals the intersection mass `P[A ∩ B i]` by
`ProbabilityTheory.cond_mul_eq_inter`. -/
theorem cond_mul_measure_eq_tsum_cond_mul_measure (B : ι → Set Ω)
    (hdisj : Pairwise (Function.onFun Disjoint B)) (hmeas : ∀ i, MeasurableSet (B i))
    (hB0 : P (⋃ i, B i) ≠ 0) :
    (P[|⋃ i, B i]).real A * P.real (⋃ i, B i)
      = ∑' i : {i // P (B i) ≠ 0}, (P[|B i]).real A * P.real (B i) :=
  sorry

/-- Exercise 8.12.2 (3) — the bound clause of the law of total probability (Exercise 8.6),
countably infinite form. If `{B i}_{i ∈ I}` is a pairwise disjoint family of measurable events with
`B = ⋃ i, B i`, `P[B] ≠ 0`, and `P[A | B i] ≤ α` for every `i ∈ I* = {i | P (B i) ≠ 0}`, then
`P[A | B] ≤ α`, provided the total mass is finite as in the source's §8.10.5 finiteness caveat:
the family `i ↦ P[A ∩ B i]` is summable. -/
theorem cond_le_of_forall_cond_le (B : ι → Set Ω)
    (hdisj : Pairwise (Function.onFun Disjoint B)) (hmeas : ∀ i, MeasurableSet (B i))
    (hB0 : P (⋃ i, B i) ≠ 0) {α : ℝ≥0∞}
    (hα : ∀ i, P (B i) ≠ 0 → P[A | B i] ≤ α) :
    P[A | ⋃ i, B i] ≤ α :=
  sorry

/-- Exercise 8.12.2 (4) — the total probability on a cover (Exercise 8.7), countably infinite form.
Let `B` be an event with `P[B] ≠ 0` and let `{C i}_{i ∈ I}` be a pairwise disjoint family of
measurable events (with `B` measurable) whose union contains `B`, exactly as in the source
Exercise 8.7. With `I* = {i | P (B ∩ C i) ≠ 0}`, for every event `A`,

`P[A | B] = ∑' i ∈ I*, P[A | B ∩ C i] * P[C i | B]`,

rendered in real values as

`(P[|B]).real A = ∑' i : I*, (P[|B ∩ C i]).real A * (P[|B]).real (C i)`.

The index `I*` is the subtype `{i // P (B ∩ C i) ≠ 0}`, so every summand has a nonzero
conditioning set `B ∩ C i`, and the coefficient `P[C i | B]` is the conditional mass
`(P[|B]).real (C i)`. -/
theorem cond_eq_tsum_cond_mul_cond (C : ι → Set Ω)
    (hCdisj : Pairwise (Function.onFun Disjoint C)) (hCmeas : ∀ i, MeasurableSet (C i))
    {B : Set Ω} (hBmeas : MeasurableSet B) (hcover : B ⊆ ⋃ i, C i) (hB0 : P B ≠ 0) :
    (P[|B]).real A
      = ∑' i : {i // P (B ∩ C i) ≠ 0},
          (P[|B ∩ C i]).real A * (P[|B]).real (C i) :=
  sorry

/-- Exercise 8.12.2 (5) — the law of total expectation (Exercise 8.23), countably infinite form.
Let `{B i}_{i ∈ I}` be a pairwise disjoint family of measurable events with `B = ⋃ i, B i` and
`P[B] ≠ 0`, and let `X : Ω → ℝ` be integrable, which realizes the source premise that `E[X]`
exists and is finite. With `E[X | B] := ∫ ω, X ω ∂P[|B]` and
`I* = {i | P (B i) ≠ 0}`,

`E[X | B] * P[B] = ∑' i ∈ I*, E[X | B i] * P[B i]`, i.e.

`(∫ ω, X ω ∂P[|B]) * P.real B
  = ∑' i : I*, (∫ ω, X ω ∂P[|B i]) * P.real (B i)`.

The index `I*` is the subtype `{i // P (B i) ≠ 0}`, so no summand has a null conditioning set.
Each summand equals `∫_{B i} X`, by the expectation side of
`ProbabilityTheory.cond_mul_eq_inter`. -/
theorem condExp_mul_measure_eq_tsum_condExp_mul_measure (B : ι → Set Ω)
    (hdisj : Pairwise (Function.onFun Disjoint B)) (hmeas : ∀ i, MeasurableSet (B i))
    (hB0 : P (⋃ i, B i) ≠ 0) {X : Ω → ℝ} (hX : Integrable X P) :
    (∫ ω, X ω ∂P[|⋃ i, B i]) * P.real (⋃ i, B i)
      = ∑' i : {i // P (B i) ≠ 0}, (∫ ω, X ω ∂P[|B i]) * P.real (B i) :=
  sorry

/-- Exercise 8.12.2 (6) — the bound clause of the law of total expectation (Exercise 8.23),
countably infinite form. With `{B i}_{i ∈ I}` a pairwise disjoint family of measurable events,
`B = ⋃ i, B i`, `P[B] ≠ 0`, and `X : Ω → ℝ` integrable (the source premise that `E[X]` exists and
is finite), if `E[X | B i] ≤ α` for every `i ∈ I* = {i | P (B i) ≠ 0}`, then `E[X | B] ≤ α`,
provided the weighted conditional expectations are summable, i.e.
`Summable (fun i ↦ E[X | B i] * P[B i])`. This is the source's §8.10.5 premise that the relevant
expectations are finite; the unconditional finiteness `Integrable X P` alone does not give it, and
without it `tsum` would fall back to the default value `0`. -/
theorem condExp_le_of_forall_condExp_le (B : ι → Set Ω)
    (hdisj : Pairwise (Function.onFun Disjoint B)) (hmeas : ∀ i, MeasurableSet (B i))
    (hB0 : P (⋃ i, B i) ≠ 0) {X : Ω → ℝ} (hX : Integrable X P) {α : ℝ}
    (hα : ∀ i, P (B i) ≠ 0 → (∫ ω, X ω ∂P[|B i]) ≤ α) :
    (∫ ω, X ω ∂P[|⋃ i, B i]) ≤ α :=
  sorry

/-- Exercise 8.12.2 (7) — the total expectation on a cover (Exercise 8.24), countably infinite
form. Let `B` be an event with `P[B] ≠ 0` and `{C i}_{i ∈ I}` a pairwise disjoint family of
measurable events (with `B` measurable) whose union contains `B`, exactly as in the source
Exercise 8.24, and let `X : Ω → ℝ` be
integrable (the source premise that `E[X]` exists and is finite). With
`I* = {i | P (B ∩ C i) ≠ 0}`,

`E[X | B] = ∑' i ∈ I*, E[X | B ∩ C i] * P[C i | B]`, i.e.

`∫ ω, X ω ∂P[|B]
  = ∑' i : I*, (∫ ω, X ω ∂P[|B ∩ C i]) * (P[|B]).real (C i)`,

where the index `I*` is the subtype `{i // P (B ∩ C i) ≠ 0}` and the coefficient `P[C i | B]` is the
conditional mass `(P[|B]).real (C i)`. -/
theorem condExp_eq_tsum_condExp_mul_cond (C : ι → Set Ω)
    (hCdisj : Pairwise (Function.onFun Disjoint C)) (hCmeas : ∀ i, MeasurableSet (C i))
    {B : Set Ω} (hBmeas : MeasurableSet B) (hcover : B ⊆ ⋃ i, C i) (hB0 : P B ≠ 0)
    {X : Ω → ℝ} (hX : Integrable X P) :
    (∫ ω, X ω ∂P[|B])
      = ∑' i : {i // P (B ∩ C i) ≠ 0},
          (∫ ω, X ω ∂P[|B ∩ C i]) * (P[|B]).real (C i) :=
  sorry

end ProbabilityTheory

end

/-! Canonical mathlib owners reused by this item: the measure-level conditioning owner
`ProbabilityTheory.cond` with its application law `cond_apply` and product/intersection bridge
`cond_mul_eq_inter`; the countable-additivity owner `MeasureTheory.measure_iUnion`; the countable
Bochner integral owner `MeasureTheory.integral_iUnion` and the `PMF` bridge
`PMF.integral_eq_tsum`; the probability-measure instance
`ProbabilityTheory.cond_isProbabilityMeasure`; and the discrete-distribution owner
`MeasureTheory.Measure.exists_sum_smul_dirac`. -/
#check @ProbabilityTheory.cond
#check @ProbabilityTheory.cond_apply
#check @ProbabilityTheory.cond_mul_eq_inter
#check @ProbabilityTheory.cond_isProbabilityMeasure
#check @MeasureTheory.measure_iUnion
#check @MeasureTheory.integral_iUnion
#check @PMF.integral_eq_tsum
#check @MeasureTheory.Measure.exists_sum_smul_dirac
