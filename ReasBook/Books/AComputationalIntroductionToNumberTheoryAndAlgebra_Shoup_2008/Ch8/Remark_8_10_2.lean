/-
Authors: Yankun Wang
-/

module

public import Mathlib.Probability.ProbabilityMassFunction.Basic

/-!
# Remark 8.10.2: discrete distributions and the countably infinite setting

Having introduced discrete probability distributions on a countable sample space in Remark 8.10.1,
the source records three prose facts: no other types of probability distributions are considered in
the text; the theory developed in §§8.1–8.5 extends fairly easily to the countably infinite
setting; and §8.10 explains how this is done.

The mathematical content of the *extension* claim is that a probability distribution on a
countably infinite sample space is a mass function `P : Ω → ℝ≥0∞` whose masses sum to one, so
the theory used by §§8.1–8.5 — whose results say "for all discrete distributions P on Ω, ..." —
applies to the countably infinite `Ω` without new hypotheses (again by Remark 8.10.1).
Mathlib already makes this exact:

* `PMF Ω` is the source's discrete distribution on any `Ω` (`PMF.hasSum_coe_one`, `PMF.tsum_coe`);
* `PMF.toMeasure` turns masses into the event law, with `PMF.toMeasure_apply_eq_tsum` giving
  `P[A] = ∑' ω, A.indicator p ω` — the source's "sum over `A`, treated as an infinite series";
* `Measure.toPMF` reconstructs the masses from a probability measure on a countable,
  atom-measurable space, so a `HasSum P 1` mass function is exactly a `PMF Ω`.

On a countable atom-measurable sample space the event law `t.toMeasure` and the masses `t` recover
each other: the law rebuilt from the masses is the original law (`Measure.toPMF_toMeasure`), and
two discrete distributions with the same event law are equal (`PMF.toMeasure_injective`). Both
facts are checked below against their canonical mathlib owners.

The "no other types of probability distributions" sentence is a scope statement about this text and
is recorded here only as prose: it introduces no mathematical carrier, so no predicate is invented
for it. No new owner, alias, or sibling foundation module is warranted: the remark introduces no
new mathematics, so the labeled check block below merely pins the canonical mathlib owners.
-/

universe u

open MeasureTheory ENNReal

/-
Remark 8.10.2. The theory developed in §§8.1–8.5 extends to the countably infinite setting: a
discrete distribution on a countable `Ω` (finite or countably infinite) is a mass function
`P : Ω → ℝ≥0∞` with `HasSum P 1`, i.e. a `PMF Ω`, and the event law `P[A]` used by those sections
is `t.toMeasure` for `t : PMF Ω`. Mathlib owns the complete mass/event-law correspondence:
`PMF.hasSum_coe_one` and `PMF.tsum_coe` give the unit total mass, `PMF.toMeasure` together with
`PMF.toMeasure_apply_eq_tsum` gives `P[A] = ∑' ω, A.indicator t ω` as a series over `A`, and
`Measure.toPMF`, `Measure.toPMF_apply`, the round trips `Measure.toPMF_toMeasure` and
`PMF.toMeasure_toPMF`, and injectivity `PMF.toMeasure_injective` make the mass and event-law layers
interchangeable. The finite sample space of §8.1 is the same owner with `[Fintype Ω]`.
-/
#check (PMF : Type u → Type u)
#check (PMF.hasSum_coe_one : ∀ {α : Type u} (p : PMF α), HasSum p 1)
#check (PMF.tsum_coe : ∀ {α : Type u} (p : PMF α), ∑' a, p a = 1)
#check (PMF.toMeasure : ∀ {α : Type u} [MeasurableSpace α], PMF α → Measure α)
#check (PMF.toMeasure_apply_eq_tsum :
  ∀ {α : Type u} [MeasurableSpace α] (p : PMF α) [MeasurableSingletonClass α] (s : Set α),
    p.toMeasure s = ∑' x, s.indicator p x)
#check (PMF.toMeasure.isProbabilityMeasure :
  ∀ {α : Type u} [MeasurableSpace α] (p : PMF α), IsProbabilityMeasure p.toMeasure)
#check (MeasureTheory.Measure.toPMF :
  ∀ {α : Type u} [Countable α] [MeasurableSpace α] [MeasurableSingletonClass α] (μ : Measure α),
    IsProbabilityMeasure μ → PMF α)
#check (MeasureTheory.Measure.toPMF_apply :
  ∀ {α : Type u} [Countable α] [MeasurableSpace α] [MeasurableSingletonClass α] (μ : Measure α)
    [IsProbabilityMeasure μ] (x : α), μ.toPMF x = μ {x})
#check (MeasureTheory.Measure.toPMF_toMeasure :
  ∀ {α : Type u} [Countable α] [MeasurableSpace α] [MeasurableSingletonClass α] (μ : Measure α)
    [IsProbabilityMeasure μ], μ.toPMF.toMeasure = μ)
#check (@PMF.toMeasure_injective :
  ∀ {α : Type u} [MeasurableSpace α] [MeasurableSingletonClass α],
    ∀ p q : PMF α, p.toMeasure = q.toMeasure → p = q)
