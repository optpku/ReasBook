/-
Authors: Yankun Wang
-/

module

public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# Remark 8.1.1: outcomes and their probabilities

The elements of `Ω` represent the possible outcomes of a random experiment, and the probability of
an outcome `ω ∈ Ω` is `P ω`. The remark asserts nothing new: a probability distribution on the
finite sample space `Ω` is already the canonical mathlib owner `PMF Ω` (cf. Definition 8.1.1),
where the sample space is the type parameter and the individual probabilities are read off by
applying `p : PMF Ω` to `ω : Ω`. The chapter's convention "finite sample spaces for now" is the
ambient `[Fintype Ω]` instance; the owner `PMF Ω` itself carries no finiteness requirement, so the
§8.10 generalization to countably infinite `Ω` is already covered by the same type, without a
new owner.
-/

/- Remark 8.1.1: the elements of Ω are the possible outcomes of a random experiment, and the
probability of outcome ω is P ω; for now Ω is a finite sample space, with countably infinite
sample spaces deferred to §8.10. -/
#check (PMF : Type → Type)

/-
The canonical owners cited above: `PMF.ofFintype` builds a distribution on a finite sample space
`[Fintype Ω]`, while `PMF.tsum_coe` and `PMF.coe_le_one` read off normalization and the unit bound
for the outcome probability `p ω`. `PMF.toMeasure` is the measure-level view and needs an ambient
`[MeasurableSpace Ω]`.
-/
#check (PMF.ofFintype : ∀ {α : Type} [Fintype α] (f : α → ENNReal), (∑ a, f a) = 1 → PMF α)
#check (PMF.tsum_coe : ∀ {α : Type} (p : PMF α), ∑' a, p a = 1)
#check (PMF.coe_le_one : ∀ {α : Type} (p : PMF α) (a : α), p a ≤ 1)
#check (PMF.toMeasure : ∀ {α : Type} [MeasurableSpace α], PMF α → MeasureTheory.Measure α)
