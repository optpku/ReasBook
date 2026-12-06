/-
Authors: Yankun Wang
-/

module

public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.Probability.FiniteDistribution

/-!
# Definition 8.1.1: probability distributions on a finite sample space

For a finite, non-empty set `Ω`, the source defines a *probability distribution* on `Ω` to be a
function `P : Ω → [0, 1]` satisfying the normalization `∑_{ω ∈ Ω} P ω = 1` (eq. (8.1)); the set `Ω`
is then called the *sample space* of `P`.

Mathlib already owns this notion exactly: a probability mass function `PMF Ω` is a bundled
`f : Ω → ℝ≥0∞` with `HasSum f 1`, and the source's finite sample space is expressed by the ambient
instance `[Fintype Ω]`. The `[0, 1]`-valued real reading of the source is recovered through
`ENNReal.toReal`: the normalization `∑ P = 1` and the codomain bound `P ω ∈ [0, 1]` for
`p : PMF Ω` are the reusable library lemmas `ProbabilityTheory.sum_toReal_eq_one` and
`ProbabilityTheory.toReal_apply_mem_Icc` from `ReasLib.Probability.FiniteDistribution`.
-/

open scoped BigOperators

@[expose] public section

/- Definition 8.1.1: a probability distribution on the finite sample space `Ω` is the canonical
bundled owner `PMF Ω`, a function `Ω → ℝ≥0∞` with total mass one; `PMF.ofFintype` builds it from a
finite sample space and `PMF.ofFinset` from a finite support, `PMF.tsum_coe` records the
normalization and `PMF.coe_le_one` the bound, and `PMF.toMeasure` bridges to the
probability-measure layer used by later items in §8. The real-valued reading of the source, namely
`∑ ω, (p ω).toReal = 1` with `(p ω).toReal ∈ Set.Icc (0 : ℝ) 1`, is owned by
`ProbabilityTheory.sum_toReal_eq_one` and `ProbabilityTheory.toReal_apply_mem_Icc`. The set `Ω`
is the source's sample space, carried by the type parameter rather than a separate owner. -/
#check (ProbabilityTheory.sum_toReal_eq_one :
  ∀ {Ω : Type} [Fintype Ω] (p : PMF Ω), ∑ ω, (p ω).toReal = 1)
#check (ProbabilityTheory.toReal_apply_mem_Icc :
  ∀ {Ω : Type} [Fintype Ω] (p : PMF Ω) (ω : Ω), (p ω).toReal ∈ Set.Icc (0 : ℝ) 1)
#check (PMF : Type → Type)
#check @PMF.ofFintype
#check @PMF.ofFinset
#check @PMF.tsum_coe
#check @PMF.coe_le_one
#check @PMF.toMeasure
