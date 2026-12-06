/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Definition_8_3_1_RandomVariable
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Notation_8_3_1
public import Mathlib.Probability.Distributions.Uniform

/-!
# Distributions of random variables

Reusable owners for Definition 8.3.2 of the book. A random variable `X : Ω → S` against a
probability mass function `p : PMF Ω` determines the discrete probability distribution
`P_X : S → [0,1]` of probability masses under `X`, defined here as the pushforward PMF
`rvDist X p = PMF.map X p`. Its point mass is
`P_X s = P[X = s]`, the pushforward of `rvEvent X s` under `p`. The variable `X` is uniformly
distributed over `S` when `rvDist X p` is the uniform distribution `PMF.uniformOfFintype S`.
-/

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

@[expose] public section

universe u v

namespace ProbabilityTheory

/-- The distribution `P_X` of a random variable `X : Ω → S` under the probability distribution
`p : PMF Ω`: the pushforward `PMF.map X p` on the codomain `S`, whose point mass at `s` is the
source's probability `P[X = s]`. The support is contained in the image of `X`. -/
noncomputable def rvDist {Ω : Type u} {S : Type v} (X : Ω → S) (p : PMF Ω) : PMF S :=
  PMF.map X p

/-- Point-mass formula for the distribution `P_X`: on a finite sample space,
`P_X s = ∑_{ω} [s = X ω] · P(ω)`, the source's `P_X(s) = P[X = s]` written as a finite sum. -/
theorem rvDist_apply {Ω : Type u} {S : Type v} [Fintype Ω] [DecidableEq S] (X : Ω → S) (p : PMF Ω)
    (s : S) :
    rvDist X p s = ∑ ω : Ω, if s = X ω then p ω else 0 := sorry

/-- Measure form of the defining identity: the probability `P[X = s]` of the event `X = s` is
the point mass `P_X s` of the distribution of `X`. -/
theorem rvDist_toMeasure {Ω : Type u} {S : Type v} [MeasurableSpace Ω] [MeasurableSpace S]
    [MeasurableSingletonClass Ω] [MeasurableSingletonClass S] (X : Ω → S) (p : PMF Ω) (s : S) :
    p.toMeasure (rvEvent X s) = rvDist X p s := sorry

/-- The distribution of `X` is carried by the image of `X`: `P_X` puts no mass on a value
`s ∉ rvImage X = Set.range X`. This is the codomain reading of the source's "the image of `X`
is `S`" (a `support ⊆ rvImage X` statement would ask for the image subtype as codomain). -/
theorem rvDist_eq_zero_of_notMem_rvImage {Ω : Type u} {S : Type v} (X : Ω → S) (p : PMF Ω) {s : S}
    (hs : s ∉ rvImage X) : rvDist X p s = 0 := sorry

/-- `X` is uniformly distributed over the finite nonempty set `S` under `p` when its
distribution `P_X` is the uniform distribution on `S`. -/
def IsUniformlyDistributed {Ω : Type u} {S : Type v} [Fintype S] [Nonempty S] (X : Ω → S)
    (p : PMF Ω) : Prop :=
  rvDist X p = PMF.uniformOfFintype S

/-- Characterization of uniform distribution: `X` is uniformly distributed over `S` exactly when
every value `s : S` has point mass `1 / card S` under `P_X`. -/
theorem isUniformlyDistributed_iff {Ω : Type u} {S : Type v} [Fintype S] [Nonempty S] (X : Ω → S)
    (p : PMF Ω) :
    IsUniformlyDistributed X p ↔ ∀ s : S, rvDist X p s = (Fintype.card S : ℝ≥0∞)⁻¹ := sorry

end ProbabilityTheory
