/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Remark_8_2_2
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Definition_8_3_1_RandomVariable

/-!
# Conditional distribution of a random variable given an event

Let `X : Ω → S` be a random variable on a finite sample space `Ω` with an ambient probability
distribution `p : PMF Ω`, and let `B` be an event with `p[B] ≠ 0`. The *conditional distribution*
of `X` given `B` is the law of `X` relative to the conditional distribution `P(· | B)`: the
probability mass function on `S` assigning to `s` the conditional probability `P[X = s | B]`.

The derived law is the pushforward `PMF.map X (PMF.condPMF p B hB)`; the measure-level owner is
`Measure.map X (p.toMeasure[|B])`, recovered by `condDist_toMeasure`. Later sections (conditional
distributions of several variables, the chain rule, statistical distance) reuse this owner, so it
lives in this directly importable module together with its spec and companion API; the
source-facing entry `Ch8/Definition_8_3_5.lean` labels the owner by `#check` and the point-mass and
support clauses.

Following `Ch8.Remark_8_2_2`, the sample space is a finite measurable space with measurable
singletons (`[Fintype Ω]`, `[MeasurableSingletonClass Ω]`), the finiteness being the book's
finite sample space; the value set `S` of the random variable is arbitrary.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

noncomputable section

@[expose] public section

universe u

namespace ProbabilityTheory

variable {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSingletonClass Ω] [Fintype Ω]
  [MeasurableSpace S]

/-- The conditional distribution of the random variable `X : Ω → S` given the event `B`, under the
probability distribution `p : PMF Ω` with `p[B] ≠ 0`: the law of `X` under the conditional
distribution `P(· | B)`, i.e. the pushforward of `PMF.condPMF p B hB` along `X`. Its point mass at
`s` is `P[X = s | B]`, which for `s ∉ Set.range X` is `0`; the support-headed bridge is
`condDist_support_subset`. The `S`-valued probability mass function is the source's map
`P_{X|B} : S → [0,1]`. -/
noncomputable def condDist (X : Ω → S) (p : PMF Ω) (B : Set Ω) (hB : p.toMeasure B ≠ 0) :
    PMF S :=
  PMF.map X (PMF.condPMF p B hB)

/-- Normal-form companion for `condDist`: the conditional distribution is the pushforward of the
conditional distribution `P(· | B)` along `X`. -/
theorem condDist_eq_map_condPMF (X : Ω → S) (p : PMF Ω) (B : Set Ω) (hB : p.toMeasure B ≠ 0) :
    condDist X p B hB = PMF.map X (PMF.condPMF p B hB) := sorry

/-- Event-level characterization of the conditional distribution: for any set `A` of values of `X`
whose preimage is measurable, the mass assigned to `A` is `P[X ∈ A | B] = P[B]⁻¹ · P(B ∩ X⁻¹(A))`,
the conditional probability of the event "`X ∈ A`". -/
theorem condDist_toMeasure_apply (X : Ω → S) (p : PMF Ω) (B : Set Ω) (hB : p.toMeasure B ≠ 0)
    [MeasurableSingletonClass S] (A : Set S) (hA : MeasurableSet (X ⁻¹' A)) :
    (condDist X p B hB).toMeasure A = (p.toMeasure B)⁻¹ * p.toMeasure (B ∩ X ⁻¹' A) := sorry

/-- Specification of `condDist` as a pushforward: the measure associated to the conditional
distribution of `X` given `B` is the image measure of the conditional measure `p.toMeasure[|B]`
under `X`. This is the source's "distribution of `X` relative to `P(· | B)`" at the measure
level. -/
theorem condDist_toMeasure (X : Ω → S) (p : PMF Ω) (B : Set Ω)
    (hB : p.toMeasure B ≠ 0) (hBm : MeasurableSet B) :
    (condDist X p B hB).toMeasure = Measure.map X (p.toMeasure[|B]) := sorry

/-- Consistency with the unconditional law `P_X` of Definition 8.3.1: conditioning on the certain
event `Set.univ` returns the law `p.map X` of `X`. -/
theorem condDist_univ (X : Ω → S) (p : PMF Ω) :
    condDist X p Set.univ (by simp) = p.map X := sorry

/-- Pointwise form of the image clause: the conditional distribution of `X` assigns mass
`0` to every value outside the image `S` of `X`. -/
theorem condDist_apply_eq_zero_of_notMem_range (X : Ω → S) (p : PMF Ω) (B : Set Ω)
    (hB : p.toMeasure B ≠ 0) (s : S) (hs : s ∉ Set.range X) :
    condDist X p B hB s = 0 := sorry

end ProbabilityTheory

end
