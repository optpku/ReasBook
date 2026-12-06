/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Definition_8_1_7
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Definition_8_3_2_Distribution
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.MeasureTheory.Measure.Map

/-!
# Pushforward of essentially equal laws

Reusable API for `PMF.EssentiallyEqual` (Definition 8.1.7): the relation is natural under the
pushforward `PMF.map f`, and the law of a function of a random variable is the pushforward of the
law of the variable.
-/

universe u v w

open MeasureTheory ProbabilityTheory

@[expose] public section

namespace PMF

/-- Essential equality of probability mass functions is preserved by pushforward along an
arbitrary function: if `p` and `q` restrict to the same measure on their supports, then so do
`PMF.map f p` and `PMF.map f q`. -/
theorem EssentiallyEqual.map {α β : Type u} [MeasurableSpace α] [MeasurableSpace β]
    (f : α → β) {p q : PMF α} (h : p.EssentiallyEqual q) :
    (PMF.map f p).EssentiallyEqual (PMF.map f q) :=
  sorry

end PMF

namespace ProbabilityTheory

/-- Named defining-law bridge for a function of a random variable: the law of `fun ω ↦ f (X ω)`
under `p` is the pushforward of the law of `X` along `f`. -/
theorem rvDist_comp_eq {Ω : Type u} {S : Type v} {T : Type w}
    [MeasurableSpace S] [MeasurableSpace T] (p : PMF Ω) (X : Ω → S) (f : S → T) :
    rvDist (fun ω ↦ f (X ω)) p = PMF.map f (rvDist X p) :=
  sorry

end ProbabilityTheory
