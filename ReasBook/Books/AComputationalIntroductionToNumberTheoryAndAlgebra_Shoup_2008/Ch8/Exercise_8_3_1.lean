/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Exercise_8_3_1_Map
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.MeasureTheory.Measure.Map

/-!
# Exercise 8.3.1: a function of essentially equally distributed random variables

If `X` and `X'` take values in a set `S` and have essentially the same distribution, then for
every function `f : S → T` the variables `f (X)` and `f (X')` have essentially the same
distribution.

The orchestrator label is `Exercise 8.3.1`; the printed source numbers this statement as
`Exercise 8.12`. The source's "essentially the same distribution" is the project owner
`PMF.EssentiallyEqual` of Definition 8.1.7: the restriction of each law to its support. Since both
variables take values in the common set `S`, no carrier equivalence is needed; the reusable core
is `PMF.EssentiallyEqual.map` together with the defining equation
`rvDist (fun ω ↦ f (X ω)) p = PMF.map f (rvDist X p)`, both in
`Ch8.Exercise_8_3_1_Map`.
-/

universe u v w x

open MeasureTheory ProbabilityTheory

@[expose] public section

namespace ProbabilityTheory

/-- Exercise 8.3.1. Suppose `X : Ω → S` and `X' : Ω' → S` are random variables with values in a
common set `S` and with essentially the same distribution: the laws `rvDist X p` and
`rvDist X' q`, restricted to their supports, agree. Then for every function `f : S → T` the
variables `fun ω ↦ f (X ω)` and `fun ω' ↦ f (X' ω')` have essentially the same distribution,
that is `(rvDist (fun ω ↦ f (X ω)) p).EssentiallyEqual (rvDist (fun ω' ↦ f (X' ω')) q)`.

The sample spaces `Ω` and `Ω'` and the probability mass functions `p` and `q` may differ. -/
theorem rvDist_comp_essentiallyEqual {Ω : Type u} {Ω' : Type v} {S : Type w} {T : Type x}
    [MeasurableSpace S] [MeasurableSpace T] (p : PMF Ω) (q : PMF Ω')
    (X : Ω → S) (X' : Ω' → S) (f : S → T)
    (h : (rvDist X p).EssentiallyEqual (rvDist X' q)) :
    (rvDist (fun ω ↦ f (X ω)) p).EssentiallyEqual (rvDist (fun ω' ↦ f (X' ω')) q) :=
  sorry

end ProbabilityTheory
