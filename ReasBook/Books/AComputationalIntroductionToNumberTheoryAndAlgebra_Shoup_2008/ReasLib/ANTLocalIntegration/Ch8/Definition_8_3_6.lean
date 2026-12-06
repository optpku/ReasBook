/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Definition_8_3_1_RandomVariable
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.MeasureTheory.Measure.Prod

/-!
# Independence of two random variables

This file records Definition 8.3.6: two random variables `X : Ω → S` and `Y : Ω → T` on a
probability space `(Ω, p.toMeasure)` are independent when the events `X = s` and `Y = t` are
independent for all values `s` and `t`. The canonical owner is mathlib's
`ProbabilityTheory.IndepFun`; the labeled entries below bridge mathlib's event and law
characterizations to the source's pointwise formula, its law factorization, and its uniform
special case. The source's event `X = s` is the project owner `rvEvent X s` of
Definition 8.3.1, and the uniform law is `PMF.uniformOfFintype`.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

@[expose] public section

namespace ProbabilityTheory

variable {Ω : Type*} {S : Type*} {T : Type*}
  [MeasurableSpace Ω] [MeasurableSpace S] [MeasurableSpace T]
  [MeasurableSingletonClass Ω] [MeasurableSingletonClass S] [MeasurableSingletonClass T] [Finite Ω]

/-- Definition 8.3.6: the random variables `X : Ω → S` and `Y : Ω → T` are independent, i.e.
`X ⟂ᵢ[p.toMeasure] Y`, exactly when for all `s : S` and `t : T` the events `X = s` and `Y = t`
satisfy `P[(X = s) ∩ (Y = t)] = P[X = s] · P[Y = t]`, where `P[X = s]` is
`p.toMeasure (rvEvent X s)`. -/
theorem indepFun_iff_forall_rvEvent_inter (p : PMF Ω) (X : Ω → S) (Y : Ω → T) :
    IndepFun X Y p.toMeasure ↔
      ∀ s : S, ∀ t : T,
        p.toMeasure (rvEvent X s ∩ rvEvent Y t) =
          p.toMeasure (rvEvent X s) * p.toMeasure (rvEvent Y t) := sorry

/-- Definition 8.3.6 (2): `X` and `Y` are independent if and only if the distribution of the pair
`(X, Y)` is the product of the distributions of `X` and `Y`. The distribution of a random variable
is its law `p.toMeasure.map X`, so the conclusion is the equality of measures
`p.toMeasure.map (fun ω ↦ (X ω, Y ω)) = (p.toMeasure.map X).prod (p.toMeasure.map Y)`; measurability
of `X` and `Y` is required for these laws. -/
theorem indepFun_iff_map_prod_eq_prod_map (p : PMF Ω) (X : Ω → S) (Y : Ω → T)
    (hX : AEMeasurable X p.toMeasure) (hY : AEMeasurable Y p.toMeasure) :
    IndepFun X Y p.toMeasure ↔
      p.toMeasure.map (fun ω ↦ (X ω, Y ω)) =
        (p.toMeasure.map X).prod (p.toMeasure.map Y) := sorry

variable [Fintype S] [Nonempty S] [Fintype T] [Nonempty T]

/-- Definition 8.3.6 (3): if `X` is uniformly distributed over the finite set `S` and `Y` is
uniformly distributed over the finite set `T`, i.e. `p.map X = PMF.uniformOfFintype S` and
`p.map Y = PMF.uniformOfFintype T`, then `X` and `Y` are independent if and only if the pair
`(X, Y)` is uniformly distributed over `S × T`, i.e. has measure
`(PMF.uniformOfFintype (S × T)).toMeasure`. -/
theorem indepFun_iff_uniform_of_fintype (p : PMF Ω) (X : Ω → S) (Y : Ω → T)
    (hXₘ : AEMeasurable X p.toMeasure) (hYₘ : AEMeasurable Y p.toMeasure)
    (hX : p.map X = PMF.uniformOfFintype S)
    (hY : p.map Y = PMF.uniformOfFintype T) :
    IndepFun X Y p.toMeasure ↔
      p.toMeasure.map (fun ω ↦ (X ω, Y ω)) = (PMF.uniformOfFintype (S × T)).toMeasure := sorry

/-- Forward direction of Definition 8.3.6 (3), in theorem-hypothesis form: independent random
variables with uniform laws on the finite sets `S` and `T` have a pair `(X, Y)` with the uniform
law on `S × T`, i.e. measure `(PMF.uniformOfFintype (S × T)).toMeasure`. -/
theorem uniform_of_fintype_of_indepFun (p : PMF Ω) (X : Ω → S) (Y : Ω → T)
    (hX : p.map X = PMF.uniformOfFintype S) (hY : p.map Y = PMF.uniformOfFintype T)
    (hind : IndepFun X Y p.toMeasure) :
    p.toMeasure.map (fun ω ↦ (X ω, Y ω)) = (PMF.uniformOfFintype (S × T)).toMeasure := sorry

end ProbabilityTheory
