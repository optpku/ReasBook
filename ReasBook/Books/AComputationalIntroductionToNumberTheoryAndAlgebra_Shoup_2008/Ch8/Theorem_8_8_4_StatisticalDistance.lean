/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Definition_8_8_1_StatisticalDistance
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Probability.ProbabilityMassFunction.Monad
public import Mathlib.MeasureTheory.Measure.Prod

/-!
# Statistical distance does not change when a third independent variable is adjoined

The law-level core behind Theorem 8.8.4 (Theorem 8.33 of the book). If two pair laws on `S × T`
are obtained by pairing a marginal law on `S` (respectively another marginal law on `S`) with the
same marginal law on `T`, then their statistical distance is the statistical distance of the two
`S`-marginals. This statement is independent of any sample space and is the reusable primitive
imported by `Ch8/Theorem_8_8_4`.

The source's hypothesis that `X` and `Z` are independent is expressed with mathlib's
`ProbabilityTheory.IndepFun` on the law `P.toMeasure`. The bridge lemmas below derive from it the
factorization of the pair law `P.map (fun ω ↦ (X ω, Z ω))` into the marginals `P.map X` and
`P.map Z`, which is what the law-level identity consumes.
-/

open MeasureTheory ProbabilityTheory ENNReal

@[expose] public section

universe u

namespace ProbabilityTheory

namespace PMF

namespace StatisticalDistance

/-- Core law-level identity behind Theorem 8.8.4: for probability mass functions `pX`, `pY` on a
finite type `S` and `pZ` on a finite type `T`, a pair law `pXZ` of `pX` with `pZ` and a pair law
`pYZ` of `pY` with `pZ` have the same statistical distance as `pX` and `pY`,
`Δ[pXZ; pYZ] = Δ[pX; pY]`. The hypotheses `hXZ`, `hYZ` are the factorization of the pair laws into
marginals; the conclusion holds with no further hypotheses. -/
theorem independentPair_law {S T : Type u} [Fintype S] [Fintype T]
    (pXZ pYZ : PMF (S × T)) (pX pY : PMF S) (pZ : PMF T)
    (hXZ : pXZ = pX.bind (fun x ↦ pZ.map (fun z ↦ (x, z))))
    (hYZ : pYZ = pY.bind (fun y ↦ pZ.map (fun z ↦ (y, z)))) :
    pXZ.statisticalDistance pYZ = pX.statisticalDistance pY :=
  sorry

/-- Independence of the random variables `X : Ω → S` and `Z : Ω → T` under the law
`P : PMF Ω` makes the law of the pair `ω ↦ (X ω, Z ω)` the monadic product of the marginal laws
`P.map X` and `P.map Z`: `P.map (fun ω ↦ (X ω, Z ω)) = (P.map X).bind (fun x ↦ (P.map Z).map
(fun z ↦ (x, z)))`. This is the product form `X ⟂ᵢ[P.toMeasure] Z` from the chapter's finite
independence owner, transported from `P.toMeasure` to the PMF `P`; measurability of `X` and `Z`
is required for the pushed-forward laws. -/
theorem indepFun_map_prod_eq_bind {S T Ω : Type u}
    [MeasurableSpace Ω] [MeasurableSpace S] [MeasurableSpace T]
    (P : PMF Ω) (X : Ω → S) (Z : Ω → T)
    (hX : Measurable X) (hZ : Measurable Z)
    (hXZ : IndepFun X Z P.toMeasure) :
    P.map (fun ω ↦ (X ω, Z ω)) =
      (P.map X).bind (fun x ↦ (P.map Z).map (fun z ↦ (x, z))) :=
  sorry

/-- Independence counterpart of `indepFun_map_prod_eq_bind` for the second random variable: if
`Y : Ω → S` and `Z : Ω → T` are independent under `P : PMF Ω`, then
`P.map (fun ω ↦ (Y ω, Z ω)) = (P.map Y).bind (fun y ↦ (P.map Z).map (fun z ↦ (y, z)))`. -/
theorem indepFun_map_prod_eq_bind' {S T Ω : Type u}
    [MeasurableSpace Ω] [MeasurableSpace S] [MeasurableSpace T]
    (P : PMF Ω) (Y : Ω → S) (Z : Ω → T)
    (hY : Measurable Y) (hZ : Measurable Z)
    (hYZ : IndepFun Y Z P.toMeasure) :
    P.map (fun ω ↦ (Y ω, Z ω)) =
      (P.map Y).bind (fun y ↦ (P.map Z).map (fun z ↦ (y, z))) :=
  sorry

end StatisticalDistance

end PMF

end ProbabilityTheory
