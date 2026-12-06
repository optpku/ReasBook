/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Definition_8_8_2
import all AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Definition_8_8_1_StatisticalDistance
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Theorem_8_8_4_StatisticalDistance

/-!
# Theorem 8.8.4: adjoin an independent third variable

This is Theorem 8.33 in the book.

Let `P` be a law on a sample space `Ω`, let `X Y : Ω → S` and `Z : Ω → T` be random
variables with finite value sets. If `X` and `Z` are independent, and `Y` and `Z` are
independent, then
`Δ[X, Z; Y, Z] = Δ[X; Y]`, where `Δ[X, Z; Y, Z]` is the statistical distance of the pair laws
`ω ↦ (X ω, Z ω)` and `ω ↦ (Y ω, Z ω)`, and `Δ[X; Y]` is `PMF.statisticalDistance` of the
marginal laws `P.map X` and `P.map Y` (equivalently `P.statisticalDistanceOfRandomVariables X Y`).

Independence is the chapter's canonical `ProbabilityTheory.IndepFun X Z P.toMeasure` and
`IndepFun Y Z P.toMeasure`, matching Definition 8.3.6. The factorization of each pair law into its
marginals is derived from independence by the bridge lemmas
`PMF.StatisticalDistance.indepFun_map_prod_eq_bind` and
`PMF.StatisticalDistance.indepFun_map_prod_eq_bind'`; the reusable law-level identity lives in
`PMF.StatisticalDistance.independentPair_law`. This file keeps the source-facing sample-space
statement.
-/

open MeasureTheory ProbabilityTheory ENNReal

public section

universe u

namespace ProbabilityTheory

namespace PMF

namespace StatisticalDistance

/-- Theorem 8.8.4: for random variables `X Y : Ω → S` and `Z : Ω → T`
under a law `P : PMF Ω`, with finite value sets `S` and `T`, if `X` and `Z` are independent
(`hXZ`) and `Y` and `Z` are independent (`hYZ`), then `Δ[X, Z; Y, Z] = Δ[X; Y]`. This is
Theorem 8.33 of the book. Here `Δ[X, Z; Y, Z]` denotes `Δ[(X, Z); (Y, Z)]`, the statistical
distance of the pair laws `ω ↦ (X ω, Z ω)` and `ω ↦ (Y ω, Z ω)`, and `Δ[X; Y]` is the
statistical distance of the laws `P.map X` and `P.map Y` (`PMF.statisticalDistance`, i.e.
`PMF.statisticalDistanceOfRandomVariables`); no independence of `X` and `Y` is assumed.
Independence is stated as `IndepFun X Z P.toMeasure` and `IndepFun Y Z P.toMeasure`; the
law-level content is `PMF.StatisticalDistance.independentPair_law` applied to the pair laws
`P.map (fun ω ↦ (X ω, Z ω))` and `P.map (fun ω ↦ (Y ω, Z ω))` and the marginals
`P.map X`, `P.map Y`, `P.map Z`, with factorization supplied by the item-owned bridge
lemmas. -/
theorem statisticalDistance_map_prod_eq_of_indep_right
    {S T Ω : Type u} [MeasurableSpace Ω] [MeasurableSpace S] [MeasurableSpace T]
    [Fintype S] [Fintype T] [MeasurableSingletonClass S] [MeasurableSingletonClass T]
    (P : PMF Ω) (X Y : Ω → S) (Z : Ω → T)
    (hX : Measurable X) (hY : Measurable Y) (hZ : Measurable Z)
    (hXZ : IndepFun X Z P.toMeasure) (hYZ : IndepFun Y Z P.toMeasure) :
    (P.map (fun ω ↦ (X ω, Z ω))).statisticalDistance
        (P.map (fun ω ↦ (Y ω, Z ω)))
      = (P.map X).statisticalDistance (P.map Y) :=
  by
    have hmass {V : Type u} [MeasurableSpace V] [MeasurableSingletonClass V]
        {f : Ω → V} (hf : Measurable f) (v : V) :
        P.map f v = P.toMeasure (f ⁻¹' {v}) := by
      rw [← _root_.PMF.toMeasure_apply_singleton (P.map f) v (measurableSet_singleton v),
        ← _root_.PMF.toMeasure_map f P hf, Measure.map_apply hf (measurableSet_singleton v)]
    have hfac {W : Ω → S} (hW : Measurable W) (hi : IndepFun W Z P.toMeasure)
        (s : S) (t : T) : (P.map (fun w => (W w, Z w))) (s,t) = (P.map W s) * (P.map Z t) := by
      rw [hmass (hW.prodMk hZ), hmass hW, hmass hZ]
      have he : ((fun w => (W w, Z w)) ⁻¹' {(s,t)}) = (W ⁻¹' {s}) ∩ (Z ⁻¹' {t}) := by
        ext w
        simp [Prod.ext_iff]
      rw [he]
      exact ((indepFun_iff_indepSet_preimage hW hZ).mp hi {s} {t}
        (measurableSet_singleton s) (measurableSet_singleton t)).measure_inter_eq_mul
    have hz : ∑ t, (P.map Z t).toReal = 1 := by
      have h := (P.map Z).tsum_coe
      rw [tsum_fintype] at h
      rw [← ENNReal.toReal_sum (fun t _ => (P.map Z).apply_ne_top t), h, ENNReal.toReal_one]
    unfold PMF.statisticalDistance
    congr 1
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro s hs
    simp_rw [hfac hX hXZ s, hfac hY hYZ s, ENNReal.toReal_mul, ← sub_mul, abs_mul,
      abs_of_nonneg ENNReal.toReal_nonneg, ← Finset.mul_sum, hz, mul_one]

end StatisticalDistance

end PMF

end ProbabilityTheory
