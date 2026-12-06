/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Definition_8_6_1_Setup
import all AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Definition_8_6_1_Setup
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Definition_8_2_4
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Definition_8_2_5
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.UniformOn

/-!
# `Theorem 8.6.1`: the pairwise collision probability in the balls-and-bins experiment

In the balls-and-bins experiment `B : Setup Ω` of §8.6, suppose the family `{B.X i}_{i ∈ B.I}` is
pairwise independent and each coordinate is uniformly distributed over the bin set `S`. Then for
distinct balls `i ≠ j` the probability that they land in the same bin is `1/m`, where `m = |S|`:

`P [X i = X j] = 1 / m`.

The pairwise-independence hypothesis is recorded by the predicate
`BallsAndBins.Setup.IsPairwiseIndependent`, definitionally the family condition
`∀ i j, i ≠ j → IndepFun (B.X i) (B.X j) μ`. The reduction of the collision event to the disjoint
union of the "both land in `s`" events is exposed through the event-level bridge
`IsPairwiseIndependent.indepSet_preimage`, which reuses the project owner
`ProbabilityTheory.eventPairwiseIndep`.
-/

open MeasureTheory ProbabilityTheory

@[expose] public section

universe u

namespace BallsAndBins

namespace Setup

variable {Ω : Type u} [MeasurableSpace Ω]

/-- The family `{B.X i}_{i ∈ B.I}` is *pairwise independent* under the probability measure `B.P`:
for all distinct `i ≠ j` the random variables `B.X i` and `B.X j` are independent. This is the
hypothesis of the source's Theorem 8.25 (`Theorem 8.6.1`), kept as an explicit predicate so that the
pairwise and mutual independence hypotheses of §8.6 remain distinguishable. Since the measure is a
definitional argument of `IndepFun`, the predicate is equivalent to its general-`μ` reading, but it
names the source's single experiment measure directly. -/
def IsPairwiseIndependent (B : Setup Ω) : Prop :=
  ∀ i j : B.I, i ≠ j → ProbabilityTheory.IndepFun (B.X i) (B.X j) B.P

/-- Pairwise independence of the random variables `B.X ·` yields pairwise independence of the
singleton-preimage event families `{ω | B.X i ω = s}`: for a fixed bin `s` and distinct `i ≠ j`,
`IndepSet {ω | B.X i ω = s} {ω | B.X j ω = s} B.P`. This is the event-level form
`P[X i = s ∩ X j = s] = P[X i = s] · P[X j = s]` used at the "by pairwise independence" step of the
source proof. -/
theorem IsPairwiseIndependent.indepSet_preimage (B : Setup Ω)
    (hPair : B.IsPairwiseIndependent) (hmeas : ∀ i, Measurable (B.X i))
    [MeasurableSingletonClass B.S] [IsZeroOrProbabilityMeasure B.P] (s : B.S)
    (i j : B.I) (hij : i ≠ j) :
    IndepSet {ω | B.X i ω = s} {ω | B.X j ω = s} B.P := by
      have hi : IndepFun (B.X i) (B.X j) B.P := hPair i j hij
      exact (indepFun_iff_indepSet_preimage (hmeas i) (hmeas j)).mp hi
        {s} {s} (measurableSet_singleton s) (measurableSet_singleton s)

/-- `Theorem 8.6.1` (source Theorem 8.25). In the balls-and-bins experiment with bins `S` and
probability measure `P`, if each random variable `X i` is measurable and uniformly distributed over
`S`, and the family `{X i}_{i ∈ I}` is pairwise independent, then for all distinct `i ≠ j` the two
balls collide with probability `1/m`, where `m = Fintype.card S`:
`P [X i = X j] = (Fintype.card S : ENNReal)⁻¹`. This is the source identity `P [X i = X j] = 1/m`
(written with `ENNReal` for the notation `ℝ≥0∞` of the `Measure` codomain). -/
theorem collisionProbability_eq_one_div_card (B : Setup Ω) (hmeas : ∀ i, Measurable (B.X i))
    (hUnif : B.IsUniform) (hPair : B.IsPairwiseIndependent) [MeasurableSingletonClass B.S]
    (i j : B.I) (hij : i ≠ j) :
    B.P {ω | B.X i ω = B.X j ω} = (Fintype.card B.S : ENNReal)⁻¹ := by
      letI : IsProbabilityMeasure B.P := B.isProbabilityMeasure
      let C : B.S → Set Ω := fun s => {ω | B.X i ω = s} ∩ {ω | B.X j ω = s}
      have hC : {ω | B.X i ω = B.X j ω} = ⋃ s, C s := by
        ext w
        simp only [Set.mem_setOf_eq, Set.mem_iUnion, C, Set.mem_inter_iff]
        exact ⟨fun h => ⟨B.X j w, h, rfl⟩, fun ⟨s, hi, hj⟩ => hi.trans hj.symm⟩
      have hm (k : B.I) (s : B.S) : MeasurableSet {ω | B.X k ω = s} :=
        (hmeas k) (measurableSet_singleton s)
      have hd : Pairwise (Function.onFun Disjoint C) := by
        intro a b hab
        refine Set.disjoint_left.mpr ?_
        intro w ha hb
        exact hab (ha.1.symm.trans hb.1)
      have hunif (k : B.I) (s : B.S) :
          B.P {ω | B.X k ω = s} = (Fintype.card B.S : ENNReal)⁻¹ := by
        change B.P ((B.X k) ⁻¹' {s}) = _
        rw [← Measure.map_apply (hmeas k) (measurableSet_singleton s), hUnif k]
        simp [uniformOn_univ, ENNReal.div_eq_inv_mul]
      have hCmass (s : B.S) : B.P (C s) =
          (Fintype.card B.S : ENNReal)⁻¹ * (Fintype.card B.S : ENNReal)⁻¹ := by
        change B.P ({ω | B.X i ω = s} ∩ {ω | B.X j ω = s}) = _
        have hI : IndepSet {ω | B.X i ω = s} {ω | B.X j ω = s} B.P :=
          IsPairwiseIndependent.indepSet_preimage B hPair hmeas s i j hij
        exact hI.measure_inter_eq_mul.trans (congrArg₂ (fun x y : ENNReal => x * y) (hunif i s) (hunif j s))
      have hsum : B.P {ω | B.X i ω = B.X j ω} = ∑ s : B.S, B.P (C s) :=
        (congrArg B.P hC).trans ((measure_iUnion (μ := B.P) hd
          (fun s => (hm i s).inter (hm j s))).trans (tsum_fintype (fun s : B.S => B.P (C s))))
      rw [hsum]
      let m : ENNReal := Fintype.card B.S
      have he : ∑ s : B.S, B.P (C s) = ∑ _s : B.S, m⁻¹ * m⁻¹ :=
        Finset.sum_congr rfl (fun s _ => hCmass s)
      rw [he, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have hnat : Fintype.card B.S ≠ 0 := Fintype.card_ne_zero
      have hcard : m ≠ 0 := by
        change (Fintype.card B.S : ENNReal) ≠ 0
        exact_mod_cast hnat
      change m * (m⁻¹ * m⁻¹) = m⁻¹
      rw [← mul_assoc, ENNReal.mul_inv_cancel hcard (ENNReal.natCast_ne_top _), one_mul]

end Setup

end BallsAndBins
