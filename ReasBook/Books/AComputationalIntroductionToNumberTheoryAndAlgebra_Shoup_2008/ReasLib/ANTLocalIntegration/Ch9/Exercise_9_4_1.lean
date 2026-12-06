/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.RandomIntRAM

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch9.Exercise_9_4_1_UnitsSampler
public import Mathlib.Probability.Distributions.Uniform

/-!
# Exercise 9.4.1 (source Exercise 9.6) — sampling `Z*_n`

The source asks for an efficient probabilistic algorithm that, on input `n ≥ 2`, outputs a
random element of `Z*_n`, the group of units modulo `n`.

The reusable owner is `ProbabilisticAlgorithm.UnitsLoop` together with the full algorithm
`ProbabilisticAlgorithm.UniformUnitsSampler` in `Ch9.Exercise_9_4_1_UnitsSampler`: uniform draws
`y ← ℤ_n` are made from the `n` residue classes, each is tested for `gcd(y, n) = 1`, and drawing
is repeated until acceptance, at which point the accepted residue class is output as a unit
modulo `n`. The stream and its execution measure are explicit data; the first accepting attempt
and the output are derived from the stream through `firstAccept`, while termination a.e. and the
output law are `Prop`-valued obligations.

The source's "analyze" clause is recorded by the acceptance probability `φ(n) / n` of one
attempt and the geometric retry tail `(1 - φ(n) / n) ^ k` of `k` independent failures. No
bit-cost model is given by the source, so no asymptotic efficiency claim is asserted.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

@[expose] public section

universe u

namespace Exercise_9_4_1

/-- Exercise 9.4.1 (source Exercise 9.6): for every integer `n ≥ 2`, the probabilistic algorithm
that takes `n` and outputs a unit modulo `n`, i.e. an element of `Z*_n = (ZMod n)ˣ`. Uniform
attempts `y ← ℤ_n` are drawn independently from the `n` residue classes, each is tested for
`gcd(y, n) = 1`, and drawing is repeated until the test accepts; the unit of the accepted draw is
output. The explicit algorithm data are the execution probability measure and the attempt stream,
and its output is computed from the stream as the unit of the first accepting attempt. The
algorithm terminates at an accepted attempt on every execution; the uniform and independence laws
of the attempts and the output law are the construction's `Prop`-valued obligations.
Representatives `t` with `gcd(t, n) = 1` are matched to `(ZMod n)ˣ` by `ZMod.unitsEquivCoprime`. -/
noncomputable def uniformUnitsSampler (n : ℕ) (hn : 2 ≤ n) [NeZero n] (Ω : Type u)
    [MeasurableSpace Ω] (P : Measure Ω) (draw : ℕ → Ω → ZMod n)
    (hP : IsProbabilityMeasure P)
    (hterm : ∀ ω : Ω, ProbabilisticAlgorithm.Terminates draw ω)
    (hdraw : ∀ k : ℕ, HasLaw (draw k)
      (PMF.uniformOfFintype (ZMod n)).toMeasure P)
    (hind : ∀ s : Finset ℕ,
      iIndepFun (fun k : (s : Set ℕ) ↦ draw k) P) :
    ProbabilisticAlgorithm.UniformUnitsSampler n Ω :=
  ProbabilisticAlgorithm.UniformUnitsSampler.uniformS n P draw hP hterm hdraw hind

/-- Exercise 9.4.1 (1): the probability that one uniform draw `y ← ℤ_n` passes the units test
`gcd(y, n) = 1` is `φ(n) / n`. -/
theorem uniformUnitsSampler_acceptance_probability (n : ℕ) (hn : 2 ≤ n) [NeZero n] :
    ProbabilisticAlgorithm.unitsAcceptanceProbability n =
      (n.totient : ℝ≥0∞) / (n : ℝ≥0∞) :=
  ProbabilisticAlgorithm.unitsAcceptanceProbability_eq_totient n

/-- Exercise 9.4.1 (2): on a terminating execution the algorithm's units test `gcd(y, n) = 1`
succeeds at the first accepting attempt. -/
theorem uniformUnitsSampler_accepted (n : ℕ) [NeZero n] (Ω : Type u)
    [MeasurableSpace Ω] (P : Measure Ω) (draw : ℕ → Ω → ZMod n) (ω : Ω)
    (hω : ProbabilisticAlgorithm.Terminates draw ω) :
    ProbabilisticAlgorithm.isUnit
      (draw (ProbabilisticAlgorithm.firstAccept (fun k ↦ draw k ω) hω) ω) = true :=
  ProbabilisticAlgorithm.firstAccept_spec (fun k ↦ draw k ω) hω

/-- Exercise 9.4.1 (3): the resampling loop terminates almost surely on input `n ≥ 2`, because
with probability `1` some uniform attempt passes the units test `gcd(y, n) = 1`. -/
theorem uniformUnitsSampler_terminates (n : ℕ) (hn : 2 ≤ n) [NeZero n] (Ω : Type u)
    [MeasurableSpace Ω] (P : Measure Ω) (draw : ℕ → Ω → ZMod n)
    (hP : IsProbabilityMeasure P)
    (hdraw : ∀ k : ℕ, HasLaw (draw k)
      (PMF.uniformOfFintype (ZMod n)).toMeasure P)
    (hind : ∀ s : Finset ℕ,
      iIndepFun (fun k : (s : Set ℕ) ↦ draw k) P) :
    ∀ᵐ ω ∂P, ProbabilisticAlgorithm.Terminates draw ω :=
  ProbabilisticAlgorithm.resampling_terminatesAe n P draw hdraw hind

/-- Exercise 9.4.1 (4): the algorithm's output at every execution is the unit of the first
accepted residue class, i.e. an element of `Z*_n = (ZMod n)ˣ`. -/
theorem uniformUnitsSampler_output_mem (n : ℕ) [NeZero n] (hn : 2 ≤ n) (Ω : Type u)
    [MeasurableSpace Ω] (P : Measure Ω) (draw : ℕ → Ω → ZMod n) (hP : IsProbabilityMeasure P)
    (hterm : ∀ ω : Ω, ProbabilisticAlgorithm.Terminates draw ω)
    (hdraw : ∀ k : ℕ, HasLaw (draw k)
      (PMF.uniformOfFintype (ZMod n)).toMeasure P)
    (hind : ∀ s : Finset ℕ,
      iIndepFun (fun k : (s : Set ℕ) ↦ draw k) P) (ω : Ω) :
    IsUnit (ProbabilisticAlgorithm.UniformUnitsSampler.outputVal
      (uniformUnitsSampler n hn Ω P draw hP hterm hdraw hind) ω : ZMod n) :=
  ProbabilisticAlgorithm.UniformUnitsSampler.output_mem
    (uniformUnitsSampler n hn Ω P draw hP hterm hdraw hind) ω

/-- Exercise 9.4.1 (5): the output of the algorithm is uniformly distributed on
`Z*_n = (ZMod n)ˣ`: every unit modulo `n` occurs with probability `1 / φ(n)`. -/
theorem uniformUnitsSampler_output_uniform (n : ℕ) [NeZero n] (hn : 2 ≤ n) (Ω : Type u)
    [MeasurableSpace Ω] (P : Measure Ω) (draw : ℕ → Ω → ZMod n) (hP : IsProbabilityMeasure P)
    (hterm : ∀ ω : Ω, ProbabilisticAlgorithm.Terminates draw ω)
    (hdraw : ∀ k : ℕ, HasLaw (draw k)
      (PMF.uniformOfFintype (ZMod n)).toMeasure P)
    (hind : ∀ s : Finset ℕ,
      iIndepFun (fun k : (s : Set ℕ) ↦ draw k) P) :
    HasLaw (ProbabilisticAlgorithm.UniformUnitsSampler.outputVal
        (uniformUnitsSampler n hn Ω P draw hP hterm hdraw hind))
      (PMF.uniformOfFintype (ZMod n)ˣ).toMeasure P :=
  ProbabilisticAlgorithm.UniformUnitsSampler.output_uniform_spec
    (uniformUnitsSampler n hn Ω P draw hP hterm hdraw hind)

/-- Exercise 9.4.1 (6): the source's efficiency analysis for `n ≥ 2`: a uniform draw on
`ℤ_n` fails the units test with probability `1 - φ(n) / n`, which is `< 1`. -/
theorem uniformUnitsSampler_failure_lt_one (n : ℕ) (hn : 2 ≤ n) [NeZero n] :
    ProbabilisticAlgorithm.unitsFailureProbability n < 1 :=
  ProbabilisticAlgorithm.unitsFailureProbability_lt_one n hn

/-- Exercise 9.4.1 (7): under independent uniform attempts, the probability that the first `k`
attempts all fail the units test is the geometric retry tail `(1 - φ(n) / n) ^ k`. -/
theorem uniformUnitsSampler_retry_tail (n : ℕ) [NeZero n] (Ω : Type u)
    [MeasurableSpace Ω] (P : Measure Ω) (draw : ℕ → Ω → ZMod n)
    (hdraw : ∀ k : ℕ, HasLaw (draw k)
      (PMF.uniformOfFintype (ZMod n)).toMeasure P)
    (hind : ∀ s : Finset ℕ,
      iIndepFun (fun k : (s : Set ℕ) ↦ draw k) P) (k : ℕ) :
    P {ω | ∀ j : Fin k, ProbabilisticAlgorithm.isUnit (draw j ω) = false} =
      ProbabilisticAlgorithm.unitsFailureProbability n ^ k :=
  ProbabilisticAlgorithm.retry_remains_after_k n P draw hdraw hind k

end Exercise_9_4_1

-- Exercise 9.4.1 also identifies the textbook's representative description of `Z*_n` with the
-- canonical unit group; the corresponding mathlib bridges are pinned here.
#check ZMod.unitsEquivCoprime
#check ZMod.val_coe_unit_coprime

end

@[expose] public section
open scoped ENNReal
namespace AntStatements.Ch9

/-- Repeated uniform residues followed by the gcd test gives a genuine efficient
fair-bit RAM sampler for the units. -/
theorem uniform_units_actual_program :
    ∃ program : ANTLocal.RandomIntRAM.Program, ∃ C d K : ℕ, 0 < C ∧ 0 < K ∧
      ∀ n : ℕ, 2 ≤ n →
      ANTLocal.RandomIntRAM.ExpectedWithin program [(n : ℤ)]
        (fun out => ∃ y : ℕ, y < n ∧ y.Coprime n ∧ out = [(y : ℤ)])
        (K * n.size^3 : ℝ≥0∞) C d ∧
      ∀ y : ℕ, y < n → y.Coprime n →
        ANTLocal.RandomIntRAM.outcomeProbability program ANTLocal.RandomIntRAM.noOracles
          [(n : ℤ)] (fun out => out = [(y : ℤ)]) = (n.totient : ℝ≥0∞)⁻¹ := by sorry

end AntStatements.Ch9
