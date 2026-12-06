/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch10.Example_10_1_1_SampleLaw
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch10.Algorithm_10_3_1
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch9.Exercise_9_13_1_LanguageRecognition
public import Mathlib.Data.Nat.Size

/-!
# The Miller–Rabin algorithm as a probabilistic algorithm (source Example 10.1.1)

The Miller–Rabin test of §10.2 is read as a bundled `ProbabilisticAlgorithm.Algorithm ℕ`: on input
`n ≥ 2` the execution sample space is the `k` sampled residues `Fin k → Zₙ⁺` with the uniform
product law `Ch10.eulerSampleLaw n k`, the output is the concrete procedure
`Ch10.millerRabin n k`, and the running time counts the input reading plus one step per sampled
residue and one step per Miller–Rabin test-set query.

The core `Ch10.millerRabinAlgorithmCore k` is the source-facing bundled algorithm; since the input
side condition `n ≥ 2` is not part of its data, `Ch10.millerRabinAlgorithm n k hn` names that same
core for inputs in the source range. All projection lemmas are therefore stated at the core and
transported to `Ch10.millerRabinAlgorithm` by the `_eq` bridge lemmas, so later items can use the
data without depending on definitional unfolding.

This module owns that constructive witness together with its projection and recognition companion
lemmas, so later language-recognition items can import it directly without the full Example 10.1.1
file. Only `Prop`-valued time and recognition laws are deferred.

Statements only; deferred proof bodies are exactly `:= sorry`.
-/

open MeasureTheory

public section

namespace Ch10

/-- The execution time of the Miller–Rabin algorithm on input `n ≥ 2` and sampled residues `αs`:
one step to read the input, one step per sampled residue, and one step for each successful
membership query `α_i ∈ L′ₙ`. This is an explicit computable bound, not a cost model. -/
def millerRabinStepCount (n k : ℕ) (αs : Fin k → ZMod n) : ℕ :=
  1 + k + ∑ i, if αs i ∈ millerRabinSet n then 1 else 0

/-- The Miller–Rabin test as a probabilistic algorithm on inputs `n ≥ 2`: the `k` rounds are the
uniformly sampled residues of `Fin k → Zₙ⁺` (`Ch10.eulerSampleLaw n k`), the output is
`Ch10.millerRabin n k`, and each execution takes `Ch10.millerRabinStepCount n k αs` steps. All
sample, output, and time data are explicit. -/
@[expose] noncomputable def millerRabinAlgorithmCore (k : ℕ) :
    ProbabilisticAlgorithm.Algorithm ℕ where
  Ω n := Fin k → {a : ZMod n // a ≠ 0}
  measurableSpaceΩ _ := by infer_instance
  P n := eulerSampleLaw n k
  prob := fun n ↦ eulerSampleLaw_isProbabilityMeasure n k sorry
  output n αs := millerRabin n k fun i ↦ (αs i).1
  time n αs := millerRabinStepCount n k fun i ↦ (αs i).1

/-- The Miller–Rabin test with round count `k` as a bundled probabilistic algorithm on integer
inputs, specialized to inputs `n ≥ 2` through the condition `_hn` (its data do not depend on that
proof). -/
noncomputable abbrev millerRabinAlgorithm (n k : ℕ) (_hn : 2 ≤ n) :
    ProbabilisticAlgorithm.Algorithm ℕ :=
  millerRabinAlgorithmCore k

/-- Bridge: the input-indexed specialization `Ch10.millerRabinAlgorithm n k hn` is the core
algorithm `Ch10.millerRabinAlgorithmCore k`. -/
theorem millerRabinAlgorithm_eq_core (n k : ℕ) (_hn : 2 ≤ n) :
    millerRabinAlgorithm n k _hn = millerRabinAlgorithmCore k :=
  rfl

/-- The execution sample space of `Ch10.millerRabinAlgorithm` on input `n ≥ 2`: the `k` sampled
residues `Fin k → Zₙ⁺`, as a type-level datum. -/
abbrev millerRabinSample (n k : ℕ) : Type := Fin k → {a : ZMod n // a ≠ 0}

/-- The execution sample space of the Miller–Rabin algorithm on input `n ≥ 2` with `k` rounds is
the type `Fin k → Zₙ⁺` of sampled non-zero-residue tuples. -/
theorem millerRabinAlgorithm_sampleType (n k : ℕ) (_hn : 2 ≤ n) :
    (millerRabinAlgorithm n k _hn).Ω n = millerRabinSample n k :=
  sorry

/-- Sample-law specification: the execution law of the Miller–Rabin core on input `n` is
`Ch10.eulerSampleLaw n k`, the uniform product law on the sampled residues. -/
theorem millerRabinAlgorithmCore_input (k n : ℕ) (s : Set (millerRabinSample n k)) :
    (millerRabinAlgorithmCore k).P n s = eulerSampleLaw n k s :=
  sorry

/-- Sample-law specification: the execution law of `Ch10.millerRabinAlgorithm n k hn` on input
`n ≥ 2` is `Ch10.eulerSampleLaw n k`, the uniform product law on the sampled residues. -/
theorem millerRabinAlgorithm_input (n k : ℕ) (_hn : 2 ≤ n)
    (s : Set (millerRabinSample n k)) :
    (millerRabinAlgorithm n k _hn).P n s = eulerSampleLaw n k s :=
  millerRabinAlgorithmCore_input k n s

/-- Output specification: the Miller–Rabin core outputs `Ch10.millerRabin n k` applied to the
sampled residues, i.e. the concrete procedure of Algorithm 10.3.1. -/
theorem millerRabinAlgorithmCore_output (k n : ℕ) (ω : millerRabinSample n k) :
    (millerRabinAlgorithmCore k).output n ω =
      millerRabin n k fun i ↦ (ω i).1 :=
  sorry

/-- Output specification: the Miller–Rabin algorithm outputs `Ch10.millerRabin n k` applied to the
sampled residues, i.e. the concrete procedure of Algorithm 10.3.1. -/
theorem millerRabinAlgorithm_output (n k : ℕ) (_hn : 2 ≤ n) (ω : millerRabinSample n k) :
    (millerRabinAlgorithm n k _hn).output n ω =
      millerRabin n k fun i ↦ (ω i).1 :=
  millerRabinAlgorithmCore_output k n ω

/-- Time specification: every execution of the Miller–Rabin core takes
`Ch10.millerRabinStepCount n k` steps. -/
theorem millerRabinAlgorithmCore_time (k n : ℕ) (ω : millerRabinSample n k) :
    (millerRabinAlgorithmCore k).time n ω =
      millerRabinStepCount n k fun i ↦ (ω i).1 :=
  sorry

/-- Time specification: every execution of the Miller–Rabin algorithm takes
`Ch10.millerRabinStepCount n k` steps. -/
theorem millerRabinAlgorithm_time (n k : ℕ) (_hn : 2 ≤ n) (ω : millerRabinSample n k) :
    (millerRabinAlgorithm n k _hn).time n ω =
      millerRabinStepCount n k fun i ↦ (ω i).1 :=
  millerRabinAlgorithmCore_time k n ω

/-- Acceptance-probability specification: the acceptance probability of the Miller–Rabin core on
input `n` is the `Ch10.eulerSampleLaw n k`-measure of the sampled tuples that the procedure
accepts. -/
theorem millerRabinAlgorithmCore_acceptProbability (k n : ℕ) :
    (millerRabinAlgorithmCore k).acceptProbability n =
      eulerSampleLaw n k {αs | millerRabin n k (fun i ↦ (αs i).1) = true} :=
  sorry

/-- Acceptance-probability specification: the acceptance probability of `Ch10.millerRabinAlgorithm`
on input `n ≥ 2` is the `Ch10.eulerSampleLaw n k`-measure of the sampled tuples that the procedure
accepts. -/
theorem millerRabinAlgorithm_acceptProbability (n k : ℕ) (_hn : 2 ≤ n) :
    (millerRabinAlgorithm n k _hn).acceptProbability n =
      eulerSampleLaw n k {αs | millerRabin n k (fun i ↦ (αs i).1) = true} :=
  millerRabinAlgorithmCore_acceptProbability k n

/-- On a prime input the procedure accepts every sampled tuple, so the Miller–Rabin algorithm
accepts with probability `1`; in particular it never rejects a prime. -/
theorem millerRabinAlgorithm_acceptProbability_prime (n k : ℕ) (_hn : 2 ≤ n) (hp : n.Prime) :
    (millerRabinAlgorithm n k _hn).acceptProbability n = 1 :=
  sorry

/-- The Miller–Rabin algorithm, as a family over all inputs `n ≥ 2` and round counts `k`, runs in
expected polynomial time in the input size `Nat.size n`: there are constants `a`, `b`, `c` such
that for every input `n ≥ 2` and every round count `k` the expected execution time is at most
`a * Nat.size n ^ b + c`. The source gives no cost formula, so no specific polynomial is
asserted. -/
theorem millerRabinAlgorithm_runsInExpectedPolynomialTime :
    ∃ a b c : ℕ, ∀ (n k : ℕ) (_hn : 2 ≤ n),
      (millerRabinAlgorithm n k _hn).expectedTime n ≤
          (a : ENNReal) * (Nat.size n : ENNReal) ^ b + c :=
  sorry

end Ch10
