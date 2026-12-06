/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch11.SourceDiscreteLog

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch11.Exercise_11_6_5_DiscreteLogSampler
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch10.Notation_10_5_1_Exponent
public import Mathlib.RingTheory.ZMod.UnitsCyclic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.ZMod.Basic

/-!
# Exercise 11.6.5: random self-reduction for the discrete logarithm on random inputs

Source (Shoup, Exercise 11.11, §11.3 *The Diffie–Hellman key establishment protocol*): suppose
that a probabilistic algorithm `A` takes as input a prime `p`, a prime `q` dividing `p - 1`, and
`γ ∈ Z_p^*` generating a subgroup `G = ⟨γ⟩` of order `q`, together with `α ∈ G`, and outputs either
"failure" or `log_γ α`. Assume `A` runs in expected polynomial time and succeeds with probability
`ε(p, q, γ)` on a randomly chosen `α ∈ G`, the probability being taken over the random choice of `α`
and the coins of `A`. Then there is a probabilistic algorithm `A′`, on the same inputs, running in
expected polynomial time, that satisfies: if `ε(p, q, γ) ≥ 0.001`, then for all `α ∈ G`, `A′`
computes `log_γ α` with probability at least `0.999`.

Formalization. The fixed instance `(p, q, γ)` of the chapter is the unit group `(ZMod p)ˣ`, the
subgroup is `G = Subgroup.zpowers γ`, and `log_γ α` is `Ch10.logZMod`. The execution model of `A`
is the sampler carrier `Ch10.DiscreteLogSampler q γ hγ` of the sibling module
`Ch11.Exercise_11_6_5_DiscreteLogSampler`, whose success probability `ε(p, q, γ)` is `successProb`
and whose per-input running time is `expectedTimeAt`, with the source's "`A` runs in expected
polynomial time" read per input, as `RunsInExpectedPolynomialTimeAt φ` for an input-size function
`φ`. The source's construction is `A′ := DiscreteLogSampler.amplifiedTrial A`: `A′` runs three
independent shifted trials, each drawing `α * γ ^ rᵢ` for an independent uniform `rᵢ ∈ ℤ_q`,
invoking `A` on it, and shifting the answer back by `rᵢ`; it succeeds as soon as one trial returns
`log_γ α`. The per-input success probability is `successAt`, and `successAt_amplified_ge` gives the
source's `0.999` conclusion for `ε ≥ 0.001`.

The source's two conclusions are split into the two atomic labeled theorems
`exercise_11_6_5_amplified_runsInExpectedPolynomialTimeAt` (`A′` runs in expected polynomial time)
and `exercise_11_6_5_amplified_successAt` (for every `α ∈ G`, `A′` computes `log_γ α` with
probability at least `0.999`). Both are stated for the concrete algorithm
`amplifiedTrial A`, never for an existential witness.
Statements only; every theorem-like proof body is exactly `:= sorry`.
-/

@[expose] public section

open Subgroup Ch10 MeasureTheory
open scoped ENNReal

/-- Exercise 11.6.5 (source Exercise 11.11), (1): let `A` be the probabilistic discrete-log
algorithm on the source's instance — `p` prime, `q` prime dividing `p - 1`, `γ ∈ Z_p^*` of order `q`
generating `G = ⟨γ⟩` — drawing `α` uniformly from `G` (`hA₀`) and running in expected polynomial
time on every input (`htime`). Then the algorithm `A′ := amplifiedTrial A` obtained from `A` by
three independent shifted trials also runs in expected polynomial time on every input.

The hypotheses record the source's instance: `hp`, `hq` are the primality of `p` and `q`, `hpq` is
`q ∣ p - 1`, `hγ : orderOf γ = q` fixes the subgroup `G = ⟨γ⟩` to have order `q`, and
`hdiv : orderOf γ ∣ q` is the formal order condition making `Ch10.logZMod γ q` well defined,
carried explicitly as a source side condition rather than derived from `hγ`. The ambient
arguments required by the sibling API are passed explicitly: a `MeasurableSpace` on the finite
subgroup `⟨γ⟩` (the carrier of `uniformLawOnZpowers γ` and of `A.draw`, which is the group
`G = ⟨γ⟩` itself since `γ : (ZMod p)ˣ`), `Nonempty ⟨γ⟩` for uniform sampling, and `Fintype (ZMod q)`
for the three trial shifts. The ambient space on `(ZMod p)ˣ` is not needed: the sampler acts on
`G = Subgroup.zpowers γ`. The size function `φ` is the source's input-size parameter of `A`. -/
theorem exercise_11_6_5_amplified_runsInExpectedPolynomialTimeAt (p q : ℕ) (hp : p.Prime)
    (hq : q.Prime) (hpq : q ∣ p - 1) (γ : (ZMod p)ˣ) (hγ : orderOf γ = q) (hdiv : orderOf γ ∣ q)
    [Fintype (Subgroup.zpowers γ)] [Nonempty (Subgroup.zpowers γ)]
    [MeasurableSpace (Subgroup.zpowers γ)] [Fintype (ZMod q)] (φ : (ZMod p)ˣ → ℕ)
    (A : DiscreteLogSampler q γ hdiv)
    (hA₀ : DiscreteLogSampler.HasUniformInputLaw A (DiscreteLogSampler.uniformLawOnZpowers γ))
    (htime : DiscreteLogSampler.RunsInExpectedPolynomialTimeAt A φ) :
    DiscreteLogSampler.RunsInExpectedPolynomialTimeAt (DiscreteLogSampler.amplifiedTrial A) φ :=
  sorry

/-- Exercise 11.6.5 (source Exercise 11.11), (2): for every `α ∈ G`, the three-trial amplified
algorithm `A′ := amplifiedTrial A` computes `log_γ α` with probability at least `0.999`, provided
`A` draws `α` uniformly from `G` (`hA₀`) and succeeds with probability `ε(p, q, γ) = A.successProb
≥ 0.001` (`hε`).

The hypotheses record the source's instance: `hp`, `hq` are the primality of `p` and `q`, `hpq` is
`q ∣ p - 1`, `hγ : orderOf γ = q` fixes the subgroup `G = ⟨γ⟩` to have order `q`, and
`hdiv : orderOf γ ∣ q` is the formal order condition making `Ch10.logZMod γ q` well defined. The
ambient arguments required by the sibling API are passed explicitly: a `MeasurableSpace` on the
finite subgroup `⟨γ⟩` (the carrier of the sampler's input), `Nonempty ⟨γ⟩` for uniform sampling,
and `Fintype (ZMod q)` for the three trial shifts. -/
theorem exercise_11_6_5_amplified_successAt (p q : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hpq : q ∣ p - 1) (γ : (ZMod p)ˣ) (hγ : orderOf γ = q) (hdiv : orderOf γ ∣ q)
    [Fintype (Subgroup.zpowers γ)] [Nonempty (Subgroup.zpowers γ)]
    [MeasurableSpace (Subgroup.zpowers γ)] [Fintype (ZMod q)]
    (A : DiscreteLogSampler q γ hdiv)
    (hA₀ : DiscreteLogSampler.HasUniformInputLaw A (DiscreteLogSampler.uniformLawOnZpowers γ))
    (hε : (0.001 : ℝ) ≤ A.successProb) :
    ∀ α ∈ Subgroup.zpowers γ,
      (0.999 : ℝ) ≤ DiscreteLogSampler.successAt (DiscreteLogSampler.amplifiedTrial A) α :=
  sorry

@[expose] public section
noncomputable section
open scoped ENNReal BigOperators
namespace AntStatements.Ch11
open ANTLocal.RandomIntRAM

def sourceDiscreteLogInput (p q : ℕ) (γ a : (ZMod p)ˣ) : List ℤ :=
  [(p : ℤ), (q : ℤ), ((γ : ZMod p).val : ℤ), ((a : ZMod p).val : ℤ)]

def sourceDiscreteLogOutput {p : ℕ} (q : ℕ) (γ a : (ZMod p)ˣ) (out : List ℤ) : Prop :=
  ∃ x < q, γ ^ (x : ℕ) = a ∧ out = [(x : ℤ)]

/-- Uniform averaging over the generated subgroup and over the solver's coins. -/
def sourceDiscreteLogAverage (code : ANTLocal.RandomIntRAM.Program)
    (p q : ℕ) (γ : (ZMod p)ˣ) : ℝ≥0∞ :=
  (∑ x ∈ Finset.range q,
    outcomeProbability code noOracles (sourceDiscreteLogInput p q γ (γ^x))
      (sourceDiscreteLogOutput q γ (γ^x))) / (q : ℝ≥0∞)

theorem discreteLog_self_reduction_actual_program
    (A : ANTLocal.RandomIntRAM.Program)
    (hA : ∃ C d K e : ℕ, ∀ (p q : ℕ) (γ a : (ZMod p)ˣ),
      p.Prime → q.Prime → orderOf γ = q → a ∈ Subgroup.zpowers γ →
        ExpectedWithin A (sourceDiscreteLogInput p q γ a)
          (fun out => out = [] ∨ sourceDiscreteLogOutput q γ a out)
          (K * (p.size + 1)^e : ℝ≥0∞) C d) :
    ∃ B : ANTLocal.RandomIntRAM.Program, ∃ C d K e : ℕ,
      ∀ (p q : ℕ) (γ a : (ZMod p)ˣ),
      p.Prime → q.Prime → orderOf γ = q → a ∈ Subgroup.zpowers γ →
        ExpectedWithin B (sourceDiscreteLogInput p q γ a)
          (fun out => out = [] ∨ sourceDiscreteLogOutput q γ a out)
          (K * (p.size + 1)^e : ℝ≥0∞) C d ∧
        ((1/1000 : ℝ≥0∞) ≤ sourceDiscreteLogAverage A p q γ →
          (999/1000 : ℝ≥0∞) ≤ outcomeProbability B noOracles
            (sourceDiscreteLogInput p q γ a) (sourceDiscreteLogOutput q γ a)) :=
  sorry

end AntStatements.Ch11
end
