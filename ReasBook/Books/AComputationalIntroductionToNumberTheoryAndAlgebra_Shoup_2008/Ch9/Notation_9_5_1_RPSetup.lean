/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch9.Remark_9_4_2_GenerateAndTest

/-!
# The setup of Algorithm RP of §9.4.1

Algorithm RP on input `m ≥ 2` is the generate-and-test loop

`repeat n ← {2, …, m} until IsPrime(n); output n`,

i.e. the §9.3 loop `C` specialized to the uniform sampler on the candidate set `{2, …, m}` and
the deterministic primality test `IsPrime`.

This module owns the reusable owner `RPSetup`, a `GenerateAndTest` run of Algorithm RP on a
fixed input `m` together with the source's names for its random variables: `L`, `Z` and `Z₁` are
inherited from the canonical loop, while the output `N = Youtput`, the first-iteration value
`N₁ = Y₁`, and the composite event `C₁` are attached here. The concrete data (the sampler, the
test, the measure and the random variables) is explicit; only the `Prop`-valued specification
lemmas are deferred.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

public section

universe u v

/-- The setup of the §9.4.1 analysis of Algorithm RP: one run of the §9.3 generate-and-test
loop `C` specialized to Algorithm RP, recording the fixed input `m` and its bit length `l = len m`
together with the execution measure `P`. The source's random variables `L` (loop iterations),
`Z` (total running time), `Z₁` (first-iteration running time), `H₁` (halts in the first iteration)
are inherited from the underlying `GenerateAndTest`, while `N` (output), `N₁` (value assigned to
`n` in the first iteration) and the composite event `C₁` are exposed as projections below. -/
structure RPSetup (Ω : Type u) [MeasurableSpace Ω] where
  /-- The fixed input `m` of Algorithm RP. -/
  m : ℕ
  /-- The input size `l = len m`; the source's running-time bounds `τ l` are stated in terms of
  it. -/
  l : ℕ
  /-- The source's assertion that `l` is the bit length of `m`, i.e. the number of bits in `m`. -/
  l_eq_size : l = m.size
  /-- The execution probability measure `P` on the sample space `Ω`. -/
  P : Measure Ω
  /-- `P` is a probability measure. -/
  isProbabilityMeasure : IsProbabilityMeasure P
  /-- The underlying §9.3 generate-and-test run of Algorithm RP on input `m`, carrying the loop
  body (the sampler `n ← {2, …, m}` and the test `IsPrime`), the random variables `L`, `Z`, `Z₁`,
  the event `H₁` and the output `Youtput`. Algorithm RP samples and outputs integers, so the
  loop variable type is `ℕ`. -/
  run : GenerateAndTest.{u, 0} Ω
  /-- The loop variable type of Algorithm RP is `ℕ`: the sampler draws `n ← {2, …, m}` and the
  algorithm outputs the integer `n`, so `run.Y = ℕ`. -/
  run_Y_eq_nat : run.Y = ℕ

namespace RPSetup

variable {Ω : Type u} [MeasurableSpace Ω]

/-- The canonical §9.3 owner underlying an `RPSetup`: downstream statements recover the
generate-and-test loop `C`, its random variables and its specification lemmas from it. -/
def toGenerateAndTest (S : RPSetup Ω) : GenerateAndTest Ω := S.run

/-- `N`, the random variable representing the output of Algorithm RP on input `m`: the source's
name for the output `Youtput` of the underlying loop. -/
def N (S : RPSetup Ω) : Ω → ℕ := fun ω => cast S.run_Y_eq_nat (S.run.Youtput ω)


/-- The composite-output event of `RP`: the run `ω` outputs a number that is not prime. It is the
event whose probability is the Algorithm `RP` failure probability `γ(m, k)`. -/
def compositeOutput (S : RPSetup Ω) : Set Ω := {ω | ¬ Nat.Prime (S.N ω)}

/-- The composite-output event is the preimage of the composite numbers under the output random
variable `N`. -/
theorem compositeOutput_eq_preimage (S : RPSetup Ω) :
    S.compositeOutput = S.N ⁻¹' {n : ℕ | ¬ Nat.Prime n} := sorry

/-- `N₁`, the random variable representing the value assigned to `n` in the first loop iteration
of Algorithm RP: the source's name for `Y₁` of the underlying loop. -/
def N₁ (S : RPSetup Ω) : Ω → ℕ := fun ω => cast S.run_Y_eq_nat (S.run.Y₁ ω)

/-- `C₁`, the event that `N₁` is composite, i.e. that the value assigned to `n` in the first loop
iteration is not prime. -/
def C₁ (S : RPSetup Ω) : Set Ω := {ω | ¬ Nat.Prime (S.N₁ ω)}

/-- The fixed input `m` of the setup is at least `2`, as Algorithm RP requires: `2 ≤ m`. -/
def InputAtLeastTwo (S : RPSetup Ω) : Prop := 2 ≤ S.m

/-- The candidate set `{2, …, m}` from which each loop iteration samples `n`, i.e.
`Set.Icc 2 m`. -/
def candidates (S : RPSetup Ω) : Set ℕ := Set.Icc 2 S.m

/-- The sampler of Algorithm RP draws `n` uniformly from the candidate set `{2, …, m}`: the
underlying generate-and-test loop's possible outputs `T` are exactly `candidates`. -/
theorem run_T_eq_candidates (S : RPSetup Ω) :
    S.run.T = cast (congrArg Set S.run_Y_eq_nat.symm) S.candidates := sorry

/-- The test of Algorithm RP is the deterministic primality test `IsPrime`: an offered value `n`
is accepted exactly when `n` is prime. -/
theorem run_B_eq_isPrime (S : RPSetup Ω) (n : ℕ) (ω : Ω) :
    S.run.B (cast S.run_Y_eq_nat.symm n) ω = decide (Nat.Prime n) := sorry

/-- Bridge from the source name `N` to the canonical output random variable `Youtput`. -/
theorem N_eq_Youtput (S : RPSetup Ω) : S.N = fun ω => cast S.run_Y_eq_nat (S.run.Youtput ω) := sorry

/-- Bridge from the source name `N₁` to the canonical first-iteration value `Y₁`. -/
theorem N₁_eq_Y₁ (S : RPSetup Ω) : S.N₁ = fun ω => cast S.run_Y_eq_nat (S.run.Y₁ ω) := sorry

/-- Bridge from the source's first-iteration value `N₁` to the generator of Algorithm RP: the
value assigned to `n` in the first loop iteration is the sampled value `A ω`. -/
theorem N₁_eq_A (S : RPSetup Ω) (ω : Ω) : S.N₁ ω = cast S.run_Y_eq_nat (S.run.A ω) := sorry

/-- Membership in the composite event `C₁`: `ω ∈ C₁` exactly when the first-iteration value
`N₁ ω` is composite, i.e. not prime. -/
theorem mem_C₁_iff (S : RPSetup Ω) (ω : Ω) : ω ∈ S.C₁ ↔ ¬ Nat.Prime (S.N₁ ω) := sorry

/-- Membership in the source's first-iteration halting event `H₁`, delegating to the canonical
characterization of the underlying loop: `Algorithm RP` halts in the first loop iteration exactly
when the loop runs exactly one iteration and its test accepts the first sampled value `A ω`. -/
theorem mem_H₁_iff (S : RPSetup Ω) (ω : Ω) :
    ω ∈ S.run.H₁ ↔ S.run.L ω = 1 ∧ S.run.B (S.run.A ω) ω = true := sorry

end RPSetup

end
