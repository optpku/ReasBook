/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch3.Remark_3_3_1_RAM
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch3.Remark_3_3_5_InputSize
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch3.Remark_3_3_5_PolynomialTime

/-!
# Remark 3.3.5: running time grows with input size; polynomial time

The source's remark is a qualitative closing sentence of §3.2, not a mathematical assertion. It
observes that if we have an algorithm for solving a problem, we expect "larger" instances to require
more time to solve than "smaller" instances, so that a general goal in the analysis of any algorithm
is to estimate the *rate of growth* of the algorithm's running time as a function of the size of its
input; for this purpose the source measures the size of an input as the number of memory cells used
to represent it. The "larger instances require more time" half is an *expectation* rather than a
theorem (a cached or branching algorithm need not have monotone running time), so it is recorded
here as motivation and is not formalized as a declaration.

The formalizable content is the growth vocabulary the remark points at. Its concrete numeric form is
the source's definition of a *polynomial-time* algorithm: one whose running time on inputs of size
`n` is at most `a n^b + c` for some constants `a`, `b`, and `c`, which a theoretical computer
scientist writes as `n^O(1)`. The growth class `Ch3.IsPolynomialTime` on a cost function
`f : ℕ → ℕ`, its unfolding and its `n^O(1)` pointwise-domination reading live in the acyclic
foundation module `Ch3.Remark_3_3_5_PolynomialTime`; this file adds the links to the chapter's RAM
model: the length-indexed input owner `Input` and its input-size measure `inputSize` (the number
of memory cells used to represent the input), the running time
`Machine.RAM.runningTime M ((s n).toMemory)` of a terminating computation on the representation
`s n`, and the family `IsPolynomialTimeOn M s` of representations on which `M` halts and runs in
polynomial time. The associated magnitude restriction on stored numbers is the separate
Assumption 3.3.2, `Ch3.IsPolynomialMemoryBound`.
-/

namespace Ch3

public section

/-- The cost function induced by the RAM `M` on the family
`s : ℕ → Input` of successive instances of a problem: the running time of `M` on the full memory
state `(s n).toMemory`, read as a function of the index `n`, which is the source's input size
when `inputSize (s n) = n`. -/
noncomputable def runningTimeOn (M : Machine.RAM) (s : ℕ → Input) : ℕ → ℕ :=
  fun n ↦ Machine.RAM.runningTime M ((s n).toMemory)

/-- Computation rule for `runningTimeOn`: the running time of `M` on the `n`-th instance of the
family is `Machine.RAM.runningTime M ((s n).toMemory)`. -/
theorem runningTimeOn_apply (M : Machine.RAM) (s : ℕ → Input) (n : ℕ) :
    runningTimeOn M s n = Machine.RAM.runningTime M ((s n).toMemory) :=
  sorry

/-- The RAM `M` halts on every instance of the family `s : ℕ → Input`; this is the family-level
halting fact, kept separate from the growth bound because `runningTime` reports `0` on a
non-halting input. -/
def HaltsOn (M : Machine.RAM) (s : ℕ → Input) : Prop :=
  ∀ n : ℕ, Machine.RAM.halts M (s n).toMemory

/-- Remark 3.3.5 (1): the family-level reading of polynomial time, for the family
`s : ℕ → Input` of successive instances of a problem. `IsPolynomialTimeOn M s` holds when the
RAM `M` halts on every representation `(s n).toMemory` and its running time
`n ↦ runningTime M ((s n).toMemory)` is polynomial time in the input size `n`, exactly the
source's "running time on inputs of size `n` is at most `a n^b + c`". -/
def IsPolynomialTimeOn (M : Machine.RAM) (s : ℕ → Input) : Prop :=
  HaltsOn M s ∧ Ch3.IsPolynomialTime (runningTimeOn M s)

/-- Remark 3.3.5 (2): the explicit-constant form of `IsPolynomialTimeOn`: the RAM `M` halts on
every representation `(s n).toMemory` and there are constants `a`, `b`, and `c` with
`runningTime M ((s n).toMemory) ≤ a n^b + c` for every index `n`; when `inputSize (s n) = n`,
this is the source's bound in the input size. This is the form downstream running-time estimates
apply. -/
theorem isPolynomialTimeOn_iff (M : Machine.RAM) (s : ℕ → Input) :
    IsPolynomialTimeOn M s ↔
      HaltsOn M s ∧
        ∃ a b c : ℕ, ∀ n : ℕ,
          Machine.RAM.runningTime M ((s n).toMemory) ≤ a * n ^ b + c :=
  sorry

/-- Remark 3.3.5 (3): the source's *rate of growth* measured in the number of memory cells used to
represent the input. For a family `s` whose index is its input size, a polynomial bound on the RAM
running time is a polynomial bound in `inputSize (s n)`, in the constant-polynomial form of
`Ch3.IsPolynomialTime`. -/
theorem isPolynomialTimeOn_iff_inputSize (M : Machine.RAM) (s : ℕ → Input)
    (hsize : ∀ n : ℕ, inputSize (s n) = n) :
    IsPolynomialTimeOn M s ↔
      HaltsOn M s ∧ ∃ a b c : ℕ, ∀ n : ℕ,
        Machine.RAM.runningTime M ((s n).toMemory) ≤ a * (inputSize (s n)) ^ b + c :=
  sorry

end

end Ch3

/-! Remark 3.3.5: the vocabulary of growth rates, input size in memory cells, and the
polynomial-time class reused from the chapter's existing owners. -/
#check Ch3.Input
#check Ch3.inputSize
#check Ch3.runningTimeOn
#check Ch3.IsPolynomialTime
#check Ch3.IsPolynomialTimeOn
