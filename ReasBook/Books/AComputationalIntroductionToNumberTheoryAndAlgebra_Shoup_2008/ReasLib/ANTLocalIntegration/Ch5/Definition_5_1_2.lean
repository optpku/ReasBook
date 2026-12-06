/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch5.Definition_5_1_2_StepFunction
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch5.Definition_5_1_1

/-!
# Definition 5.1.2: `π(x)` is a step function

Shoup remarks that the prime-counting function `π(x)` of Definition 5.1.1 is an example of a *step
function*: a function that changes values only at a discrete set of points. The reusable owner of
that notion is the predicate `Function.IsStepFunction` in
`Ch5/Definition_5_1_2_StepFunction.lean`; the labelled declaration below states the source claim
`Definition 5.1.2` for the concrete object `Nat.primeCountingReal`. The concrete discrete set of
change points of `π` is recovered by `Nat.primeCountingReal_changeSet`: the primes, embedded in `ℝ`.
-/

-- Definition 5.1.2: the abstract "step function" notion is the owner `Function.IsStepFunction`; the
-- concrete object of the source claim is `Nat.primeCountingReal`. No alias is introduced.
#check Function.IsStepFunction
#check Nat.primeCountingReal

namespace Nat

@[expose] public section

/-- Definition 5.1.2: the prime-counting function `π(x) = Nat.primeCountingReal x` is an example of
a step function, that is, a function that changes values only at a discrete set of points. Here
`Function.IsStepFunction` records that the change points of `π` form a discrete subset of `ℝ`; those
change points are the primes, which are discrete but infinite. -/
theorem primeCountingReal_isStepFunction : Function.IsStepFunction primeCountingReal :=
  sorry

/-- The concrete "discrete set of points" of Definition 5.1.2: the points at which the real-indexed
prime count `π(x) = Nat.primeCountingReal x` changes value are exactly the primes, embedded in `ℝ`.
This exposes the source wording of the step-function example without unfolding
`Function.IsStepFunction`, and connects it to the floor-based definition `Nat.primeCountingReal_def`
and `Nat.Prime`. -/
theorem primeCountingReal_changeSet :
    Function.changeSet primeCountingReal = {x : ℝ | ∃ p : ℕ, p.Prime ∧ x = (p : ℝ)} :=
  sorry

end

end Nat
