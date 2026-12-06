/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch9.Exercise_9_13_3_MonteCarlo

/-!
# One-sided error for probabilistic primality tests

Remark 9.5.1 describes a probabilistic primality test with *one-sided error*: prime inputs are
always accepted, while composite inputs are accepted with probability at most `ε`. This module
owns the reusable `Prop`-valued predicate `Algorithm.OneSidedPrimalityTest` on the bundled
per-input probabilistic algorithm `Algorithm ℕ` of §9.7.3, together with its atomic projections.
-/

open MeasureTheory
open scoped ENNReal

@[expose] public section

universe u v

namespace ProbabilisticAlgorithm

namespace Algorithm

/-- The one-sided error condition of Remark 9.5.1 for a randomized primality test `A` with error
bound `ε`: a prime input is accepted almost surely, and a composite input `n` is accepted with
probability at most `ε`. -/
def OneSidedPrimalityTest {X : Type u} (A : Algorithm X) (prime : X → Prop)
    (ε : ℝ≥0∞) : Prop :=
  (∀ x, prime x → ∀ᵐ ω ∂A.P x, A.output x ω = true) ∧
    ∀ x, ¬ prime x → A.acceptProbability x ≤ ε

/-- The prime-acceptance half of `OneSidedPrimalityTest`: prime inputs are accepted almost
surely. -/
theorem OneSidedPrimalityTest.acceptsPrime {X : Type u} {A : Algorithm X} {prime : X → Prop}
    {ε : ℝ≥0∞} (hA : A.OneSidedPrimalityTest prime ε) :
    ∀ x, prime x → ∀ᵐ ω ∂A.P x, A.output x ω = true :=
  hA.1

/-- The composite half of `OneSidedPrimalityTest`: composite inputs are accepted with probability
at most `ε`. -/
theorem OneSidedPrimalityTest.acceptProbability_le_of_not_prime {X : Type u} {A : Algorithm X}
    {prime : X → Prop} {ε : ℝ≥0∞} (hA : A.OneSidedPrimalityTest prime ε) :
    ∀ x, ¬ prime x → A.acceptProbability x ≤ ε :=
  hA.2

end Algorithm

end ProbabilisticAlgorithm

end
