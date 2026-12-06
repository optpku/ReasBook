/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch5.Proposition_5_4_1_SieveTime
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch5.Exercise_5_4_1
public import Mathlib.Analysis.Asymptotics.Defs

/-!
# Remark 5.4.2: sieve kernel cost `n · T(n)` and its bit-length bound

Source (Shoup, §5.4, immediately after the estimate `T(n) = O(log n)` of Proposition 5.4.1):
"This implies a `O(n len(n))` bound on the running time of the algorithm", where `len(n)` is the bit
length `Nat.size n`.

This module owns the reusable pessimistic sieve cost datum `PrimeSieveTime.kernelCost n = n · T(n)`,
with `T = PrimeSieveTime.sumRecip` (the reciprocal sum of Proposition 5.4.1), and the asymptotic
companions expressing the source's `O(n len(n))` bound. The sum `T(n)` itself and its `O(log n)`
reading `PrimeSieveTime.sumRecip_isBigO_log` are owned by `Ch5.Proposition_5_4_1`.
-/

@[expose] public section

open Filter
open scoped Asymptotics

namespace PrimeSieveTime

/-- The pessimistic sieve kernel cost `n · T(n)`, where `T(n) = ∑_{k=1}^{⌊√n⌋} 1/k` is the
running-time reciprocal sum `PrimeSieveTime.sumRecip` of Proposition 5.4.1. With a constant number
of operations per executed inner-loop step, summing `O(n/k)` over `k = 1, …, ⌊√n⌋` produces this
total cost. -/
noncomputable def kernelCost (n : ℕ) : ℝ :=
  n * sumRecip n

/-- Unfolding companion for the sieve kernel cost: `kernelCost n = n · sumRecip n`. -/
theorem kernelCost_eq (n : ℕ) : kernelCost n = (n : ℝ) * sumRecip n :=
  rfl

/-- Core form of the remark's bound: the sieve kernel cost `n · T(n)` is `O(n log n)`, the
consequence of Proposition 5.4.1's `T(n) = O(log n)` together with the factor `n`. This is the
intermediate asymptotic from which the source's `O(n len(n))` bound follows. -/
theorem kernelCost_isBigO_n_mul_log :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n → kernelCost n ≤ C * ((n : ℝ) * Real.log n) :=
  sorry

/-- Asymptotic (`IsBigO`) reading of Remark 5.4.2: the sieve kernel cost `n · T(n)` is
`O(n · len(n))` along `atTop`, with `len(n) = Nat.size n` the bit length. This is the same content
as the labelled `sieve_isBigO_kernelCost` in `Ch5.Remark_5_4_2` in the filter-based asymptotic
surface. -/
theorem kernelCost_isBigO :
    Asymptotics.IsBigO atTop kernelCost (fun n : ℕ ↦ (n : ℝ) * (Nat.size n : ℝ)) :=
  sorry

/-- The operation counter of the implemented sieve. -/
def sieveWork (n : ℕ) : ℕ := (Nat.sieveArrayRun n).2

/-- The unfiltered harmonic sum bounds the marking work, in addition to
initialization and the outer-loop flag tests. -/
theorem sieveWork_le_kernelCost (n : ℕ) :
    (sieveWork n : ℝ) ≤ (n + 1 : ℕ) + (n.sqrt : ℕ) + kernelCost n :=
  sorry

/-- The actual sieve has the source's preliminary time bound. -/
theorem sieveWork_isBigO :
    Asymptotics.IsBigO atTop (fun n : ℕ ↦ (sieveWork n : ℝ))
      (fun n : ℕ ↦ (n : ℝ) * (Nat.size n : ℝ)) :=
  sorry

end PrimeSieveTime
