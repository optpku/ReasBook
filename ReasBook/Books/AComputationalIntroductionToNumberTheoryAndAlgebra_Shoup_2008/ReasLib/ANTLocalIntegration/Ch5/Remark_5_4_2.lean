/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch5.Remark_5_4_2_SieveCost
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch5.Proposition_5_4_1
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch5.Exercise_5_4_3_DivisorTable

/-!
# Remark 5.4.2: `O(n len(n))` sieve running-time bound

Source (Shoup, §5.4, immediately after `T(n) = ∑_{k=1}^{⌊√n⌋} 1/k ∼ (1/2) log n`):
"This implies a `O(n len(n))` bound on the running time of the algorithm."

The cost datum `kernelCost n = n · T(n)` and its asymptotic companions live in the foundation module
`Ch5.Remark_5_4_2_SieveCost`. This file keeps the labelled source-facing `#check` block and the
labelled theorem.
-/

@[expose] public section

open Filter
open scoped Asymptotics

namespace PrimeSieveTime

-- Canonical reused owners: the reciprocal sum `T(n)`, its `O(log n)` reading, and the chapter's
-- explicit-constant `n · len(n)` cost predicate.
#check PrimeSieveTime.sumRecip
#check PrimeSieveTime.sumRecip_isBigO_log
#check Nat.DivisorCountTable.CostBoundedBy

/-- Remark 5.4.2: this implies a `O(n len(n))` bound on the running time of the algorithm. The
running time is the pessimistic sieve kernel cost `kernelCost n = n · T(n)`, with
`T(n) = ∑_{k=1}^{⌊√n⌋} 1/k`, and `len(n) = Nat.size n` is the bit length: there is a positive real
constant `C` with `kernelCost n ≤ C · n · len(n)` for every `n ≥ 1`. -/
theorem sieve_isBigO_kernelCost :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → kernelCost n ≤ C * ((n : ℝ) * (Nat.size n : ℝ)) :=
  sorry

end PrimeSieveTime

-- The harmonic estimate now bounds the executed initialization, flag tests and writes.
#check PrimeSieveTime.sieveWork_le_kernelCost
#check PrimeSieveTime.sieveWork_isBigO
