/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch5.Exercise_5_4_2_ArrayAlgorithm
public import Mathlib.Analysis.Asymptotics.Defs

/-! Bounds for the simultaneously live small-prime sieve and marking block. -/

public section

open Asymptotics Filter

namespace Nat

/-- Exercise 5.4.2, auxiliary-space certificate: the segmented sieve keeps the small sieve and at most one block of size `⌊√n⌋`. This is the
usable, constant-slack form of the source's *"auxiliary array of size just `O(√n)`"* — the bound the
plain sieve of size `n` fails to meet. -/
theorem segmented_auxSlots_const :
    ∃ C : ℕ, 0 < C ∧ ∀ n : ℕ, 0 < n → (SieveAlgorithm.segmented).auxSlots n ≤ C * n.sqrt :=
  sorry

/-- Exercise 5.4.2, asymptotic reading of the auxiliary-space bound: the segmented sieve's
auxiliary array size is `O(√n)` in mathlib's `=O[atTop]` sense, i.e. the source's big-`O` statement.
This is the asymptotic counterpart of the explicit-constant certificate
`segmented_auxSlots_const`. -/
theorem segmented_auxSlots_isBigO_sqrt :
    Asymptotics.IsBigO atTop (fun n : ℕ ↦ ((SieveAlgorithm.segmented).auxSlots n : ℝ))
      (fun n : ℕ ↦ ((n.sqrt : ℕ) : ℝ)) :=
  sorry

end Nat
