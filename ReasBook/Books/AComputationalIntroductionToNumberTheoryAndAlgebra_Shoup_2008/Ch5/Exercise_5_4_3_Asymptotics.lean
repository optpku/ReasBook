/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch5.Exercise_5_4_3_DivisorTable
public import Mathlib.Analysis.Asymptotics.Defs

/-!
# Exercise 5.4.3: the `O(n · len(n))` asymptotic certificate

Source (Shoup, §5.4, the exercise labelled `Exercise 5.4.3`): the divisor-count table algorithm must
run *"in time `O(n · len(n))`"*, where `len(n)` is the bit length. This module records the mathlib
asymptotic reading of that bound for a chosen operation-count function `time : ℕ → ℕ`: the bare
`O` statement `Nat.divisorCountTable_isBigO` (`Asymptotics.IsBigO` along `atTop`) and its explicit-
constant certificate `Nat.divisorCountTable_isBigOWith` (`Asymptotics.IsBigOWith`). The running-time
function is an explicit parameter (the source not fixing a unique algorithm), and both theorems
carry the cost-bound hypothesis `DivisorCountTable.CostBoundedBy time` that restricts `time` to the
divisor-count algorithm's operation count.
-/

@[expose] public section

open Asymptotics Filter

namespace Nat

/-- Exercise 5.4.3, asymptotic reading: a divisor-count table algorithm whose operation count is
`time` and which meets the source's cost bound `DivisorCountTable.CostBoundedBy time` runs in time
`O(n · len(n))` in mathlib's `=O[atTop]` sense, i.e. the source's big-`O` claim, with `len(n)` the
bit length `Nat.size n`. The cost-bounded hypothesis is essential: it is what selects the source's
divisor-count algorithm rather than an arbitrary operation count. This is the asymptotic counterpart
of the explicit-constant certificate `divisorCountTable_isBigOWith`. -/
theorem divisorCountTable_isBigO (time : ℕ → ℕ) (h : DivisorCountTable.CostBoundedBy time) :
    Asymptotics.IsBigO atTop (fun n : ℕ ↦ (time n : ℝ))
      (fun n : ℕ ↦ ((n * Nat.size n : ℕ) : ℝ)) :=
  sorry

/-- Exercise 5.4.3, explicit-constant certificate: for an operation count `time` that meets the
source's cost bound `DivisorCountTable.CostBoundedBy time`, there is a positive real constant `C`
with `time n ≤ C · (n · len(n))` eventually, i.e. `time =O[atTop] (fun n ↦ n · len(n))` with the
constant `C` made explicit. This is the usable numeric form of the source's `O(n · len(n))` bound,
again conditioned on the cost bound that picks out the divisor-count algorithm. -/
theorem divisorCountTable_isBigOWith (time : ℕ → ℕ) (h : DivisorCountTable.CostBoundedBy time) :
    ∃ C : ℝ, 0 < C ∧
      Asymptotics.IsBigOWith C atTop (fun n : ℕ ↦ (time n : ℝ))
        (fun n : ℕ ↦ ((n * Nat.size n : ℕ) : ℝ)) :=
  sorry

end Nat

end
