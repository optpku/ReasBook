/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.RandomPrime
@[expose] public section
namespace ANT.Ch10
open ANTLocal.Primality ANTLocal.RandomPrime
/-- Trial division by2 is exactly MR's even-input precheck; larger s only removes
composite acceptances and leaves prime acceptance equal to1. -/
theorem trial_division_never_increases_error (m n k s : ℕ)
    (hm : 2 ≤ m) (hn : 1 < n) (hk : 1 ≤ k) (hs : 1 < s) :
    (∀ witnesses, mrsVerdict n k 2 witnesses = mrVerdict n k witnesses) ∧
    mrsAcceptance n k s ≤ acceptance n k ∧
    (n.Prime → mrsAcceptance n k s = 1) ∧
    mrsGamma m k s ≤ gamma m k := by sorry
end ANT.Ch10
