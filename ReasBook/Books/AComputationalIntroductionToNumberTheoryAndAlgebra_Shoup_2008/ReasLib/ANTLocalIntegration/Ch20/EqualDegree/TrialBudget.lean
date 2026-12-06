/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.Theorem_20_1_1
import Mathlib.Tactic.Linarith

@[expose] public section
namespace ANTLocal.Ch20.EDFMachine

/-- The dense trial charges its uniform coefficient draws along with modular
squaring, the normalized GCD, and the exact quotient. -/
theorem trialBudget_le (d k L : ℕ) (hd : 0 < d) (hk : 0 < k) (hL : 0 < L) :
    (L-1)*k*(4*d*d+d) + IPTCost.denseGcdCount (d+1) + (d+1) + 2*d*(d+1) + d ≤
      64*k*L*d^2 := by
  have sq : d ≤ d^2 := by
    simpa only [one_mul,pow_two] using Nat.mul_le_mul_right d (show 1≤d by omega)
  have sqpos : 1 ≤ d^2 := (show 1≤d by omega).trans sq
  have traceOne : 4*d*d+d ≤ 5*d^2 := by nlinarith only [sq]
  have trace : (L-1)*k*(4*d*d+d) ≤ 5*(k*L*d^2) := by
    refine (Nat.mul_le_mul (Nat.mul_le_mul_right k (Nat.sub_le L 1)) traceOne).trans_eq ?_
    ring
  have overhead : IPTCost.denseGcdCount (d+1) + (d+1) + 2*d*(d+1) + d ≤ 42*d^2 := by
    unfold IPTCost.denseGcdCount
    nlinarith only [sq,sqpos]
  have scaled : d^2 ≤ k*L*d^2 := by
    simpa only [one_mul] using Nat.mul_le_mul_right (d^2) (show 1≤k*L from Nat.mul_pos hk hL)
  have enough : 0 ≤ k*L*d^2 := Nat.zero_le _
  nlinarith only [trace,overhead,scaled,enough]

end ANTLocal.Ch20.EDFMachine
end
