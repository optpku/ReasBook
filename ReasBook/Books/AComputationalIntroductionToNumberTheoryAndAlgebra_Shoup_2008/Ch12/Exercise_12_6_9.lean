/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch12.Exercise_12_6_8
public import Mathlib.Analysis.Asymptotics.Defs

/-!
The preceding exercise uses O(len(p)^3) expected bit operations. The displayed
bound in §12.5.1 adds h len(h) len(p)^2, where h is the exponent of 2 in p-1.
The source comments that its original method may still be faster in practice for small h.
-/
@[expose] public section
namespace ANTLocal.Ch12.SquareRootCosts
open Filter Asymptotics

def alternativeBudget (len : ℕ) : ℕ := len ^ 3

def generalBudget (len h : ℕ) : ℕ := len ^ 3 + h * (max 1 h.size) * len ^ 2

/-- Compare the displayed bounds in the source's regime h = ⌊len/2⌋. -/
theorem alternative_smaller_budget :
    (fun len : ℕ => (alternativeBudget len : ℝ)) =o[atTop]
      (fun len : ℕ => (generalBudget len (len / 2) : ℝ)) := by sorry

end ANTLocal.Ch12.SquareRootCosts
