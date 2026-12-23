/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter05.Theorem_5_4_15

noncomputable section

section Chapter05Theorem5415Iteration

variable {n : ℕ}

private abbrev Point (n : ℕ) := EuclideanSpace ℝ (Fin n)

private abbrev MatrixN (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

namespace DFPSmallStartConvergence

instance instNonemptyRun
    {D : Set (Point n)} {f : Point n → ℝ}
    {xStar x0 : Point n} {B0 : MatrixN n}
    [h : DFPSmallStartConvergence D f xStar x0 B0] :
    Nonempty {A : DFPHessianIteration D f // A.x0 = x0 ∧ A.B0 = B0} := by
  rcases h.exists_run with ⟨A, hx0, hB0, _⟩
  exact ⟨⟨A, hx0, hB0⟩⟩
end DFPSmallStartConvergence

end Chapter05Theorem5415Iteration
