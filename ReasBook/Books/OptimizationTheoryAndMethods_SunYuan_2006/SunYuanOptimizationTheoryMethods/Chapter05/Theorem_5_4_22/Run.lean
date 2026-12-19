/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter05.BFGSMethod
import Mathlib.LinearAlgebra.Matrix.PosDef

noncomputable section

section Chapter05Theorem5422Run

variable {n : ℕ}

namespace GeneralQuasiNewtonMethod

/-- A quasi-Newton run is a full-step BFGS method on `D` when it is a BFGS run in the sense of
`IsBFGSMethod`, every iterate stays in `D`, every inverse-Hessian matrix `A.matrix k` is
positive definite, and each generated step is the full inverse-BFGS step
`x (k + 1) = x k - A.matrix k * g k`. -/
structure IsFullStepBFGSOn
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (D : Set (EuclideanSpace ℝ (Fin n)))
    (A : GeneralQuasiNewtonMethod f) : Prop where
  isBFGS : IsBFGSMethod A
  iterates_mem : ∀ k : ℕ, A k ∈ D
  matrices_posDef : ∀ k : ℕ, (A.matrix k).PosDef
  full_step (k : ℕ) (_ : A.ε < ‖A.g k‖) :
    A (k + 1) = A k - (A.matrix k).toEuclideanLin (A.g k)

namespace IsFullStepBFGSOn

/-- Every nonterminal full-step BFGS stage keeps the iterate in `D`, keeps the inverse-Hessian
matrix positive definite, uses the full inverse-BFGS step, has positive curvature, and satisfies
the inverse-BFGS update formula. -/
theorem stepSpec
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {D : Set (EuclideanSpace ℝ (Fin n))}
    {A : GeneralQuasiNewtonMethod f}
    (hA : A.IsFullStepBFGSOn D) {k : ℕ} (hNotStopped : A.ε < ‖A.g k‖) :
    A k ∈ D ∧
      (A.matrix k).PosDef ∧
      A (k + 1) = A k - (A.matrix k).toEuclideanLin (A.g k) ∧
      0 < dotProduct (A (k + 1) - A k) (A.g (k + 1) - A.g k) ∧
      A.matrix (k + 1) =
        bfgsInverseUpdate (A.matrix k) (A (k + 1) - A k) (A.g (k + 1) - A.g k) := by
  rcases hA.isBFGS.stepSpec hNotStopped with ⟨hcurv, hupdate⟩
  exact ⟨hA.iterates_mem k, hA.matrices_posDef k, hA.full_step k hNotStopped, hcurv, hupdate⟩

@[simp] theorem epsilon_eq_zero
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {D : Set (EuclideanSpace ℝ (Fin n))}
    {A : GeneralQuasiNewtonMethod f}
    (hA : A.IsFullStepBFGSOn D) :
    A.ε = 0 :=
  hA.isBFGS.epsilon_eq_zero

end IsFullStepBFGSOn
end GeneralQuasiNewtonMethod

end Chapter05Theorem5422Run
