/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter01.Definition_1_2_3
import SunYuanOptimizationTheoryMethods.Chapter13.Algorithm_13_2_1
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Matrix.Normed

noncomputable section

open scoped Matrix.Norms.Frobenius

section

variable {n me mi : ℕ}

namespace LinearTrustRegionMethod

/-- The source assumption `(13.2.10)` on Algorithm 13.2.1, formalized here as a uniform
Frobenius-norm bound on the Hessian approximations `(B_k)` recorded by `method`. -/
def HasSourceAssumption13210
    (method : LinearTrustRegionMethod n me mi) : Prop :=
  ∃ hessianBound : ℝ,
    0 ≤ hessianBound ∧
      ∀ k : ℕ, ‖method.hessianApproximation k‖ ≤ hessianBound

/-- Unfolding `HasSourceAssumption13210 method` gives the existence of one common nonnegative
Frobenius-norm bound for all Hessian approximations `method.hessianApproximation k`. -/
theorem hasSourceAssumption13210_iff
    (method : LinearTrustRegionMethod n me mi) :
    HasSourceAssumption13210 method ↔
      ∃ hessianBound : ℝ,
        0 ≤ hessianBound ∧
          ∀ k : ℕ, ‖method.hessianApproximation k‖ ≤ hessianBound :=
  Iff.rfl

/-- The source Step-2 subproblem at each active stage uses the actual objective gradient
`g(x_k) = ∇ f(x_k)` rather than an arbitrary model linear term. -/
def HasSourceStepTwoSubproblems
    (method : LinearTrustRegionMethod n me mi) : Prop :=
  ∀ k : ℕ, method.active k →
    (method.stageSubproblem k).modelGradient =
      _root_.gradient method.problem.objective (method.iterate k)

/-- Unfolding `HasSourceStepTwoSubproblems method` says that every active Step-2 subproblem uses
the canonical objective gradient at the current iterate. -/
theorem hasSourceStepTwoSubproblems_iff
    (method : LinearTrustRegionMethod n me mi) :
    HasSourceStepTwoSubproblems method ↔
      ∀ k : ℕ, method.active k →
        (method.stageSubproblem k).modelGradient =
          _root_.gradient method.problem.objective (method.iterate k) :=
  Iff.rfl

end LinearTrustRegionMethod

end
