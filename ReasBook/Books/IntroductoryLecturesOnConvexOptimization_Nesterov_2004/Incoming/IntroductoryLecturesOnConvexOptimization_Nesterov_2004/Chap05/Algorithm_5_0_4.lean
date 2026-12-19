/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap01.Algorithm_1_7_1
import ReasLib.Optimization.Algorithms.Newton.System

open scoped Gradient

noncomputable section

universe u

/- Algorithm 5.0.4 lies in the finite-dimensional full-Newton domain for unconstrained
minimization.

Sampled owner-style declarations:
* `NewtonSystem.AdmissiblePoint`, the canonical Hessian-nondegeneracy owner for `∇ f`;
* `NewtonSystem.step`, the full Newton update owner for the stationarity equation `∇ f = 0`;
* `NewtonSystem.step_def`, the intrinsic inverse-Hessian correction formula;
* `NewtonSystem.Method`, the recursive full-Newton orbit owner.

Best owner abstraction:
* source-facing: the optimization specialization `NewtonSystem.Method (∇ f) x0`;
* core/canonical: `NewtonSystem.AdmissiblePoint (∇ f)` and `NewtonSystem.step (∇ f)`;
* bridge/view: `NewtonSystem.step_def`, `NewtonSystem.Method.zero_eq`,
  `NewtonSystem.Method.succ_eq`, and
  `NewtonSystem.Method.jacobian_nondegenerate`.

Primitive data:
* an objective `f : E → ℝ`;
* an initial point `x0 : E`.

Derived API:
* the admissible Newton domain `NewtonSystem.AdmissiblePoint (∇ f)`;
* the inverse-Hessian Newton update `NewtonSystem.step (∇ f)`;
* the recursive method owner `NewtonSystem.Method (∇ f) x0`;
* its initial-value, recursion, and Hessian-nondegeneracy projections.

The typed checks apply the shared Newton system API to the gradient and record the
general update and trajectory laws used in this specialization. -/

section

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable (f : E → ℝ) (x0 : E)

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap05/Algorithm_5_0_4.lean
Algorithm 5.0.4 describes the full Newton method for unconstrained minimization as Newton's
method for the stationarity equation `∇ f = 0`. -/
#check (_root_.NewtonSystem.Method (∇ f) x0 : Type u)

/- The underlying admissible domain consists of points where the Hessian of `f` is
nonsingular. -/
#check (_root_.NewtonSystem.AdmissiblePoint (∇ f) : Type u)

end

/- The Newton update is the full inverse-Hessian correction for the stationarity equation
`∇ f = 0`. -/
#check (_root_.NewtonSystem.step : ∀ {E : Type u} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] (F : E → E),
    NewtonSystem.AdmissiblePoint F → E)

/- Expanding the Newton update gives the intrinsic inverse-Hessian formula for one Newton
step in the gradient specialization. -/
#check (_root_.NewtonSystem.step_def : ∀ {E : Type u} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] (F : E → E) (x : NewtonSystem.AdmissiblePoint F),
    NewtonSystem.step F x =
      (x : E) - (((fderiv ℝ F (x : E)).toContinuousLinearEquivOfDetNeZero x.property).symm
        (F x)))

/- Every Newton method for `∇ f = 0` starts from its prescribed initial point. -/
#check (_root_.NewtonSystem.Method.zero_eq : ∀ {E : Type u} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] {F : E → E} {x0 : E}
  (method : NewtonSystem.Method F x0), method.iterates 0 = x0)

/- Each iterate of the method is the Newton update of the previous one. -/
#check (_root_.NewtonSystem.Method.succ_eq : ∀ {E : Type u} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] {F : E → E} {x0 : E}
  (method : NewtonSystem.Method F x0) (k : ℕ),
    method.iterates (k + 1) = NewtonSystem.step F (method.x k))

/- The Hessian remains nondegenerate along the Newton trajectory. -/
#check (_root_.NewtonSystem.Method.jacobian_nondegenerate : ∀ {E : Type u} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] {F : E → E} {x0 : E}
  (method : NewtonSystem.Method F x0) (k : ℕ),
    (fderiv ℝ F (method.iterates k)).det ≠ 0)

end
