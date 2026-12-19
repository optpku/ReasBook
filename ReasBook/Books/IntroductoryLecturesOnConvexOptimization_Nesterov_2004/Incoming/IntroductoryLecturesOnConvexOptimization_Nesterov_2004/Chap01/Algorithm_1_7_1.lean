/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import ReasLib.Optimization.Algorithms.Newton.System

universe u

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap01/Algorithm_1_7_1.lean
Algorithm 1.7.1 describes Newton trajectories for the system `F(x) = 0` with a
nonsingular Jacobian at every iterate.
-/
#check (_root_.NewtonSystem.Method : ∀ {E : Type u} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E], (E → E) → E → Type u)

section MethodLaws

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

#check (_root_.NewtonSystem.Method.ofPoints :
  ∀ {F : E → E} {x0 : E} (x : ℕ → NewtonSystem.AdmissiblePoint F),
    (x 0 : E) = x0 →
    (∀ k : ℕ, (x (k + 1) : E) = NewtonSystem.step F (x k)) →
    NewtonSystem.Method F x0)

#check (_root_.NewtonSystem.Method.x_zero : ∀ {F : E → E} {x0 : E}
  (method : NewtonSystem.Method F x0), (method.x 0 : E) = x0)

#check (_root_.NewtonSystem.Method.step_eq : ∀ {F : E → E} {x0 : E}
  (method : NewtonSystem.Method F x0) (k : ℕ),
    (method.x (k + 1) : E) = NewtonSystem.step F (method.x k))

#check (_root_.NewtonSystem.Method.jacobian_nondegenerate : ∀ {F : E → E} {x0 : E}
  (method : NewtonSystem.Method F x0) (k : ℕ),
    (fderiv ℝ F (method.iterates k)).det ≠ 0)

#check (_root_.NewtonSystem.Method.ofPoints_iterates : ∀ {F : E → E} {x0 : E}
  (x : ℕ → NewtonSystem.AdmissiblePoint F) (x_zero : (x 0 : E) = x0)
  (step_eq : ∀ k : ℕ, (x (k + 1) : E) = NewtonSystem.step F (x k)) (k : ℕ),
    (NewtonSystem.Method.ofPoints x x_zero step_eq).iterates k = (x k : E))

#check (_root_.NewtonSystem.Method.ofPoints_x : ∀ {F : E → E} {x0 : E}
  (x : ℕ → NewtonSystem.AdmissiblePoint F) (x_zero : (x 0 : E) = x0)
  (step_eq : ∀ k : ℕ, (x (k + 1) : E) = NewtonSystem.step F (x k)) (k : ℕ),
    (NewtonSystem.Method.ofPoints x x_zero step_eq).x k = x k)

end MethodLaws

#check (_root_.NewtonSystem.step : ∀ {E : Type u} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] (F : E → E), NewtonSystem.AdmissiblePoint F → E)

#check (_root_.NewtonSystem.orbit : ∀ {E : Type u} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] (F : E → E), NewtonSystem.AdmissiblePoint F →
    NewtonSystem.StepPreservesAdmissibility F → ℕ → E)

#check (_root_.NewtonSystem.step_scalar_def : ∀ (φ : ℝ → ℝ) (t : ℝ) (hφ' : deriv φ t ≠ 0),
  NewtonSystem.step φ ⟨t, fderiv_det_ne_zero_of_deriv_ne_zero hφ'⟩ = t - φ t / deriv φ t)

namespace NewtonSystem.Method

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A Newton method can be used as its underlying trajectory of iterates. -/
instance instSourceCoeFun {F : E → E} {x0 : E} :
    CoeFun (NewtonSystem.Method F x0) (fun _ ↦ ℕ → E) where
  coe method := method.iterates

end NewtonSystem.Method

/-
Algorithm 1.7.1 (optimization specialization): after adding an inner product so that gradients are
available, Newton's update for unconstrained minimization is the system Newton step applied to the
stationarity equation `∇ f(x) = 0`.
-/
