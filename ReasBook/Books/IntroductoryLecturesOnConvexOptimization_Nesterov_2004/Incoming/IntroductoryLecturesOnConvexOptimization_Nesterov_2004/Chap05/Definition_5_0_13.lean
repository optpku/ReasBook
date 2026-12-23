/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Definition_5_1_1
import ReasLib.Analysis.Convex.DikinEllipsoid

open scoped Gradient HessianLocalNorm DikinEllipsoidNotation

universe u

export ConvexAnalysis (openDikinEllipsoid mem_openDikinEllipsoid_iff
  mem_openDikinEllipsoid_iff_hessian_quadratic_lt_sq mem_dikinEllipsoid_iff
  mem_dikinEllipsoid_iff_hessian_quadratic_le_sq)

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap05/Definition_5_0_13.lean
Definition 5.0.13 describes the closed and open Dikin ellipsoids of the objective `f` at `x`
with radius `r`. The textbook notations `W[f; x](r)` and `W⁰[f; x](r)` use the weak and strict
Hessian local-norm bounds on the displacement, respectively. The membership laws also give the
square-root Hessian quadratic form and the corresponding squared bounds. -/
#check (@_root_.ConvexAnalysis.dikinEllipsoid :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E],
    (E → ℝ) → E → ℝ → Set E)

#check (@_root_.ConvexAnalysis.openDikinEllipsoid :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E],
    (E → ℝ) → E → ℝ → Set E)

#check (@_root_.ConvexAnalysis.mem_openDikinEllipsoid_iff :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (f : E → ℝ) (x y : E) (r : ℝ),
    y ∈ W⁰[f; x](r) ↔ ‖y - x‖[f; x] < r)

#check (@_root_.ConvexAnalysis.mem_openDikinEllipsoid_iff_sqrt_hessian :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (f : E → ℝ) (x y : E) (r : ℝ),
    y ∈ W⁰[f; x](r) ↔ Real.sqrt (inner ℝ (y - x) (hessian f x (y - x))) < r)

#check (@_root_.ConvexAnalysis.mem_openDikinEllipsoid_iff_hessian_quadratic_lt_sq :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (f : E → ℝ) (x y : E) {r : ℝ},
    0 ≤ inner ℝ (y - x) (hessian f x (y - x)) → 0 ≤ r →
      (y ∈ W⁰[f; x](r) ↔ inner ℝ (y - x) (hessian f x (y - x)) < r ^ (2 : ℕ)))

#check (@_root_.ConvexAnalysis.mem_dikinEllipsoid_iff :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (f : E → ℝ) (x y : E) (r : ℝ),
    y ∈ W[f; x](r) ↔ ‖y - x‖[f; x] ≤ r)

#check (@_root_.ConvexAnalysis.mem_dikinEllipsoid_iff_sqrt_hessian :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (f : E → ℝ) (x y : E) (r : ℝ),
    y ∈ W[f; x](r) ↔ Real.sqrt (inner ℝ (y - x) (hessian f x (y - x))) ≤ r)

#check (@_root_.ConvexAnalysis.mem_dikinEllipsoid_iff_hessian_quadratic_le_sq :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (f : E → ℝ) (x y : E) {r : ℝ},
    0 ≤ r → (y ∈ W[f; x](r) ↔ inner ℝ (y - x) (hessian f x (y - x)) ≤ r ^ (2 : ℕ)))
