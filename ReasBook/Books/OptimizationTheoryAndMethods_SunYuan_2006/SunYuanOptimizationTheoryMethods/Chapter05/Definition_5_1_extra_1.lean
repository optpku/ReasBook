/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Recall
import ReasLib.Optimization.QuasiNewton.Secant

open scoped InnerProductSpace

/-
Domain sampling for this item:
- primary domain: quasi-Newton secant equations and curvature pairings;
- sampled canonical declarations in this domain:
  `LinearMap.congr_fun`,
  endomorphism composition on `E →ₗ[𝕜] E`,
  `Matrix.toEuclideanLin`,
  `Matrix.toLpLin_apply`,
  `PiLp.inner_apply`;
- best owner abstraction: the secant equation lives on a module endomorphism `E →ₗ[𝕜] E`,
  while the curvature pairing and Euclidean matrix bridges live on the real inner-product
  specialization;
- primitive data here: the inverse-form secant equation, the Hessian-form secant equation, and
  the curvature pairing itself;
- derived API here: inverse-conversion lemmas and Euclidean matrix-model bridge lemmas.

This file therefore makes the public Chapter 5 secant/curvature owners operator-valued and keeps
the Euclidean matrix model only as a thin bridge.
-/

section

variable {𝕜 : Type*} [Semiring 𝕜]
variable {E : Type*} [AddCommMonoid E] [Module 𝕜 E]

recall _root_.satisfiesQuasiNewtonEquation (H : E →ₗ[𝕜] E) (y s : E) : Prop := H y = s

recall _root_.satisfiesQuasiNewtonEquationHessianForm (B : E →ₗ[𝕜] E) (s y : E) : Prop := B s = y

/-- A left inverse for `H` converts the inverse-Hessian form of the quasi-Newton equation into
its Hessian-form expression. -/
theorem satisfiesQuasiNewtonEquationHessianForm_of_mul_eq_one
    {H B : E →ₗ[𝕜] E} (hBH : B * H = 1) {y s : E}
    (hQN : satisfiesQuasiNewtonEquation H y s) :
    satisfiesQuasiNewtonEquationHessianForm B s y := by
  rw [satisfiesQuasiNewtonEquationHessianForm, ← hQN]
  simpa using LinearMap.congr_fun hBH y

#check @_root_.satisfiesQuasiNewtonEquation_of_mul_eq_one

end

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

#check @_root_.satisfiesCurvatureCondition

/-- Under the Hessian-form quasi-Newton equation, the curvature pairing `⟪s, y⟫_ℝ` is the
quadratic form value `⟪s, B s⟫_ℝ`. -/
theorem satisfiesCurvatureCondition_iff_inner_apply_pos
    {B : E →ₗ[ℝ] E} {s y : E}
    (hQN : satisfiesQuasiNewtonEquationHessianForm B s y) :
    satisfiesCurvatureCondition s y ↔ 0 < ⟪s, B s⟫_ℝ := by
  rw [satisfiesQuasiNewtonEquationHessianForm] at hQN
  rw [satisfiesCurvatureCondition, ← hQN]

end

section

variable {n : ℕ}

local notation "Point" => EuclideanSpace ℝ (Fin n)
local notation "MatrixN" => Matrix (Fin n) (Fin n) ℝ

#check @_root_.satisfiesQuasiNewtonEquation_toEuclideanLin_iff

#check @_root_.satisfiesQuasiNewtonEquationHessianForm_toEuclideanLin_iff

#check @_root_.satisfiesCurvatureCondition_iff_dotProduct_pos

/-- Under the Hessian-form quasi-Newton equation on the Chapter 5 Euclidean matrix model, the
curvature pairing `dotProduct s y` is the quadratic form value `dotProduct s (B.mulVec s)`. -/
theorem satisfiesCurvatureCondition_iff_dotProduct_mulVec_pos
    {B : MatrixN} {s y : Point}
    (hQN : satisfiesQuasiNewtonEquationHessianForm B.toEuclideanLin s y) :
    satisfiesCurvatureCondition s y ↔ 0 < dotProduct s (B.mulVec s) := by
  rw [satisfiesCurvatureCondition_iff_dotProduct_pos]
  have hmul : B.mulVec s = y :=
    satisfiesQuasiNewtonEquationHessianForm_toEuclideanLin_iff.mp hQN
  simp [hmul]


end
