/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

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

/- OptimizationTheoryAndMethods_SunYuan_2006:Chap05/Definition_5_1_extra_1.lean
Chapter05 Definition 5.1-extra-1 (1). For an endomorphism `H`, the inverse-Hessian equation is
`H y = s`.
-/
#check (@_root_.satisfiesQuasiNewtonEquation :
  ∀ {𝕜 : Type*} [Semiring 𝕜] {E : Type*} [AddCommMonoid E] [Module 𝕜 E],
    (H : E →ₗ[𝕜] E) → (y s : E) → Prop)

/- Chapter05 Definition 5.1-extra-1 (2). For an endomorphism `B`, the Hessian-approximation
equation is `B s = y`. -/
#check (@_root_.satisfiesQuasiNewtonEquationHessianForm :
  ∀ {𝕜 : Type*} [Semiring 𝕜] {E : Type*} [AddCommMonoid E] [Module 𝕜 E],
    (B : E →ₗ[𝕜] E) → (s y : E) → Prop)

#check (@_root_.QuasiNewton.hessianSecant_of_mul_eq_one :
  ∀ {𝕜 : Type*} [Semiring 𝕜] {E : Type*} [AddCommMonoid E] [Module 𝕜 E]
    {H B : E →ₗ[𝕜] E}, B * H = 1 → ∀ {y s : E},
    satisfiesQuasiNewtonEquation H y s → satisfiesQuasiNewtonEquationHessianForm B s y)

#check (@_root_.satisfiesQuasiNewtonEquation_of_mul_eq_one :
  ∀ {𝕜 : Type*} [Semiring 𝕜] {E : Type*} [AddCommMonoid E] [Module 𝕜 E]
    {H B : E →ₗ[𝕜] E}, H * B = 1 → ∀ {s y : E},
    satisfiesQuasiNewtonEquationHessianForm B s y → satisfiesQuasiNewtonEquation H y s)

/- Chapter05 Definition 5.1-extra-1 (3). The curvature condition for secant data `s y` is
`0 < ⟪s, y⟫_ℝ`. -/
#check (@_root_.satisfiesCurvatureCondition :
  ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E],
    (s y : E) → Prop)

#check (@_root_.QuasiNewton.curvature_iff_inner_apply_pos :
  ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {B : E →ₗ[ℝ] E} {s y : E}, satisfiesQuasiNewtonEquationHessianForm B s y →
    (satisfiesCurvatureCondition s y ↔ 0 < ⟪s, B s⟫_ℝ))

#check (@_root_.satisfiesQuasiNewtonEquation_toEuclideanLin_iff :
  ∀ {n : ℕ} {H : Matrix (Fin n) (Fin n) ℝ} {y s : EuclideanSpace ℝ (Fin n)},
    satisfiesQuasiNewtonEquation H.toEuclideanLin y s ↔ H.mulVec y.ofLp = s.ofLp)

#check (@_root_.satisfiesQuasiNewtonEquationHessianForm_toEuclideanLin_iff :
  ∀ {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ} {s y : EuclideanSpace ℝ (Fin n)},
    satisfiesQuasiNewtonEquationHessianForm B.toEuclideanLin s y ↔ B.mulVec s.ofLp = y.ofLp)

#check (@_root_.satisfiesCurvatureCondition_iff_dotProduct_pos :
  ∀ {n : ℕ} {s y : EuclideanSpace ℝ (Fin n)},
    satisfiesCurvatureCondition s y ↔ 0 < dotProduct s y)

#check (@_root_.QuasiNewton.curvature_iff_dotProduct_mulVec_pos :
  ∀ {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ} {s y : EuclideanSpace ℝ (Fin n)},
    satisfiesQuasiNewtonEquationHessianForm B.toEuclideanLin s y →
    (satisfiesCurvatureCondition s y ↔ 0 < dotProduct s (B.mulVec s)))
