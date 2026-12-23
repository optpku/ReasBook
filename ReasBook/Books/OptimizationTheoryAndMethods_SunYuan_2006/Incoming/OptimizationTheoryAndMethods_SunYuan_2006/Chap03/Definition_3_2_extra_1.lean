/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import ReasLib.Optimization.Algorithms.Newton.MatrixStep

open scoped Gradient

-- Domain sampling:
-- * `HasFDerivAt (∇ f)` together with `Matrix.toEuclideanCLM` is the Chapter 3 canonical owner
--   for Hessian matrix data at a point.
-- * `NewtonMethod.linearSystem` and `IsNewtonMethodSequence.newtonEq` record Newton steps by
--   the linear system `(G k).mulVec (s k) = -g k` together with explicit invertibility.
-- * `Matrix.PosDef.isUnit` is the bridge from the source positivity hypothesis to the
--   invertibility needed by the theorems connecting the inverse-Hessian bridge to the Newton
--   linear system.
-- Source/core/bridge triage:
-- * source-facing: the quadratic model, Newton direction, and Newton update at one iterate.
-- * core/canonical: the direct Hessian condition `∀ x, HasFDerivAt (∇ f) ... x` and the
--   Newton linear system.
-- * bridge/view: the inverse-Hessian formulas; invertibility remains on theorems that prove
--   those formulas satisfy the Newton-system owner.

/- OptimizationTheoryAndMethods_SunYuan_2006:Chap03/Definition_3_2_extra_1.lean
Chapter03 Definition 3.2-extra-1 (1): if `G` represents the Hessian of `f`,
the quadratic model at the current iterate `x_k` is
`q^(k) (s) = f(x_k) + (∇ f x_k)ᵀ s + (1 / 2) sᵀ (G x_k) s`.
-/
#check (_root_.Newton.matrixQuadraticModel :
  ∀ {n : ℕ} (_ : EuclideanSpace ℝ (Fin n) → ℝ) (_ : EuclideanSpace ℝ (Fin n))
    (_ : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ) (_ : EuclideanSpace ℝ (Fin n)),
    ℝ)

/- Evaluating the Newton quadratic model at the zero step returns `f(x_k)`. -/
#check (_root_.Newton.matrixQuadraticModel_zero :
  ∀ {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (xk : EuclideanSpace ℝ (Fin n))
    (G : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ),
    Newton.matrixQuadraticModel f xk G 0 = f xk)

/- Chapter03 Definition 3.2-extra-1 (2): a vector `s` is a Newton direction at `x_k` when
`G x_k` is invertible and `s` solves the Newton linear system. -/
#check (_root_.Newton.IsMatrixDirectionAt :
  ∀ {n : ℕ} (_ : EuclideanSpace ℝ (Fin n) → ℝ) (_ : EuclideanSpace ℝ (Fin n))
    (_ : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ) (_ : EuclideanSpace ℝ (Fin n)),
    Prop)

/- Unfolding formula for `IsNewtonDirectionAt`. -/
#check (_root_.Newton.isMatrixDirectionAt_iff :
  ∀ {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (xk : EuclideanSpace ℝ (Fin n))
    (G : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ) (s : EuclideanSpace ℝ (Fin n)),
    Newton.IsMatrixDirectionAt f xk G s ↔
      IsUnit (G xk) ∧ (G xk).mulVec s.ofLp = -(∇ f xk).ofLp)

/- The inverse-form Newton direction is the negative inverse-Hessian applied to the gradient. -/
#check (_root_.Newton.matrixDirection :
  ∀ {n : ℕ} (_ : EuclideanSpace ℝ (Fin n) → ℝ) (_ : EuclideanSpace ℝ (Fin n))
    (_ : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ),
    EuclideanSpace ℝ (Fin n))

/- Unfolding `newtonDirection` gives the inverse-Hessian Newton formula. -/
#check (_root_.Newton.matrixDirection_eq_neg_inv_apply :
  ∀ {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (xk : EuclideanSpace ℝ (Fin n))
    (G : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ),
    Newton.matrixDirection f xk G =
      -(Matrix.toEuclideanLin ((G xk)⁻¹) (∇ f xk)))

/- Helper for Chapter03 Definition 3.2-extra-1: converting the Newton direction back to
coordinates gives the textbook vector formula `-G_k⁻¹ g_k`. -/
#check (_root_.Newton.ofLp_matrixDirection :
  ∀ {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (xk : EuclideanSpace ℝ (Fin n))
    (G : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ) (_ : IsUnit (G xk)),
    (Newton.matrixDirection f xk G).ofLp =
      -((G xk)⁻¹).mulVec (∇ f xk).ofLp)

/- The inverse-form Newton direction solves the Newton linear system. -/
#check (_root_.Newton.matrixDirection_mulVec :
  ∀ {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (xk : EuclideanSpace ℝ (Fin n))
    (G : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ) (_ : IsUnit (G xk)),
    (G xk).mulVec (Newton.matrixDirection f xk G).ofLp = -(∇ f xk).ofLp)

/- The inverse-form Newton direction is a Newton direction in the linear-system sense. -/
#check (_root_.Newton.matrixDirection_isMatrixDirectionAt :
  ∀ {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (xk : EuclideanSpace ℝ (Fin n))
    (G : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ) (_ : IsUnit (G xk)),
    Newton.IsMatrixDirectionAt f xk G (Newton.matrixDirection f xk G))

/- Helper for Chapter03 Definition 3.2-extra-1: an invertible Hessian matrix makes the Newton
linear system have the unique solution given by the inverse-Hessian formula. -/
#check (_root_.Newton.isMatrixDirectionAt_iff_eq_matrixDirection :
  ∀ {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (xk : EuclideanSpace ℝ (Fin n))
    (G : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (_ : IsUnit (G xk)) (s : EuclideanSpace ℝ (Fin n)),
    Newton.IsMatrixDirectionAt f xk G s ↔ s = Newton.matrixDirection f xk G)

/- Helper for Chapter03 Definition 3.2-extra-1: the Newton quadratic model equals its value at
the Newton direction plus the curvature term in the displacement from that direction. -/
#check (_root_.Newton.matrixQuadraticModel_eq_at_direction_add_curvature :
  ∀ {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (xk : EuclideanSpace ℝ (Fin n))
    (G : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (_ : (G xk).PosDef) (s : EuclideanSpace ℝ (Fin n)),
    Newton.matrixQuadraticModel f xk G s =
      Newton.matrixQuadraticModel f xk G (Newton.matrixDirection f xk G) +
        (1 / 2 : ℝ) * inner ℝ (s - Newton.matrixDirection f xk G)
          (Matrix.toEuclideanLin (G xk) (s - Newton.matrixDirection f xk G)))

/- Under positive definiteness, minimizing the Newton quadratic model is equivalent to solving
the Newton linear system. -/
#check (_root_.Newton.isMinOn_matrixQuadraticModel_iff_isMatrixDirectionAt :
  ∀ {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (xk : EuclideanSpace ℝ (Fin n))
    (G : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (_ : (G xk).PosDef)
    (s : EuclideanSpace ℝ (Fin n)),
    IsMinOn (Newton.matrixQuadraticModel f xk G) Set.univ s ↔
      Newton.IsMatrixDirectionAt f xk G s)

/- Under the source positivity hypothesis on `G x_k`, minimizing the Newton quadratic
model yields exactly the Newton direction. -/
#check (_root_.Newton.isMinOn_matrixQuadraticModel_iff_eq_matrixDirection :
  ∀ {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (xk : EuclideanSpace ℝ (Fin n))
    (G : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (_ : (G xk).PosDef)
    (s : EuclideanSpace ℝ (Fin n)),
    IsMinOn (Newton.matrixQuadraticModel f xk G) Set.univ s ↔
      s = Newton.matrixDirection f xk G)

/- Chapter03 Definition 3.2-extra-1 (3): Newton's formula is
`x_(k + 1) = x_k + s_k = x_k - (G x_k)⁻¹ (∇ f x_k)`. -/
#check (_root_.Newton.matrixUpdate :
  ∀ {n : ℕ} (_ : EuclideanSpace ℝ (Fin n) → ℝ) (_ : EuclideanSpace ℝ (Fin n))
    (_ : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ),
    EuclideanSpace ℝ (Fin n))

/- The Newton update is the current iterate plus the Newton direction. -/
#check (_root_.Newton.matrixUpdate_eq_add_direction :
  ∀ {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (xk : EuclideanSpace ℝ (Fin n))
    (G : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ),
    Newton.matrixUpdate f xk G = xk + Newton.matrixDirection f xk G)

/- The Newton update can be written directly with the inverse Hessian and gradient. -/
#check (_root_.Newton.matrixUpdate_eq_sub_inv_apply :
  ∀ {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (xk : EuclideanSpace ℝ (Fin n))
    (G : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ),
    Newton.matrixUpdate f xk G =
      xk - Matrix.toEuclideanLin ((G xk)⁻¹) (∇ f xk))

/- Chapter03 Definition 3.2-extra-1 (4): if `G x_k` is positive definite and
`∇ f x_k ≠ 0`, then the Newton direction is a descent direction, i.e.
`⟪∇ f x_k, s_k⟫ < 0`. -/
#check (_root_.Newton.matrixDirection_inner_gradient_neg :
  ∀ {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (xk : EuclideanSpace ℝ (Fin n))
    (G : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (_ : (G xk).PosDef) (_ : ∇ f xk ≠ 0),
    inner ℝ (∇ f xk) (Newton.matrixDirection f xk G) < 0)

/-
Chapter03 Definition 3.2-extra-1 (5): in the remainder of the source, the first derivative
is denoted by `g(x) = ∇ f(x)`, represented in Lean by `∇ f x`, and a matrix field
`G` stands for the Hessian data through the direct condition
`∀ x, HasFDerivAt (∇ f) ((Matrix.toEuclideanCLM : Matrix (Fin n) (Fin n) ℝ ≃⋆ₐ[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) (G x)) x`.
-/
#check (_root_.Newton.IsHessianMatrixAt :
  ∀ {n : ℕ} (_ : EuclideanSpace ℝ (Fin n) → ℝ) (_ : EuclideanSpace ℝ (Fin n))
    (_ : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ), Prop)
