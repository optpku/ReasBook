/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import ReasLib.Optimization.Optimality.LinearEquality

-- Declarations for this item will be appended below by the statement pipeline.

open Matrix
open scoped Gradient

noncomputable section

/-
Theorem 1.4.14 lives in smooth equality-constrained optimization.

Relevant owner declarations sampled before refinement:
* `IsLocalMinOn.hasFDerivWithinAt_eq_zero`
* `mem_posTangentConeAt_of_segment_subset`
* `LinearMap.orthogonal_ker`
* `DifferentiableAt.hasGradientAt`
* `Matrix.toEuclideanLin_conjTranspose_eq_adjoint`

Best owner abstraction:
* the linear constraint map `L : E →ₗ[ℝ] F`

Primitive data:
* `f`, `L`, `b`, `xStar`
* pointwise differentiability of `f` at `xStar`
* feasibility `L xStar = b`
* local minimality of `f` on the affine level set

Derived API:
* the canonical range statement `∇ f xStar ∈ L.adjoint.range`
* the matrix-source bridge witness `λStar` with `∇ f xStar = Aᵀ.toEuclideanLin λStar`

Source/core/bridge triage:
* source-facing: existence of a Lagrange multiplier for the linear equality constraint in the
  textbook transpose form
* core/canonical: a real finite-dimensional inner-product-space map `L` together with
  `LinearMap.orthogonal_ker`
* bridge/view: `Matrix.toEuclideanLin_conjTranspose_eq_adjoint`

The proof only uses differentiability at the minimizing point, so the refined API exposes
`DifferentiableAt ℝ f xStar` instead of a stronger global differentiability assumption. In
finite-dimensional real inner-product spaces the adjoint-range identity
`L.kerᗮ = L.adjoint.range` makes the usual surjectivity hypothesis for the constraint map
redundant, so the refined theorem omits that binder.
-/

section

variable {E F : Type*}
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- If `xStar` is a local minimizer of a function on the linear level set `{x | L x = b}` and `f`
is differentiable at `xStar`, then the gradient at `xStar` belongs to the adjoint range of the
constraint map. -/
-- Proof sketch: every vector `h ∈ ker L` and its negative remain feasible along a
-- whole segment through `xStar`, so local minimality forces `Df(xStar) h = 0`. Hence
-- `∇ f xStar` is orthogonal to `ker L`, and `LinearMap.orthogonal_ker` rewrites
-- this orthogonality condition as membership in the adjoint range.
theorem gradient_mem_adjoint_range_of_isLocalMinOn_linearLevelSet
    (f : E → ℝ) (L : E →ₗ[ℝ] F) (b : F)
    {xStar : E} (hf : DifferentiableAt ℝ f xStar) (hxStar : L xStar = b)
    (hmin : IsLocalMinOn f {x | L x = b} xStar) :
    ∇ f xStar ∈ L.adjoint.range := by
  exact IsLocalMinOn.gradient_mem_adjoint_range f L b hf hxStar hmin

end

/- Theorem 1.4.14: if `xStar` is a local minimizer of a function `f : ℝⁿ → ℝ`
on the linear level set `{x | A.toEuclideanLin x = b}` and `f` is differentiable at `xStar`,
then there is a multiplier `λStar ∈ ℝᵐ` such that
`∇ f xStar = Aᵀ.toEuclideanLin λStar`. -/

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap01/Theorem_1_4_14.lean
Theorem 1.4.14 gives a Lagrange multiplier for a smooth linear equality constraint in the
textbook transpose form. -/
#check (_root_.IsLocalMinOn.exists_lagrange_multiplier_transpose :
  ∀ {m n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) {xStar : EuclideanSpace ℝ (Fin n)},
    DifferentiableAt ℝ f xStar → A.toEuclideanLin xStar = b →
    IsLocalMinOn f {x | A.toEuclideanLin x = b} xStar →
    ∃ lamStar : EuclideanSpace ℝ (Fin m), ∇ f xStar = Aᵀ.toEuclideanLin lamStar)
