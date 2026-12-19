/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Incoming.OptimizationTheoryAndMethods_SunYuan_2006.Compat
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Data.Real.Sign
import Mathlib.LinearAlgebra.Eigenspace.Basic
import SunYuanOptimizationTheoryMethods.Chapter01.Definition_1_4_3
import ReasLib.Analysis.Calculus.Gradient.Hessian.Curvature
import ReasLib.Optimization.LineSearch.DescentDirection
import ReasLib.Optimization.LineSearch.DescentPair

universe u

/- OptimizationTheoryAndMethods_SunYuan_2006:Chap03/Definition_3_5_1.lean
Chapter03 Definition 3.5.1 (1): an indefinite point is a point where the Hessian
has a negative quadratic direction. This keeps the source-facing owner at the quadratic-form
level used by the textbook, while spectral hypotheses remain available through bridge lemmas
below.
-/
#check (_root_.IsIndefinitePoint :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E],
    (E → ℝ) → E → Prop)

/- Chapter03 Definition 3.5.1 (2): a negative curvature direction at an indefinite point
is a direction `d` with `hessianQuadraticAt f x d < 0`.
-/
#check (_root_.IsNegativeCurvatureDirectionAt :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E],
    (E → ℝ) → E → E → Prop)

/- Chapter03 Definition 3.5.1 (3): a descent pair at `x` is given either by the
indefinite-point inequalities or by the non-indefinite-point inequalities in the source.
-/
#check (_root_.IsDescentPairAt :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E],
    (E → ℝ) → E → E → E → Prop)

/- Chapter03 Definition 3.5.1 (4): in the positive-semidefinite branch of the source
example, if `∇ f x ≠ 0`, then `s = -gradient f x` and `d = 0` form a descent pair.
-/
#check (_root_.isDescentPairAt_neg_gradient_zero_of_hessian_psd :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E],
    ∀ (f : E → ℝ) (x : E),
      HasPositiveSemidefiniteHessianAt f x → gradient f x ≠ 0 →
      IsDescentPairAt f x (-gradient f x) 0)

/- Chapter03 Definition 3.5.1 (5): in the negative-curvature branch of the source
example, if `u` is an eigenvector for a negative eigenvalue of the Hessian at `x` and
`inner ℝ u (gradient f x) ≠ 0`, then `s = -gradient f x` and
`d = -(Real.sign (inner ℝ u (gradient f x))) • u` form a descent pair.
-/
#check (_root_.isDescentPairAt_of_negative_eigenvector_nonorthogonal :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E],
    ∀ (f : E → ℝ) (x u : E) (μ : ℝ),
      μ < 0 → hessianAt f x u = μ • u → inner ℝ u (gradient f x) ≠ 0 →
      IsDescentPairAt f x (-gradient f x) ((-(Real.sign (inner ℝ u (gradient f x)))) • u))

/- Chapter03 Definition 3.5.1 (6): in the orthogonal subcase of the negative-curvature
branch, if `u` is a nonzero eigenvector for a negative eigenvalue of the Hessian at `x`
and `inner ℝ u (gradient f x) = 0`, then both `d = u` and `d = -u` with
`s = -gradient f x` form descent pairs.
-/
#check (_root_.isDescentPairAt_of_negative_eigenvector_orthogonal :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E],
    ∀ (f : E → ℝ) (x u : E) (μ : ℝ),
      μ < 0 → hessianAt f x u = μ • u → u ≠ 0 → inner ℝ u (gradient f x) = 0 →
      IsDescentPairAt f x (-gradient f x) u ∧
        IsDescentPairAt f x (-gradient f x) (-u))

/- Chapter03 Definition 3.5.1 (7): there is no descent pair at `x` exactly when
`gradient f x = 0` and the Hessian at `x` is positive semidefinite. This equivalence is only
valid at genuine Hessian points, so differentiability of `gradient f` at `x` is an explicit
hypothesis rather than being left implicit in `fderiv`.
-/
#check (_root_.not_exists_descentPairAt_iff :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E],
    ∀ (f : E → ℝ) (x : E),
      DifferentiableAt ℝ (gradient f) x →
      ((¬ ∃ s d : E, IsDescentPairAt f x s d) ↔
        gradient f x = 0 ∧ HasPositiveSemidefiniteHessianAt f x))
