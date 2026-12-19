/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Incoming.OptimizationTheoryAndMethods_SunYuan_2006.Compat
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Order.Filter.Extr
import ReasLib.Analysis.Calculus.LeastSquares

open scoped BigOperators

/- The parameter space and the residual space are real Euclidean spaces, with
`EuclideanSpace.equiv` giving the coordinate functions. -/

/- OptimizationTheoryAndMethods_SunYuan_2006:Chap07/Definition_7_1_extra_1.lean
Chapter07 Definition 7.1-extra-1 (1): for a residual map `r : ℝ^n → ℝ^m`, the nonlinear
least-squares objective is `x ↦ (1 / 2) * r(x)ᵀ r(x)`. -/
#check (_root_.nonlinearLeastSquaresObjective :
  ∀ {n m : ℕ}, (EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) →
    EuclideanSpace ℝ (Fin n) → ℝ)

#check (_root_.nonlinearLeastSquaresObjective_eq_half_sum :
  ∀ {n m : ℕ} (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)),
    nonlinearLeastSquaresObjective r x =
      (1 / 2 : ℝ) * ∑ i : Fin m, (EuclideanSpace.equiv (Fin m) ℝ (r x) i) ^ (2 : ℕ))

#check (_root_.nonlinearLeastSquaresObjective_eq_half_norm_sq :
  ∀ {n m : ℕ} (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)),
    nonlinearLeastSquaresObjective r x = ((1 : ℝ) / 2) * ‖r x‖ ^ (2 : ℕ))

#check (_root_.nonlinearLeastSquaresObjective_isMinOn_univ_of_residual_eq_zero :
  ∀ {n m : ℕ} (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (xStar : EuclideanSpace ℝ (Fin n)), r xStar = 0 →
    IsMinOn (nonlinearLeastSquaresObjective r) Set.univ xStar)

#check (_root_.ContDiff.nonlinearLeastSquaresObjective :
  ∀ {n m : ℕ} {k : WithTop ℕ∞} {r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)},
    ContDiff ℝ k r → ContDiff ℝ k (nonlinearLeastSquaresObjective r))

/- Chapter07 Definition 7.1-extra-1 (2): the associated nonlinear equation system is
`r_i(x) = 0` for every residual coordinate `i`. -/
#check (_root_.solvesResidualSystem :
  ∀ {n m : ℕ}, (EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) →
    EuclideanSpace ℝ (Fin n) → Prop)

#check (_root_.solvesResidualSystem_iff_residualCoords_eq_zero :
  ∀ {n m : ℕ} (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)),
    solvesResidualSystem r x ↔ EuclideanSpace.equiv (Fin m) ℝ (r x) = 0)

#check (_root_.solvesResidualSystem_iff_residual_eq_zero :
  ∀ {n m : ℕ} (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)), solvesResidualSystem r x ↔ r x = 0)

/- Chapter07 Definition 7.1-extra-1 (3): in the data-fitting model with samples
`(t i, y i)`, the residual coordinates are `φ (t_i) x - y_i`. -/
#check (_root_.fittingResidual :
  ∀ {n m : ℕ}, (ℝ → EuclideanSpace ℝ (Fin n) → ℝ) → (Fin m → ℝ) → (Fin m → ℝ) →
    EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))

#check (_root_.fittingResidual_apply :
  ∀ {n m : ℕ} (φ : ℝ → EuclideanSpace ℝ (Fin n) → ℝ) (t y : Fin m → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin m),
    EuclideanSpace.equiv (Fin m) ℝ (fittingResidual φ t y x) i = φ (t i) x - y i)
