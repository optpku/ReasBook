/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Incoming.OptimizationTheoryAndMethods_SunYuan_2006.Compat
import SunYuanOptimizationTheoryMethods.Chapter05.Definition_5_1_extra_1
import ReasLib.Optimization.QuasiNewton.LeastChange

/-
The least-change predicates compare an arbitrary real-valued change objective over all matrices
satisfying the same quasi-Newton secant equation. The companion results express feasibility and
the comparison inequality in both the linear-map and matrix-vector models, linked by
`Matrix.toEuclideanLin`. The predicates require no matrix norm.
-/

/- OptimizationTheoryAndMethods_SunYuan_2006:Chap05/Definition_5_1_extra_6.lean
Chapter05 Definition 5.1-extra-6 (1): the least-change secant property for an
inverse-Hessian update `Hk1` from `Hk` with Euclidean secant data `y s` and change objective
`δ` means that `Hk1` satisfies the inverse-form quasi-Newton equation and minimizes
`δ (H - Hk)` among all matrices `H` satisfying the same secant equation. -/
#check (@_root_.QuasiNewton.IsLeastChangeInverseUpdate :
  ∀ {n : ℕ},
    (δ : Matrix (Fin n) (Fin n) ℝ → ℝ) →
    (Hk Hk1 : Matrix (Fin n) (Fin n) ℝ) → (y s : EuclideanSpace ℝ (Fin n)) → Prop)

#check (@_root_.QuasiNewton.IsLeastChangeInverseUpdate.secantEquation :
  ∀ {n : ℕ} {δ : Matrix (Fin n) (Fin n) ℝ → ℝ}
    {Hk Hk1 : Matrix (Fin n) (Fin n) ℝ} {y s : EuclideanSpace ℝ (Fin n)}
    (_ : _root_.QuasiNewton.IsLeastChangeInverseUpdate δ Hk Hk1 y s),
    satisfiesQuasiNewtonEquation Hk1.toEuclideanLin y s)

#check (@_root_.QuasiNewton.IsLeastChangeInverseUpdate.secantEquation_apply :
  ∀ {n : ℕ} {δ : Matrix (Fin n) (Fin n) ℝ → ℝ}
    {Hk Hk1 : Matrix (Fin n) (Fin n) ℝ} {y s : EuclideanSpace ℝ (Fin n)}
    (_ : _root_.QuasiNewton.IsLeastChangeInverseUpdate δ Hk Hk1 y s),
    Hk1.mulVec y.ofLp = s.ofLp)

#check (@_root_.QuasiNewton.IsLeastChangeInverseUpdate.le_changeMeasure :
  ∀ {n : ℕ} {δ : Matrix (Fin n) (Fin n) ℝ → ℝ}
    {Hk Hk1 : Matrix (Fin n) (Fin n) ℝ} {y s : EuclideanSpace ℝ (Fin n)}
    (_ : _root_.QuasiNewton.IsLeastChangeInverseUpdate δ Hk Hk1 y s) (H : Matrix (Fin n) (Fin n) ℝ)
    (_ : satisfiesQuasiNewtonEquation H.toEuclideanLin y s),
    δ (Hk1 - Hk) ≤ δ (H - Hk))

#check (@_root_.QuasiNewton.IsLeastChangeInverseUpdate.le_changeMeasure_apply :
  ∀ {n : ℕ} {δ : Matrix (Fin n) (Fin n) ℝ → ℝ}
    {Hk Hk1 : Matrix (Fin n) (Fin n) ℝ} {y s : EuclideanSpace ℝ (Fin n)}
    (_ : _root_.QuasiNewton.IsLeastChangeInverseUpdate δ Hk Hk1 y s) (H : Matrix (Fin n) (Fin n) ℝ)
    (_ : H.mulVec y.ofLp = s.ofLp),
    δ (Hk1 - Hk) ≤ δ (H - Hk))

/- Chapter05 Definition 5.1-extra-6 (2): the least-change secant property for a Hessian update
`Bk1` from `Bk` with Euclidean secant data `s y` and change objective `δ` means that `Bk1`
satisfies the Hessian-form quasi-Newton equation and minimizes `δ (B - Bk)` among all matrices
`B` satisfying that same secant equation. -/
#check (@_root_.QuasiNewton.IsLeastChangeHessianUpdate :
  ∀ {n : ℕ},
    (δ : Matrix (Fin n) (Fin n) ℝ → ℝ) →
    (Bk Bk1 : Matrix (Fin n) (Fin n) ℝ) → (s y : EuclideanSpace ℝ (Fin n)) → Prop)

#check (@_root_.QuasiNewton.IsLeastChangeHessianUpdate.secantEquation :
  ∀ {n : ℕ} {δ : Matrix (Fin n) (Fin n) ℝ → ℝ}
    {Bk Bk1 : Matrix (Fin n) (Fin n) ℝ} {s y : EuclideanSpace ℝ (Fin n)}
    (_ : _root_.QuasiNewton.IsLeastChangeHessianUpdate δ Bk Bk1 s y),
    satisfiesQuasiNewtonEquationHessianForm Bk1.toEuclideanLin s y)

#check (@_root_.QuasiNewton.IsLeastChangeHessianUpdate.secantEquation_apply :
  ∀ {n : ℕ} {δ : Matrix (Fin n) (Fin n) ℝ → ℝ}
    {Bk Bk1 : Matrix (Fin n) (Fin n) ℝ} {s y : EuclideanSpace ℝ (Fin n)}
    (_ : _root_.QuasiNewton.IsLeastChangeHessianUpdate δ Bk Bk1 s y),
    Bk1.mulVec s.ofLp = y.ofLp)

#check (@_root_.QuasiNewton.IsLeastChangeHessianUpdate.le_changeMeasure :
  ∀ {n : ℕ} {δ : Matrix (Fin n) (Fin n) ℝ → ℝ}
    {Bk Bk1 : Matrix (Fin n) (Fin n) ℝ} {s y : EuclideanSpace ℝ (Fin n)}
    (_ : _root_.QuasiNewton.IsLeastChangeHessianUpdate δ Bk Bk1 s y) (B : Matrix (Fin n) (Fin n) ℝ)
    (_ : satisfiesQuasiNewtonEquationHessianForm B.toEuclideanLin s y),
    δ (Bk1 - Bk) ≤ δ (B - Bk))

#check (@_root_.QuasiNewton.IsLeastChangeHessianUpdate.le_changeMeasure_apply :
  ∀ {n : ℕ} {δ : Matrix (Fin n) (Fin n) ℝ → ℝ}
    {Bk Bk1 : Matrix (Fin n) (Fin n) ℝ} {s y : EuclideanSpace ℝ (Fin n)}
    (_ : _root_.QuasiNewton.IsLeastChangeHessianUpdate δ Bk Bk1 s y) (B : Matrix (Fin n) (Fin n) ℝ)
    (_ : B.mulVec s.ofLp = y.ofLp),
    δ (Bk1 - Bk) ≤ δ (B - Bk))
