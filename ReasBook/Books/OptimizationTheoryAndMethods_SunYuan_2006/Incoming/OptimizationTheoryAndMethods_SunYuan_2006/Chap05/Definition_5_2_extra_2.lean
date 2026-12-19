/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Incoming.OptimizationTheoryAndMethods_SunYuan_2006.Compat
import SunYuanOptimizationTheoryMethods.Chapter05.Definition_5_1_extra_1
import ReasLib.Optimization.QuasiNewton.Huang

/- OptimizationTheoryAndMethods_SunYuan_2006:Chap05/Definition_5_2_extra_2.lean
Every Huang inverse-Hessian update sends the secant vector y to the scaled step ρ • s. -/
#check (_root_.QuasiNewton.Huang.IsUpdate.satisfiesQuasiNewtonEquation :
  ∀ {n : ℕ} {H Hnext : Matrix (Fin n) (Fin n) ℝ} {s y : EuclideanSpace ℝ (Fin n)} {ρ : ℝ}
      (_ : QuasiNewton.Huang.IsUpdate H Hnext s y ρ),
    _root_.satisfiesQuasiNewtonEquation Hnext.toEuclideanLin y (ρ • s))

/- The generalized equation is the ordinary secant equation at the scaled target.
The coordinate equation uses the same scaling under WithLp.ofLp. -/
section

variable {n : ℕ} (Hnext : Matrix (Fin n) (Fin n) ℝ)
    (y s : EuclideanSpace ℝ (Fin n)) (ρ : ℝ)

#check (_root_.satisfiesQuasiNewtonEquation_toEuclideanLin_iff
    (H := Hnext) (y := y) (s := ρ • s) :
  satisfiesQuasiNewtonEquation Hnext.toEuclideanLin y (ρ • s) ↔
    Hnext.mulVec y.ofLp = ρ • s.ofLp)

end

/- The u and v vectors use the same auxiliary formula with independent coefficient pairs. -/
#check (_root_.QuasiNewton.Huang.aux :
  ∀ {n : ℕ}, ℝ → ℝ → Matrix (Fin n) (Fin n) ℝ →
    EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))

#check (_root_.QuasiNewton.Huang.update :
  ∀ {n : ℕ}, Matrix (Fin n) (Fin n) ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →
    ℝ → ℝ → ℝ → ℝ → Matrix (Fin n) (Fin n) ℝ)

#check (_root_.QuasiNewton.Huang.IsUpdate :
  ∀ {n : ℕ}, Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ →
    EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → Prop)

#check (_root_.QuasiNewton.Huang.aux_eq :
  ∀ {n : ℕ} (a b : ℝ) (H : Matrix (Fin n) (Fin n) ℝ)
      (s y : EuclideanSpace ℝ (Fin n)),
    QuasiNewton.Huang.aux a b H s y = a • s + b • H.transpose.toEuclideanLin y)

#check (_root_.QuasiNewton.Huang.update_eq :
  ∀ {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ) (s y : EuclideanSpace ℝ (Fin n))
      (a11 a12 a21 a22 : ℝ),
    QuasiNewton.Huang.update H s y a11 a12 a21 a22 =
        H + Matrix.vecMulVec s.ofLp (QuasiNewton.Huang.aux a11 a12 H s y).ofLp +
          Matrix.vecMulVec (H.toEuclideanLin y).ofLp (QuasiNewton.Huang.aux a21 a22 H s y).ofLp)

#check (_root_.QuasiNewton.Huang.isUpdate_iff :
  ∀ {n : ℕ} (H Hnext : Matrix (Fin n) (Fin n) ℝ)
      (s y : EuclideanSpace ℝ (Fin n)) (ρ : ℝ),
    QuasiNewton.Huang.IsUpdate H Hnext s y ρ ↔
        ∃ a11 a12 a21 a22,
          Hnext = QuasiNewton.Huang.update H s y a11 a12 a21 a22 ∧
            dotProduct (QuasiNewton.Huang.aux a11 a12 H s y).ofLp y.ofLp = ρ ∧
            dotProduct (QuasiNewton.Huang.aux a21 a22 H s y).ofLp y.ofLp = -1)

#check (_root_.QuasiNewton.Huang.isUpdate_update :
  ∀ {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ)
      (s y : EuclideanSpace ℝ (Fin n)) (a11 a12 a21 a22 ρ : ℝ)
      (_ : dotProduct (QuasiNewton.Huang.aux a11 a12 H s y).ofLp y.ofLp = ρ)
      (_ : dotProduct (QuasiNewton.Huang.aux a21 a22 H s y).ofLp y.ofLp = -1),
    QuasiNewton.Huang.IsUpdate H (QuasiNewton.Huang.update H s y a11 a12 a21 a22) s y ρ)

#check (_root_.QuasiNewton.Huang.update_mulVec_expand :
  ∀ {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ)
      (s y : EuclideanSpace ℝ (Fin n)) (a11 a12 a21 a22 : ℝ),
    (QuasiNewton.Huang.update H s y a11 a12 a21 a22).mulVec y.ofLp =
        H.mulVec y.ofLp +
          dotProduct (QuasiNewton.Huang.aux a11 a12 H s y).ofLp y.ofLp • s.ofLp +
          dotProduct (QuasiNewton.Huang.aux a21 a22 H s y).ofLp y.ofLp • H.mulVec y.ofLp)

#check (_root_.QuasiNewton.Huang.update_mulVec :
  ∀ {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ)
      (s y : EuclideanSpace ℝ (Fin n)) (a11 a12 a21 a22 ρ : ℝ)
      (_ : dotProduct (QuasiNewton.Huang.aux a11 a12 H s y).ofLp y.ofLp = ρ)
      (_ : dotProduct (QuasiNewton.Huang.aux a21 a22 H s y).ofLp y.ofLp = -1),
    (QuasiNewton.Huang.update H s y a11 a12 a21 a22).mulVec y.ofLp = (ρ • s).ofLp)

#check (_root_.QuasiNewton.Huang.update_satisfiesQuasiNewtonEquation :
  ∀ {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ)
      (s y : EuclideanSpace ℝ (Fin n)) (a11 a12 a21 a22 ρ : ℝ)
      (_ : dotProduct (QuasiNewton.Huang.aux a11 a12 H s y).ofLp y.ofLp = ρ)
      (_ : dotProduct (QuasiNewton.Huang.aux a21 a22 H s y).ofLp y.ofLp = -1),
    satisfiesQuasiNewtonEquation (QuasiNewton.Huang.update H s y a11 a12 a21 a22).toEuclideanLin y (ρ • s))

#check (_root_.QuasiNewton.Huang.IsUpdate.mulVec :
  ∀ {n : ℕ} {H Hnext : Matrix (Fin n) (Fin n) ℝ} {s y : EuclideanSpace ℝ (Fin n)} {ρ : ℝ}
      (_ : QuasiNewton.Huang.IsUpdate H Hnext s y ρ),
    Hnext.mulVec y.ofLp = (ρ • s).ofLp)

#check (_root_.QuasiNewton.Huang.update_eq_of_isSymm :
  ∀ {n : ℕ} {H : Matrix (Fin n) (Fin n) ℝ} (_ : Matrix.IsSymm H)
      (s y : EuclideanSpace ℝ (Fin n)) (a11 a12 a21 a22 : ℝ),
    QuasiNewton.Huang.update H s y a11 a12 a21 a22 =
        H + Matrix.vecMulVec s.ofLp (a11 • s + a12 • H.toEuclideanLin y).ofLp +
          Matrix.vecMulVec (H.toEuclideanLin y).ofLp (a21 • s + a22 • H.toEuclideanLin y).ofLp)
