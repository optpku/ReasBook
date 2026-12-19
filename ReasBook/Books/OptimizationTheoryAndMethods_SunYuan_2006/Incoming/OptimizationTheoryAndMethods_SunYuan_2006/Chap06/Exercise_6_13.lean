/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Incoming.OptimizationTheoryAndMethods_SunYuan_2006.Compat
import SunYuanOptimizationTheoryMethods.Chapter05.Definition_5_1_extra_1
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Matrix.Basic
import ReasLib.Optimization.QuasiNewton.Secant

-- Semantic recall: Chapter 5 already uses the inverse-form generalized quasi-Newton surface
-- `Hnext.mulVec y = ρ • s`. This item derives the same relation from the Chapter 6 collinear
-- scaling formula on the local concrete `EuclideanSpace`/matrix layer.

/- Rearranging the collinear scaling identity `s = w / (1 + hᵀ w)` gives
`w = (1 + hᵀ w) • s` whenever the denominator is nonzero. -/
#check (@_root_.QuasiNewton.eq_smul_of_collinearScaling :
  ∀ {n : ℕ} (h s w : EuclideanSpace ℝ (Fin n)),
    1 + dotProduct h.ofLp w.ofLp ≠ 0 →
    s = (1 + dotProduct h.ofLp w.ofLp)⁻¹ • w →
    w = (1 + dotProduct h.ofLp w.ofLp) • s)

/- OptimizationTheoryAndMethods_SunYuan_2006:Chap06/Exercise_6_13.lean
Chapter06 Exercise 6.13: if the collinear scaling formula
`s = w / (1 + hᵀ w)` is applied to a quasi-Newton image `w = Hnext.mulVec y`, then `Hnext`
satisfies the canonical generalized quasi-Newton equation with right-hand side
`(1 + hᵀ w) • s`. -/
#check (@_root_.QuasiNewton.secant_of_collinearScaling :
  ∀ {n : ℕ} (Hnext : Matrix (Fin n) (Fin n) ℝ) (h y s w : EuclideanSpace ℝ (Fin n)),
    w.ofLp = Hnext.mulVec y.ofLp →
    1 + dotProduct h.ofLp w.ofLp ≠ 0 →
    s = (1 + dotProduct h.ofLp w.ofLp)⁻¹ • w →
    satisfiesQuasiNewtonEquation Hnext.toEuclideanLin y ((1 + dotProduct h.ofLp w.ofLp) • s))

/- The same collinear-scaling argument expressed through the canonical operator view
`Hnext.toEuclideanLin y = (1 + hᵀ w) • s`. -/
#check (@_root_.QuasiNewton.secant_of_collinearScaling :
  ∀ {n : ℕ} (Hnext : Matrix (Fin n) (Fin n) ℝ) (h y s w : EuclideanSpace ℝ (Fin n)),
    w.ofLp = Hnext.mulVec y.ofLp →
    1 + dotProduct h.ofLp w.ofLp ≠ 0 →
    s = (1 + dotProduct h.ofLp w.ofLp)⁻¹ • w →
    Hnext.toEuclideanLin y = (1 + dotProduct h.ofLp w.ofLp) • s)

/- The canonical Chapter 5 bridge turns the operator-valued secant equation above into the
concrete matrix identity `Hnext.mulVec y = (1 + hᵀ w) • s`. -/
#check (@_root_.QuasiNewton.mulVec_eq_smul_of_collinearScaling :
  ∀ {n : ℕ} (Hnext : Matrix (Fin n) (Fin n) ℝ) (h y s w : EuclideanSpace ℝ (Fin n)),
    w.ofLp = Hnext.mulVec y.ofLp →
    1 + dotProduct h.ofLp w.ofLp ≠ 0 →
    s = (1 + dotProduct h.ofLp w.ofLp)⁻¹ • w →
    Hnext.mulVec y.ofLp = ((1 + dotProduct h.ofLp w.ofLp) • s).ofLp)
