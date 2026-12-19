/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Incoming.OptimizationTheoryAndMethods_SunYuan_2006.Compat
import SunYuanOptimizationTheoryMethods.Chapter05.Definition_5_1_extra_4
import Mathlib
import ReasLib.Optimization.Broyden.Symmetrized
import ReasLib.Optimization.Broyden.Specializations

variable {n : ℕ}

/- The general PSB matrix and its Powell specialization are already defined.
The checks below also identify the SR1, DFP and BFGS specializations with their
canonical Hessian updates. -/
#check (_root_.symmetrizedBroydenLimit :
  Matrix (Fin n) (Fin n) ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →
    EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)

/- OptimizationTheoryAndMethods_SunYuan_2006:Chap05/Definition_5_1_extra_5.lean
Chapter05 Definition 5.1-extra-5 (1): the general PSB update is the previously introduced
owner `symmetrizedBroydenLimit`, and it satisfies the source formula
`B + (dotProduct c s)⁻¹ •
    (Matrix.vecMulVec (sr1Residual B s y) c + Matrix.vecMulVec c (sr1Residual B s y)) -
  (dotProduct (sr1Residual B s y) s / (dotProduct c s) ^ (2 : ℕ)) • Matrix.vecMulVec c c`. -/
#check (_root_.Broyden.symmetrizedLimit_eq_formula :
  ∀ (B : Matrix (Fin n) (Fin n) ℝ) (s y c : EuclideanSpace ℝ (Fin n)),
    _root_.symmetrizedBroydenLimit B s y c =
      B + (dotProduct c s)⁻¹ •
          (Matrix.vecMulVec (_root_.SR1.residual B s y) c + Matrix.vecMulVec c (_root_.SR1.residual B s y)) -
        (dotProduct (_root_.SR1.residual B s y) s / (dotProduct c s) ^ (2 : ℕ)) •
          Matrix.vecMulVec c c)

/- Companion to Chapter05 Definition 5.1-extra-5 (2): setting
`c = sr1Residual B s y` in the general PSB class recovers the SR1 specialization
formula `(5.1.54)`, namely the existing owners `sr1Residual` and
`sr1DualBFormUpdate`. -/
#check (_root_.Broyden.symmetrizedLimit_eq_sr1 :
  ∀ (B : Matrix (Fin n) (Fin n) ℝ) (s y : EuclideanSpace ℝ (Fin n)),
    _root_.symmetrizedBroydenLimit B s y (_root_.SR1.residual B s y) = _root_.SR1.hessianUpdate B s y)

/- Companion to Chapter05 Definition 5.1-extra-5 (3): in the symmetric quasi-Newton
setting, setting `c = y` in the general PSB class recovers the DFP specialization,
namely the existing canonical owner `dfpDualHessianUpdate`. -/
#check (_root_.Broyden.symmetrizedLimit_eq_dfp :
  ∀ (B : Matrix (Fin n) (Fin n) ℝ) (s y : EuclideanSpace ℝ (Fin n)) (_hB : Matrix.IsSymm B),
    _root_.symmetrizedBroydenLimit B s y y = _root_.DFP.update B s y)

/- Helper for Chapter05 Definition 5.1-extra-5: on the nonnegative square-root branch,
the BFGS affine PSB choice has denominator `√((dotProduct y s) / (dotProduct s (B.mulVec s))) *
dotProduct s (B.mulVec s)`. -/
#check (_root_.Broyden.bfgsChoice_dotProduct_eq :
  ∀ (B : Matrix (Fin n) (Fin n) ℝ) (s y : EuclideanSpace ℝ (Fin n))
    (_hRatio : 0 ≤ dotProduct y s / dotProduct s (B.mulVec s))
    (_hBs : dotProduct s (B.mulVec s) ≠ 0),
    let w : ℝ := Real.sqrt (dotProduct y s / dotProduct s (B.mulVec s))
    let c : EuclideanSpace ℝ (Fin n) := (1 / (w + 1)) • y + (w / (w + 1)) • B.toEuclideanLin s
    dotProduct c s = w * dotProduct s (B.mulVec s))

/- Helper for Chapter05 Definition 5.1-extra-5: for the totalized square-root expression
`w = √((dotProduct y s) / (dotProduct s (B.mulVec s)))` and the associated affine combination
`c`, the PSB denominator `dotProduct c s` is nonzero whenever `dotProduct y s` is nonzero. This
is an algebraic Lean helper, not the source-faithful positive-curvature BFGS domain statement. -/
#check (_root_.Broyden.bfgsChoice_dotProduct_ne_zero :
  ∀ (B : Matrix (Fin n) (Fin n) ℝ) (s y : EuclideanSpace ℝ (Fin n))
    (_hys : dotProduct y s ≠ 0),
    let w : ℝ := Real.sqrt (dotProduct y s / dotProduct s (B.mulVec s))
    let c : EuclideanSpace ℝ (Fin n) := (1 / (w + 1)) • y + (w / (w + 1)) • B.toEuclideanLin s
    dotProduct c s ≠ 0)

/- If the Chapter 5 BFGS square-root parameter is formed from positive curvature pairings,
then the algebraic BFGS-specialization denominator is nonzero. -/
#check (_root_.Broyden.bfgsChoice_dotProduct_ne_zero_of_pos :
  ∀ (B : Matrix (Fin n) (Fin n) ℝ) (s y : EuclideanSpace ℝ (Fin n))
    (_hys : 0 < dotProduct y s) (_hBs : 0 < dotProduct s (B.mulVec s)),
    let w : ℝ := Real.sqrt (dotProduct y s / dotProduct s (B.mulVec s))
    let c : EuclideanSpace ℝ (Fin n) := (1 / (w + 1)) • y + (w / (w + 1)) • B.toEuclideanLin s
    dotProduct c s ≠ 0)

/- Companion to Chapter05 Definition 5.1-extra-5 (4): in the symmetric quasi-Newton
setting and on the algebraic square-root domain
`0 ≤ (dotProduct y s) / (dotProduct s (B.mulVec s))`, choosing
`w = √((dotProduct y s) / (dotProduct s (B.mulVec s)))` and
`c = (1 / (w + 1)) • y + (w / (w + 1)) • B.mulVec s` in the general PSB class
recovers the existing BFGS Hessian-update owner `(5.1.46)`. -/
#check (_root_.Broyden.symmetrizedLimit_eq_bfgs :
  ∀ (B : Matrix (Fin n) (Fin n) ℝ) (s y : EuclideanSpace ℝ (Fin n))
    (_hB : Matrix.IsSymm B)
    (_hRatio : 0 ≤ dotProduct y s / dotProduct s (B.mulVec s))
    (_hys : dotProduct y s ≠ 0) (_hBs : dotProduct s (B.mulVec s) ≠ 0),
    let w : ℝ := Real.sqrt (dotProduct y s / dotProduct s (B.mulVec s))
    let c : EuclideanSpace ℝ (Fin n) := (1 / (w + 1)) • y + (w / (w + 1)) • B.toEuclideanLin s
    _root_.symmetrizedBroydenLimit B s y c = _root_.BFGS.update B s y)

/- In the symmetric quasi-Newton setting, if the Chapter 5 BFGS square-root parameter is
formed from positive curvature pairings `0 < dotProduct y s` and
`0 < dotProduct s (B.mulVec s)`, then the corresponding PSB specialization recovers the
existing BFGS Hessian-update owner `(5.1.46)`. -/
#check (_root_.Broyden.symmetrizedLimit_eq_bfgs_of_pos :
  ∀ (B : Matrix (Fin n) (Fin n) ℝ) (s y : EuclideanSpace ℝ (Fin n))
    (_hB : Matrix.IsSymm B)
    (_hys : 0 < dotProduct y s) (_hBs : 0 < dotProduct s (B.mulVec s)),
    let w : ℝ := Real.sqrt (dotProduct y s / dotProduct s (B.mulVec s))
    let c : EuclideanSpace ℝ (Fin n) := (1 / (w + 1)) • y + (w / (w + 1)) • B.toEuclideanLin s
    _root_.symmetrizedBroydenLimit B s y c = _root_.BFGS.update B s y)

/- Companion to Chapter05 Definition 5.1-extra-5 (5): setting `c = s` in the general PSB
class gives the PSB specialization formula `(5.1.63)`, namely the existing owner
`powellSymmetricBroydenUpdate`. -/
#check (_root_.Broyden.powellUpdate_eq_formula :
  ∀ (B : Matrix (Fin n) (Fin n) ℝ) (s y : EuclideanSpace ℝ (Fin n)),
    _root_.powellSymmetricBroydenUpdate B s y =
      B + (dotProduct s s)⁻¹ •
          (Matrix.vecMulVec (_root_.SR1.residual B s y) s + Matrix.vecMulVec s (_root_.SR1.residual B s y)) -
        (dotProduct (_root_.SR1.residual B s y) s / (dotProduct s s) ^ (2 : ℕ)) •
          Matrix.vecMulVec s s)

/- Companion to Chapter05 Definition 5.1-extra-5 (6): the dual `H`-form obtained by
setting `c = y` in the general PSB class with exchanged secant data `(y, s)` is called
the Greenstadt update. Its owner-level expression is
`symmetrizedBroydenLimit H y s y`. -/
#check (_root_.Broyden.greenstadt_eq_formula :
  ∀ (H : Matrix (Fin n) (Fin n) ℝ) (s y : EuclideanSpace ℝ (Fin n)),
    _root_.symmetrizedBroydenLimit H y s y =
      H + (dotProduct y y)⁻¹ •
          (Matrix.vecMulVec (_root_.SR1.residual H y s) y + Matrix.vecMulVec y (_root_.SR1.residual H y s)) -
        (dotProduct (_root_.SR1.residual H y s) y / (dotProduct y y) ^ (2 : ℕ)) •
          Matrix.vecMulVec y y)
