/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter01.Definition_1_5_extra_2.Rate
import ReasLib.Analysis.Convergence.Majorant

open Filter

universe u

/- OptimizationTheoryAndMethods_SunYuan_2006:Chap01/Definition_1_5_extra_2.lean
Definition 1.5-extra-2 (2) characterizes R-superlinear convergence by a nonnegative scalar
majorant of every norm error. The majorant tends to zero, is eventually nonzero, and has
first-order Q-ratio tending to zero.
-/
#check (_root_.rSuperlinearConvergenceTo_iff_exists_nonneg_qSuperlinearMajorant :
  ∀ {E : Type u} [NormedAddCommGroup E] (x : ℕ → E) (xStar : E),
    rSuperlinearConvergenceTo x xStar ↔
      ∃ q : ℕ → ℝ,
        IsNonnegErrorMajorant x xStar q ∧
        HasQRatioConvergenceTo q 0 1 0)

/-
A Q-linear or Q-quadratic error majorant characterizes the corresponding at-least
R-convergence. Exact R-linear and R-quadratic convergence additionally require positivity
of R[1] or R[2], respectively. A constant sequence has both rates zero and admits both
kinds of majorant, giving counterexamples to the unqualified exact converses.
-/

#check (_root_.HasQLinearConvergenceTo.scaledGeometric :
  ∀ {C β : ℝ} (hC : 0 < C) (hβ0 : 0 < β) (hβ1 : β < 1),
    HasQLinearConvergenceTo (fun k : ℕ ↦ C * β ^ (k + 1)) 0)

#check (_root_.HasQQuadraticConvergenceTo.scaledDyadicGeometric :
  ∀ {C β : ℝ} (hC : 0 < C) (hβ0 : 0 < β) (hβ1 : β < 1),
    HasQQuadraticConvergenceTo (fun k : ℕ ↦ C * β ^ (2 ^ (k + 1 : ℕ))) 0)

#check (_root_.rAtLeastLinearConvergenceTo_iff_exists_nonneg_qLinearMajorant :
  ∀ {E : Type u} [NormedAddCommGroup E] (x : ℕ → E) (xStar : E),
    rAtLeastLinearConvergenceTo x xStar ↔
      ∃ q : ℕ → ℝ,
        IsNonnegErrorMajorant x xStar q ∧
        HasQLinearConvergenceTo q 0)

#check (_root_.rLinearConvergenceTo_iff_exists_nonneg_qLinearMajorant :
  ∀ {E : Type u} [NormedAddCommGroup E] (x : ℕ → E) (xStar : E),
    rLinearConvergenceTo x xStar ↔
      (0 < R[1] x xStar ∧
        ∃ q : ℕ → ℝ,
        IsNonnegErrorMajorant x xStar q ∧
        HasQLinearConvergenceTo q 0))

#check (_root_.rLinearConvergenceTo_iff_exists_nonneg_qLinearMajorant_aux :
  ∀ {E : Type u} [NormedAddCommGroup E] {x : ℕ → E} {xStar : E} (hRpos : 0 < R[1] x xStar),
    (0 < R[1] x xStar ∧
        ∃ q : ℕ → ℝ,
          IsNonnegErrorMajorant x xStar q ∧
          HasQLinearConvergenceTo q 0) ↔
      ∃ q : ℕ → ℝ,
        IsNonnegErrorMajorant x xStar q ∧
        HasQLinearConvergenceTo q 0)

#check (_root_.rRate_nonneg_of_tendsto :
  ∀ {E : Type u} [NormedAddCommGroup E] {x : ℕ → E} {xStar : E} (p : RRateOrder)
    (hxTendsto : Tendsto x atTop (nhds xStar)),
    0 ≤ R[p] x xStar)

#check (_root_.rAtLeastQuadraticConvergenceTo_iff_exists_nonneg_qQuadraticMajorant :
  ∀ {E : Type u} [NormedAddCommGroup E] (x : ℕ → E) (xStar : E),
    rAtLeastQuadraticConvergenceTo x xStar ↔
      ∃ q : ℕ → ℝ,
        IsNonnegErrorMajorant x xStar q ∧
        HasQQuadraticConvergenceTo q 0)

#check (_root_.rQuadraticConvergenceTo_iff_exists_nonneg_qQuadraticMajorant :
  ∀ {E : Type u} [NormedAddCommGroup E] (x : ℕ → E) (xStar : E),
    rQuadraticConvergenceTo x xStar ↔
      (0 < R[2] x xStar ∧
        ∃ q : ℕ → ℝ,
        IsNonnegErrorMajorant x xStar q ∧
        HasQQuadraticConvergenceTo q 0))

#check (_root_.rQuadraticConvergenceTo_iff_exists_nonneg_qQuadraticMajorant_aux :
  ∀ {E : Type u} [NormedAddCommGroup E] {x : ℕ → E} {xStar : E} (hRpos : 0 < R[2] x xStar),
    (0 < R[2] x xStar ∧
        ∃ q : ℕ → ℝ,
          IsNonnegErrorMajorant x xStar q ∧
          HasQQuadraticConvergenceTo q 0) ↔
      ∃ q : ℕ → ℝ,
        IsNonnegErrorMajorant x xStar q ∧
        HasQQuadraticConvergenceTo q 0)

#check (_root_.not_rLinear_iff_qLinearMajorant_const :
  ∀ {E : Type u} [NormedAddCommGroup E] (xStar : E),
    ¬ (rLinearConvergenceTo (fun _ ↦ xStar) xStar ↔
        ∃ q : ℕ → ℝ,
          IsNonnegErrorMajorant (fun _ ↦ xStar) xStar q ∧
          HasQLinearConvergenceTo q 0))

#check (_root_.rLinearConvergenceTo_imp_exists_nonneg_qLinearMajorant :
  ∀ {E : Type u} [NormedAddCommGroup E] (x : ℕ → E) (xStar : E),
    rLinearConvergenceTo x xStar →
      ∃ q : ℕ → ℝ,
        IsNonnegErrorMajorant x xStar q ∧
        HasQLinearConvergenceTo q 0)

#check (_root_.not_rQuadratic_iff_qQuadraticMajorant_const :
  ∀ {E : Type u} [NormedAddCommGroup E] (xStar : E),
    ¬ (rQuadraticConvergenceTo (fun _ ↦ xStar) xStar ↔
        ∃ q : ℕ → ℝ,
          IsNonnegErrorMajorant (fun _ ↦ xStar) xStar q ∧
          HasQQuadraticConvergenceTo q 0))

#check (_root_.rQuadraticConvergenceTo_imp_exists_nonneg_qQuadraticMajorant :
  ∀ {E : Type u} [NormedAddCommGroup E] (x : ℕ → E) (xStar : E),
    rQuadraticConvergenceTo x xStar →
      ∃ q : ℕ → ℝ,
        IsNonnegErrorMajorant x xStar q ∧
        HasQQuadraticConvergenceTo q 0)
