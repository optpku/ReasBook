/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Incoming.OptimizationTheoryAndMethods_SunYuan_2006.Compat
import SunYuanOptimizationTheoryMethods.Chapter01.Definition_1_5_extra_1
import SunYuanOptimizationTheoryMethods.Chapter01.Definition_1_5_extra_2.Rate
import ReasLib.Analysis.Convergence.Majorant
import ReasLib.Analysis.Convergence.QOrder

open Filter

universe u

/- OptimizationTheoryAndMethods_SunYuan_2006:Chap01/Definition_1_5_extra_2/Majorant.lean
A pointwise nonnegative scalar majorant bounds the norm error at each index.
-/
#check (_root_.IsNonnegErrorMajorant :
  ∀ {E : Type u} [NormedAddCommGroup E], (ℕ → E) → E → (ℕ → ℝ) → Prop)

#check (_root_.isNonnegErrorMajorant_iff :
  ∀ {E : Type u} [NormedAddCommGroup E] (x : ℕ → E) (xStar : E) (q : ℕ → ℝ),
    IsNonnegErrorMajorant x xStar q ↔
      (∀ k : ℕ, 0 ≤ q k) ∧ (∀ k : ℕ, ‖x k - xStar‖ ≤ q k))

#check (_root_.IsNonnegErrorMajorant.tendsto :
  ∀ {E : Type u} [NormedAddCommGroup E] {x : ℕ → E} {xStar : E} {q : ℕ → ℝ},
    IsNonnegErrorMajorant x xStar q → Tendsto q atTop (nhds 0) →
      Tendsto x atTop (nhds xStar))

#check (_root_.IsNonnegErrorMajorant.rRate_le :
  ∀ {E : Type u} [NormedAddCommGroup E] {p : RRateOrder} {x : ℕ → E} {xStar : E} {q : ℕ → ℝ},
    IsNonnegErrorMajorant x xStar q → Tendsto q atTop (nhds 0) →
      R[p] x xStar ≤ R[p] (fun k ↦ q k) 0)

#check (_root_.HasQLinearConvergenceTo.tendsto :
  ∀ {q : ℕ → ℝ}, HasQLinearConvergenceTo q 0 → Tendsto q atTop (nhds 0))

#check (_root_.HasQQuadraticConvergenceTo.tendsto :
  ∀ {q : ℕ → ℝ}, HasQQuadraticConvergenceTo q 0 → Tendsto q atTop (nhds 0))
