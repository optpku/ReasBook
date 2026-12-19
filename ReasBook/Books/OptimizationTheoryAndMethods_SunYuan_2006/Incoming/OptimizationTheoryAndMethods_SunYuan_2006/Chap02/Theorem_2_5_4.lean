/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter02.Theorem_2_5_4
import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic.Recall

open Filter
section Theorem254
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {f : E → ℝ}
variable {g : E → E}

-- A fixed choice of line-search rule and a closed level set keep the
-- test and the region of uniform continuity fixed throughout the argument.
-- S-004-L92
recall _root_.inexactLineSearch_globalConvergence (A : InexactLineSearchMethod f g)
    [IsClosed (initialSublevelSet f A.x0)]
    (μ : ℝ)
    (hε : A.ε = 0)
    (h_rule : InexactLineSearchMethod.FixedAcceptanceRule A)
    (h_hasGradient :
      ∀ y ∈ initialSublevelSet f A.x0, HasGradientVectorAt f (g y) y)
    (h_gradUniform : UniformContinuousOn g (initialSublevelSet f A.x0))
    (hμ : 0 < μ)
    (h_angle :
      ∀ k : ℕ, g (A k) ≠ 0 →
        InnerProductGeometry.angle (A.d k) (-(g (A k))) ≤ Real.pi / 2 - μ) :
    (∃ k : ℕ, g (A k) = 0) ∨
      Tendsto (fun k : ℕ ↦ f (A k)) atTop atBot ∨
      Tendsto (fun k : ℕ ↦ g (A k)) atTop (nhds 0)

end Theorem254
