/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import ReasLib.LinearAlgebra.Dual.Basis
import ReasLib.Analysis.InnerProductSpace.EuclideanSpace

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap04.Algorithm_4_2_1
import ReasLib.Optimization.Algorithms.Newton.CubicRate

/-! The two historical references belong to Text 4.2.2, [6]. Theorem 4.2.2
is [29], the objective estimate (4.2.35) for the ordinary cubic method. -/

#check Module.dualPairing_eq_basis_dotProduct
#check Module.dualPairing_eq_basis_inner

namespace CubicNewtonMethod

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {f : E → ℝ} {L : NNReal} {x₀ xStar : E} {D : ℝ}

/-- The comparison (4.2.30), using the actual minimizer of the cubic model. -/
theorem model (m : CubicNewtonMethod f L x₀) :
    CubicComparison.Model f (fun k => m k) L := by
  apply CubicComparison.Model.of_minimizes m.objective_mem
  intro k
  rw [m.x_succ]
  exact m.step_isMinOn (m k)

/-- Monotone values follow by testing the cubic model at the current iterate. -/
theorem antitone (m : CubicNewtonMethod f L x₀) :
    Antitone (fun k => f (m k)) :=
  m.model.antitone

/-- Theorem 4.2.2 on pp. 280–281. The sublevel radius is all that is used
about the comparison point. This includes any minimizer with property (4.2.34). -/
theorem gap_le_inverse_square (m : CubicNewtonMethod f L x₀)
    (hc : ConvexOn ℝ Set.univ f)
    (hb : ∀ y, f y ≤ f x₀ → ‖y - xStar‖ ≤ D) (k : ℕ) (hk : 1 ≤ k) :
    f (m k) - f xStar ≤ 9 * (L : ℝ) * D ^ 3 / ((k : ℝ) + 4) ^ 2 :=
  m.model.gap_le_inverse_square hc L.coe_nonneg hb k hk

end CubicNewtonMethod
