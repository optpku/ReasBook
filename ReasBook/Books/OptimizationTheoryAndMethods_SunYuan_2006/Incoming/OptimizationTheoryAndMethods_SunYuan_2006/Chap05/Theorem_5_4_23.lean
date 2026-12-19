/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter05.Theorem_5_4_23
import SunYuanOptimizationTheoryMethods.Chapter05.Theorem_5_4_16.HalfStep
import SunYuanOptimizationTheoryMethods.Chapter03.Theorem_3_6_6
import ReasLib.Optimization.InexactNewton.Superlinear
import Mathlib.Tactic.Recall

open Filter Topology Asymptotics RestrictedBroydenAmbient

-- S-041-L877
-- The inexact Newton theorem used here is from 3.6.6. A forcing bound
-- only implies linear contraction in the derivative norm in general.
recall _root_.inexactNewton_tendsto_root_and_eventually_linear_of_forcing_bounded {n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (xStar : EuclideanSpace ℝ (Fin n)) (η : ℝ)
    (h_regular : IsRegularZero F xStar)
    (hη_nonneg : 0 ≤ η)
    (hη_lt_one : η < 1)
    (hη_small : regularZeroComparisonConstant F xStar * η < 1) :
    ∃ ε > 0, ∀ x s r : ℕ → EuclideanSpace ℝ (Fin n), ∀ ηSeq : ℕ → ℝ,
      ‖x 0 - xStar‖ < ε →
      IsInexactNewtonSequence F x s r ηSeq →
      HasInexactNewtonForcingBound ηSeq η →
      HasEventuallyLinearConvergenceTo x xStar
#check @exists_regularZero_not_eventuallyLinear_inexactNewton

-- S-041-L894
recall _root_.IsInexactNewtonSequence.residual_isLittleO_iff_superlinear {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → E} {z : E} {x s r : ℕ → E} {η : ℕ → ℝ}
    (hi : IsInexactNewtonSequence F x s r η) (hz : IsRegularZero F z)
    (hx : Tendsto x atTop (𝓝 z)) :
    ((fun k => ‖r k‖) =o[atTop] fun k => ‖F (x k)‖) ↔ HasSuperlinearConvergenceTo x z

-- The restricted Broyden theorem is proved independently of these
-- consequences. We can thus derive a forcing bound on a tail without
-- postulating it throughout the run.
section

variable {n : ℕ} {f : Point n → ℝ} {D : Set (Point n)}
  (h : HasRestrictedBroydenLocalSuperlinearAssumptions D f)
  (A : RestrictedBroydenMethod D f)
  (hs : lowerLevelSetOn D f (A 0) ⊆ Metric.ball h.xStar h.ε)
  (hb : A.B0.PosDef) (hr : A.rho < 1/2) (hu : A.UnitFirst)

include hs hb hr hu

theorem restrictedBroyden_tendsto_and_qSuperlinear_of_uniformConvex_and_wolfePowell :
    HasSuperlinearConvergenceTo A h.xStar :=
  restrictedBroyden_qSuperlinear_of_localWolfePowell f D h A hs hb hr hu

-- S-041-L955
theorem restricted_broyden_eventually_linear_of_wolfePowell :
    HasEventuallyLinearConvergenceTo A h.xStar :=
  (RestrictedBroydenMethod.eventuallyLinear_residualLittleO_of_qSuperlinear f D h A
    (restrictedBroyden_qSuperlinear_of_localWolfePowell f D h A hs hb hr hu)).1

-- S-041-L982
theorem restricted_broyden_residual_isLittleO :
    (fun k => ‖RestrictedBroydenMethod.residual A k‖) =o[atTop] fun k => ‖gradient f (A k)‖ :=
  (RestrictedBroydenMethod.eventuallyLinear_residualLittleO_of_qSuperlinear f D h A
    (restrictedBroyden_qSuperlinear_of_localWolfePowell f D h A hs hb hr hu)).2

-- S-041-L919
theorem restricted_broyden_forcing_bound_of_wolfePowell :
    ∀ η > 0, ∀ᶠ k : ℕ in atTop, ‖RestrictedBroydenMethod.forcing A k‖ < η := by
  intro η hη
  exact (restrictedBroyden_forcing_tendsto_zero_of_residual_isLittleO f D h A
    (restricted_broyden_residual_isLittleO h A hs hb hr hu)).norm.eventually
      (gt_mem_nhds (by simpa using hη))

end

-- On the full space, no hypothesis on the initial level is required.
#check @restrictedBroyden_qSuperlinear_of_wolfePowell

-- Wolfe and linear convergence do not force the little-o estimate.
#check @SunYuan.HalfStep.restricted_counterexample
