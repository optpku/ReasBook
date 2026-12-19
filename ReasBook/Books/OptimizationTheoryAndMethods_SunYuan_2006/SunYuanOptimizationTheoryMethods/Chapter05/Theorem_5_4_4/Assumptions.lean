/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter05.Theorem_5_4_3

noncomputable section

section Chapter05Theorem544Assumptions

/-- The Euclidean ambient space used for Chapter 5 quasi-Newton iterates in dimension `n`. -/
abbrev QuasiNewtonPoint (n : ℕ) := EuclideanSpace ℝ (Fin n)

variable {n : ℕ}

/-- Weak local quasi-Newton hypotheses for Chapter05 Theorem 5.4.4: the same local
differentiability, convexity, invertibility, and
derivative-Lipschitz hypotheses as Theorem 5.4.3, but it does not assume in advance that the
distinguished limit point is a zero of `F`. -/
structure HasScaledQuasiNewtonLocalAssumptions
    (D : Set (QuasiNewtonPoint n)) (F : QuasiNewtonPoint n → QuasiNewtonPoint n) where
  open_domain : IsOpen D
  convex_domain : Convex ℝ D
  contDiffOn : ContDiffOn ℝ 1 F D
  xStar : QuasiNewtonPoint n
  xStar_mem : xStar ∈ D
  fderiv_isInvertible : (fderiv ℝ F xStar).IsInvertible
  gamma : ℝ
  lipschitz_fderiv :
    ∀ x ∈ D, ‖fderiv ℝ F x - fderiv ℝ F xStar‖ ≤ gamma * ‖x - xStar‖

namespace HasScaledQuasiNewtonLocalAssumptions

/-- Source-semantic expansion of `HasScaledQuasiNewtonLocalAssumptions D F`. -/
theorem spec
    {D : Set (QuasiNewtonPoint n)} {F : QuasiNewtonPoint n → QuasiNewtonPoint n}
    (h : HasScaledQuasiNewtonLocalAssumptions D F) :
    IsOpen D ∧
      Convex ℝ D ∧
      ContDiffOn ℝ 1 F D ∧
      h.xStar ∈ D ∧
      (fderiv ℝ F h.xStar).IsInvertible ∧
      ∀ x ∈ D, ‖fderiv ℝ F x - fderiv ℝ F h.xStar‖ ≤ h.gamma * ‖x - h.xStar‖ := by
  exact ⟨h.open_domain, h.convex_domain, h.contDiffOn, h.xStar_mem, h.fderiv_isInvertible,
    h.lipschitz_fderiv⟩

/-- When the weak local theory also satisfies `F xStar = 0`, it canonically upgrades to the
stronger owner `HasQuasiNewtonLocalConvergenceAssumptions D F` used in Theorem 5.4.3. -/
def toHasQuasiNewtonLocalConvergenceAssumptions
    {D : Set (QuasiNewtonPoint n)} {F : QuasiNewtonPoint n → QuasiNewtonPoint n}
    (h : HasScaledQuasiNewtonLocalAssumptions D F)
    (h_map_xStar : F h.xStar = 0) :
    HasQuasiNewtonLocalConvergenceAssumptions D F where
  open_domain := h.open_domain
  convex_domain := h.convex_domain
  contDiffOn := h.contDiffOn
  xStar := h.xStar
  xStar_mem := h.xStar_mem
  map_xStar := h_map_xStar
  fderiv_isInvertible := h.fderiv_isInvertible
  gamma := h.gamma
  lipschitz_fderiv := h.lipschitz_fderiv

end HasScaledQuasiNewtonLocalAssumptions

end Chapter05Theorem544Assumptions
