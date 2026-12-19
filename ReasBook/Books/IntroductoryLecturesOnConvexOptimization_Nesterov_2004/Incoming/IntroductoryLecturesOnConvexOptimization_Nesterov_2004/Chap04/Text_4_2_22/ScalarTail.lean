/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap04.Text_4_2_22.ScalarBackward

/-! # The original convergence threshold does not imply a quadratic tail -/

noncomputable section

namespace AcceleratedCubic.Excursion.Legacy

open scoped Gradient DegreeConditioning FunctionClasses Topology
open Filter CubicComparison CubicConditioning HasLipschitzContinuousHessian
open HasUniformConvexityParameterOfDegree

def center : ℝ := 1/8
def pureCubic := objective 0 center

local instance : HasUniformConvexityParameterOfDegree 3 pureCubic :=
  cubic le_rfl center

local instance : HasIteratedFDerivLipschitzConstantOfDegree 3 pureCubic :=
  finite 0 center

theorem pure_min : IsMinOn pureCubic Set.univ center := minimum le_rfl center

theorem pure_inside (m : AcceleratedCubicNewtonMethod pureCubic L[3](pureCubic) 0) :
    (L[3](pureCubic) : ℝ) * ‖m 0 - center‖ ≤ σ[3](pureCubic) := by
  have hs : (1:ℝ)/4 ≤ σ[3](pureCubic) := by
    apply le_uniformConvexityParameterOfDegree (by norm_num)
    simpa [pureCubic] using three le_rfl center
  have hu : (L[3](pureCubic) : ℝ) = 1 := by
    exact_mod_cast @sharp 0 center (finite 0 center)
  rw [hu, m.x_zero]
  exact le_trans (by norm_num [center]) hs

theorem pure_witness :
    ∃ m : AcceleratedCubicNewtonMethod pureCubic L[3](pureCubic) 0,
      (∀ k, ¬ HasQuadraticConvergenceFrom m center k) ∧
      ¬ ∃ c : ℝ, 0 < c ∧
        (∀ j : ℕ, ‖m (0 + j + 1) - center‖ ≤ c * ‖m (0 + j) - center‖ ^ 2) ∧
        c * ‖m 0 - center‖ ≤ (1/2:ℝ) := by
  obtain ⟨x, S, h⟩ := orbit_exists (bound 0 center) (convex le_rfl _)
  haveI := finite 0 center
  obtain ⟨m, hx⟩ := realize le_rfl h
  refine ⟨m, ?_⟩
  rw [hx]
  exact ⟨no_quadratic h (by norm_num [center]), no_bootstrap h (by norm_num [center]) 0⟩

theorem not_acceleratedCubicNewtonTailQuadraticBootstrap :
    ¬ (∀ {f : ℝ → ℝ} [HasIteratedFDerivLipschitzConstantOfDegree 3 f]
      [HasUniformConvexityParameterOfDegree 3 f] {x0 : ℝ}
    (method : AcceleratedCubicNewtonMethod f L[3](f) x0)
    {xStar : ℝ}
    (_hxStar : IsMinOn f Set.univ xStar)
    {k : ℕ}
    (_hk : InAcceleratedCubicNewtonQuadraticConvergenceRegion method xStar k),
    ∃ c : ℝ,
      0 < c ∧
        (∀ j : ℕ,
          ‖method (k + j + 1) - xStar‖ ≤ c * ‖method (k + j) - xStar‖ ^ (2 : ℕ)) ∧
        c * ‖method k - xStar‖ ≤ (1 / 2 : ℝ)) := by
  intro h
  obtain ⟨m, _, hn⟩ := pure_witness
  exact hn (h m pure_min (k := 0) (pure_inside m))

theorem not_hasQuadraticConvergenceFrom_of_inAcceleratedCubicNewtonQuadraticConvergenceRegion :
    ¬ (∀ {f : ℝ → ℝ} [HasIteratedFDerivLipschitzConstantOfDegree 3 f]
      [HasUniformConvexityParameterOfDegree 3 f] {x0 : ℝ}
    (method : AcceleratedCubicNewtonMethod f L[3](f) x0)
    {xStar : ℝ}
    (_hxStar : IsMinOn f Set.univ xStar)
    {k : ℕ}
    (_hk : InAcceleratedCubicNewtonQuadraticConvergenceRegion method xStar k),
    HasQuadraticConvergenceFrom method xStar k) := by
  intro h
  obtain ⟨m, hn, _⟩ := pure_witness
  exact hn 0 (h m pure_min (k := 0) (pure_inside m))

theorem not_acceleratedCubicNewton_hasQuadraticConvergenceFrom_of_threshold :
    ¬ (∀ {f : ℝ → ℝ} [HasIteratedFDerivLipschitzConstantOfDegree 3 f]
      [HasUniformConvexityParameterOfDegree 3 f] {x0 : ℝ}
    (method : AcceleratedCubicNewtonMethod f L[3](f) x0)
    {xStar : ℝ}
    (_hxStar : IsMinOn f Set.univ xStar)
    {k : ℕ}
    (_hk : L[3](f) * ‖method k - xStar‖ ≤ σ[3](f)),
    HasQuadraticConvergenceFrom method xStar k) := by
  intro h
  obtain ⟨m, hn, _⟩ := pure_witness
  exact hn 0 (h m pure_min (k := 0) (pure_inside m))

end AcceleratedCubic.Excursion.Legacy
