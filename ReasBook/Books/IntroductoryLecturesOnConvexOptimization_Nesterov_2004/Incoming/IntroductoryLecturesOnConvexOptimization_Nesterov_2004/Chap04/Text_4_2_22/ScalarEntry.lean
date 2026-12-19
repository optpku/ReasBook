/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap04.Text_4_2_22.ScalarModel

/-! # Failure of the three original uniform entry bounds -/

noncomputable section

namespace AcceleratedCubic.Excursion.Legacy

open scoped Gradient DegreeConditioning FunctionClasses Topology
open Filter CubicComparison CubicConditioning HasLipschitzContinuousHessian
open HasUniformConvexityParameterOfDegree

/-- The quadratic term keeps the initial logarithm nonpositive. The cubic
growth threshold remains too small even after one accelerated step. -/
def test : ℝ → ℝ := objective 2 2

local instance : IsInFunctionClassF23 test := nondegenerate (by norm_num : (0:ℝ) < 2) 2

theorem test_min : IsMinOn test Set.univ 2 := minimum (by norm_num : (0:ℝ) ≤ 2) 2

theorem test_sharp : L[3](test) = 1 := by
  exact @sharp 2 2 (finite 2 2)

theorem test_L : (L[3](test) : ℝ) = 1 := by rw [test_sharp]; rfl

theorem test_bounds : 2 ≤ σ[2](test) ∧ σ[3](test) ≤ 1/2 := by
  constructor
  · apply le_uniformConvexityParameterOfDegree (by norm_num : (0:ℝ) < 2)
    simpa [test] using two (by norm_num : (0:ℝ) ≤ 2) 2
  · have h := NondegenerateCubic.twice_sigma_le test_min
      (by rw [test_sharp]; exact bound 2 2)
    rw [test_sharp, NNReal.coe_one] at h
    linarith

theorem test_realize :
    ∃ m : AcceleratedCubicNewtonMethod test L[3](test) 0, m 1 < 3/2 := by
  obtain ⟨x, S, h⟩ := orbit_exists (bound 2 2) (convex (by norm_num) _)
  have hi := h.first
  rw [force, second, grad, smul_eq_mul] at hi
  norm_num [Real.norm_eq_abs] at hi
  haveI : HasIteratedFDerivLipschitzConstantOfDegree 3 (objective 2 2) := finite 2 2
  obtain ⟨m, hm⟩ := realize (by norm_num) h
  refine ⟨m, ?_⟩
  change m.x 1 < 3/2
  rw [hm]
  by_contra! h₁
  rw [abs_of_pos (by linarith : 0 < x 1)] at hi
  nlinarith [sq_nonneg (x 1 - 3/2)]

theorem test_time (m : AcceleratedCubicNewtonMethod test L[3](test) 0)
    {C : ℝ} (hc : 0 < C) :
    acceleratedCubicNewtonQuadraticConvergenceRegionEntryBound m 2 C = 1 := by
  have hs := test_bounds.1
  have hs' : 0 < σ[2](test) := by linarith
  have hlog : Real.log ((L[3](test) / σ[2](test)) * ‖m 0 - 2‖) ≤ 0 := by
    rw [m.x_zero, test_sharp]
    norm_num
    exact Real.log_nonpos (by positivity) (by field_simp; linarith)
  unfold acceleratedCubicNewtonQuadraticConvergenceRegionEntryBound
  have hp := uniformConvexityParameterOfDegree_pos (p := 3) (f := test)
  have hu : 0 ≤ Real.rpow ((L[3](test) : ℝ) / σ[3](test)) (1/3 : ℝ) :=
    Real.rpow_nonneg (by positivity) _
  rw [max_eq_left (mul_nonpos_of_nonneg_of_nonpos hc.le
    (mul_nonpos_of_nonneg_of_nonpos hu hlog)), add_zero]

/-- Both indices allowed by the old bound fail the distance test. -/
theorem test_outside (m : AcceleratedCubicNewtonMethod test L[3](test) 0)
    (hm : m 1 < 3/2) {k : ℕ} (hk : k ≤ 1) :
    σ[3](test) < (L[3](test) : ℝ) * ‖m k - 2‖ := by
  rw [test_L, one_mul, Real.norm_eq_abs]
  have hu : m k < 3/2 := by
    interval_cases k
    · rw [m.x_zero]
      norm_num
    · exact hm
  linarith only [hu, test_bounds.2, neg_le_abs (m k - 2)]

theorem test_gradient (m : AcceleratedCubicNewtonMethod test L[3](test) 0)
    (hm : m 1 < 3/2) :
    σ[3](test) ^ 3 / (3 * (L[3](test) : ℝ) ^ 2) < ‖∇ test (m 1)‖ := by
  have h₃ := pow_le_pow_left₀
    (uniformConvexityParameterOfDegree_pos (p := 3) (f := test)).le test_bounds.2 3
  rw [test_L, show ∇ test (m 1) = _ from grad 2 2 (m 1),
    Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < (2:ℝ) + |m 1 - 2|/2)]
  nlinarith only [h₃, hm, neg_le_abs (m 1 - 2), sq_nonneg |m 1 - 2|]

theorem not_acceleratedCubicNewton_sameOrbitMinGradient_le_log_rate :
    ¬ (∃ C > 0,
      ∀ {f : ℝ → ℝ} [f ∈ 𝓕₂₃] {x0 : ℝ}
        (xStar : ℝ)
        (_ : IsMinOn f Set.univ xStar)
        (method : AcceleratedCubicNewtonMethod f L[3](f) x0),
          ∃ T : ℕ, ∃ hT : 1 ≤ T,
            (T : ℝ) ≤ acceleratedCubicNewtonQuadraticConvergenceRegionEntryBound method xStar C ∧
              minGradientNormAlongIterates f method 1 T hT ≤
                σ[3](f) ^ (3 : ℕ) / (3 * L[3](f) ^ (2 : ℕ))) := by
  rintro ⟨C, hC, h⟩
  obtain ⟨m, hm⟩ := test_realize
  obtain ⟨T, hT, hu, hg⟩ := h 2 test_min m
  rw [test_time m hC] at hu
  have ht : T ≤ 1 := by exact_mod_cast hu
  obtain ⟨i, hi, hiT, he⟩ := smallGradientWitness_of_minGradientBound hT hg
  have : i = 1 := by omega
  subst i
  exact (test_gradient m hm).not_ge he

theorem not_acceleratedCubicNewton_enters_threshold_region_of_f23 :
    ¬ (∃ C > 0,
      ∀ {f : ℝ → ℝ} [f ∈ 𝓕₂₃] {x0 : ℝ}
        (xStar : ℝ)
        (_ : IsMinOn f Set.univ xStar)
        (method : AcceleratedCubicNewtonMethod f L[3](f) x0),
          ∃ k : ℕ,
            (k : ℝ) ≤ acceleratedCubicNewtonQuadraticConvergenceRegionEntryBound method xStar C ∧
              L[3](f) * ‖method k - xStar‖ ≤ σ[3](f)) := by
  rintro ⟨C, hC, h⟩
  obtain ⟨m, hm⟩ := test_realize
  obtain ⟨k, hk, he⟩ := h 2 test_min m
  rw [test_time m hC] at hk
  exact (test_outside m hm (k := k) (by exact_mod_cast hk)).not_ge he

theorem not_acceleratedCubicNewton_enters_quadratic_convergence_region :
    ¬ (∃ C > 0,
      ∀ {f : ℝ → ℝ} [f ∈ 𝓕₂₃] {x0 : ℝ}
        (xStar : ℝ)
        (_ : IsMinOn f Set.univ xStar)
        (method : AcceleratedCubicNewtonMethod f L[3](f) x0),
          ∃ k : ℕ,
            (k : ℝ) ≤ acceleratedCubicNewtonQuadraticConvergenceRegionEntryBound method xStar C ∧
              ∃ _hEntry : InAcceleratedCubicNewtonQuadraticConvergenceRegion method xStar k,
                HasQuadraticConvergenceFrom method xStar k) := by
  rintro ⟨C, hC, h⟩
  obtain ⟨m, hm⟩ := test_realize
  obtain ⟨k, hk, he, _⟩ := h 2 test_min m
  rw [test_time m hC] at hk
  exact (test_outside m hm (k := k) (by exact_mod_cast hk)).not_ge he

end AcceleratedCubic.Excursion.Legacy
