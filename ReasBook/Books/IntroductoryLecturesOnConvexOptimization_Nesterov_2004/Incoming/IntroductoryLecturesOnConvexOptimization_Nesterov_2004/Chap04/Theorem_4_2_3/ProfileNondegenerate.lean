/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap04.Theorem_4_2_3.ProfileCounterexample
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap04.Theorem_4_2_3.ExcursionExtension
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap04.Theorem_4_2_3.ExcursionContinuity
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap04.Theorem_4_2_3
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Late strict violations with sharp Hessian constant and two positive convexity parameters
-/

noncomputable section

namespace AcceleratedCubic.Excursion

set_option exponentiation.threshold 16000

namespace Profile

open scoped Topology
open Filter CubicComparison CubicConditioning

abbrev Space := Extra Plane

/-- For any preassigned starting index there is an instance in the
nondegenerate class whose trajectory violates the estimate at a later
time. The time is free, not a function of the condition numbers. -/
theorem late_counterexample (B : ℕ) :
    ∃ (f : Space → ℝ) (c : IsInFunctionClassF23 f)
      (m : AcceleratedCubicNewtonMethod f 1 0) (z : Space) (k : ℕ),
      @iteratedFDerivLipschitzConstantOfDegree _ _ _ f 3 c.degreeThree_lipschitz = 1 ∧
      IsLeast {L : NNReal | f ∈ C22[L]} 1 ∧
      ConvexOn ℝ Set.univ f ∧ IsMinOn f Set.univ z ∧ 1 ≤ k ∧ B ≤ k ∧
      ¬m.blockTest k ∧
      14 * ‖(0:Space)-z‖^3 / ((k:ℝ)*(k+1)*(k+2)) < f (m k)-f z := by
  obtain ⟨f,m,z,k,hf,hc,hz,hk,⟨hB,s,ho⟩,he⟩ := approximation.choose_spec.late B
  let q : Space := liftPoint z
  let G := liftObjective f
  have hG : G ∈ C22[1] := lift_bound hf
  have hC : ConvexOn ℝ Set.univ G := lift_convex hc
  have hZ : IsMinOn G Set.univ q := lift_min hz
  let a (n : ℕ) := 1 / ((n:ℝ)+1)
  have ha (n : ℕ) : 0 < a n := by unfold a; positivity
  have hu (n : ℕ) : a n ≤ 1 := by
    exact (div_le_one (by positivity : 0 < (n:ℝ)+1)).mpr (by simp)
  let F (n : ℕ) := regularize G q (a n)
  have hF (n : ℕ) : F n ∈ C22[1] := regularized_bound hG (ha n).le (hu n)
  have hconv (n : ℕ) : ConvexOn ℝ Set.univ (F n) :=
    regularized_convex hC (ha n).le (hu n)
  have hmin (n : ℕ) : IsMinOn (F n) Set.univ q := regularized_min hZ (ha n).le (hu n)
  have hj : JetConvergence F atTop G :=
    jetConvergence_combination hG (penalty_bound q) tendsto_one_div_add_atTop_nhds_zero_nat
  have ht : 14 * ‖(0:Space)-q‖^3 / ((k:ℝ)*(k+1)*(k+2)) <
      G (liftPoint (m.x k)) - G q := by
    simpa only [q,G,lift_value,zero_sub,norm_neg,lift_norm] using he
  obtain ⟨n,m',h₁⟩ := ((ho.lift hf).strict hj hF hconv hk ht).exists
  have hclass : IsInFunctionClassF23 (F n) := regularized_class hG hC (ha n) (hu n)
  obtain ⟨u,hunit,hu'⟩ := lift_witness hf z
  have hleast : IsLeast {L : NNReal | F n ∈ C22[L]} 1 :=
    regularized_least hG hunit hu' (ha n).le (hu n)
  refine ⟨F n,hclass,m',q,k,?_,hleast,hconv n,hmin n,hk,hB,?_,h₁⟩
  · exact HasLipschitzContinuousHessian.constant_eq hleast
  intro htest
  apply h₁.not_ge
  simpa only [NNReal.coe_one,mul_one] using m'.gap_of_blockTest (hconv n) (hmin n) hk htest

end Profile

end AcceleratedCubic.Excursion
