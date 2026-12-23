/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/


import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Proposition_5_4_3_1.Geometry

/-! # Proposition 5.4.3.1. Path following for the equality-constrained LP (5.4.2)

The strict feasible set is open relative to the equality plane. Work in the
kernel of the constraint map, with the analytic center as origin. All local
norms, gradients and Newton inverses are computed on that subspace.
-/

noncomputable section

open LPBarrier UnitPenaltyPath

variable {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
  (b : EuclideanSpace ℝ (Fin m)) (c : EuclideanSpace ℝ (Fin n))

local notation "Eₙ" => EuclideanSpace ℝ (Fin n)
local notation "K" => LinearMap.ker A.toEuclideanLin
local notation "P" => linearOptimizationProblemWithNonnegativityConstraints A b c
local notation "S" => linearOptimizationProblemWithNonnegativityConstraintsStrictFeasibleSet A b

/-- Starting at an analytic center, either the restricted cost vanishes, or a short-step
orbit reaches the stopping threshold within the bound of Theorem 5.3.11 with parameter
`n`. Its lifted output is strictly feasible and has LP objective gap at most `ε`. -/
theorem
    linearOptimizationProblemWithNonnegativityConstraints_stopIndex_le_natCeil_terminationBound_and_objectiveGap_le_epsilon
    {u v : Eₙ} (hu : u ∈ S) (hm : IsMinOn (standardLogarithmicBarrierAmbient n) S u)
    (hv : v ∈ (P).equalityFeasibleSet)
    (hopt : IsMinOn (fun x => inner ℝ c x) (P).equalityFeasibleSet v)
    {ε : ℝ} (he : 0 < ε) :
    (cost A c = 0 ∧ inner ℝ c u = inner ℝ c v) ∨
    ∃ (p : BarrierPathFollowingOrbit (cost A c) (barrier K u) n
        (⟨0, origin_mem A hu⟩ : domain K u) beta gamma) (N : ℕ),
      pathFollowingThresholdCrossing n beta ε p.t N ∧
      N ≤ ⌈barrierPathFollowingTerminationBound n beta gamma ε
        (barrierPathFollowingObjectiveNorm (barrier K u) (cost A c) 0
          (HasPositiveDefiniteHessianOn.hessian_det_ne_zero_of_mem
            (f := barrier K u) (origin_mem A hu)))⌉₊ ∧
      lift K u (p.x N) ∈ S ∧ inner ℝ c (lift K u (p.x N)) - inner ℝ c v ≤ ε := by
  classical
  by_cases hc : cost A c = 0
  · left
    obtain ⟨y, -, hy⟩ := lift_surjective A c hu hv
    have h := cost_eq A c u y
    rw [hc, inner_zero_left, hy] at h
    exact ⟨hc, (sub_eq_zero.mp h.symm).symm⟩
  right
  let z : domain K u := ⟨0, origin_mem A hu⟩
  have hm' := center A hu hm
  have hd := HasPositiveDefiniteHessianOn.hessian_det_ne_zero_of_mem (f := barrier K u) z.2
  obtain ⟨p⟩ := exists_orbit_at_center (ν := (n : NNReal)) hc z hm'
  obtain ⟨N, hcross, hN, hgap⟩ :=
    p.exists_first_crossing hc (optimum A c hu hv hopt) z hm' hd short he
  refine ⟨p, N, hcross, hN, lift_strict A hu (p.mem_domain N), ?_⟩
  rw [cost_eq A c u] at hgap
  linarith
