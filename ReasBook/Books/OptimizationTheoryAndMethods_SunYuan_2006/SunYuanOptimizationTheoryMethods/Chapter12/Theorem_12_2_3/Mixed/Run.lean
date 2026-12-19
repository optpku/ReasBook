/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter12.Theorem_12_2_3.Mixed.Limit
import SunYuanOptimizationTheoryMethods.Chapter12.Theorem_12_2_3.Mixed.Blocks

/-! # The active mixed-constraint trajectory of Algorithm 12.2.2

Sequences start at index zero (the book's first iteration). Only executed
steps are included. There is no condition on the Hessian update beyond the
bounds used in Theorem 12.2.3. The least-squares estimates used to perform
an update are distinct from the subproblem multipliers `u`.
-/

open Filter Matrix
open scoped Topology RealInnerProductSpace

noncomputable section

namespace MixedWilsonHanPowell

variable {n m : ℕ}

local notation "X" => EuclideanSpace ℝ (Fin n)
local notation "Y" => EuclideanSpace ℝ (Fin m)
local notation "H" => Matrix (Fin n) (Fin n) ℝ

/-- Mixed linearized constraints and (12.2.14)–(12.2.16) for an infinite run. -/
structure Run (p : StandardPenaltyProblem n m) where
  x : ℕ → X
  d : ℕ → X
  B : ℕ → H
  u : ℕ → Y
  α : ℕ → ℝ
  error : ℕ → ℝ
  σ : ℝ
  δ : ℝ
  μ : ℝ
  M : ℝ
  sigma : 0 < σ
  delta : 0 < δ
  small : 0 < μ
  big : 0 < M
  kkt : ∀ k, (QP p (x k) (B k)).SatisfiesKKT (d k).ofLp
    (p.eqMultiplierBlock (u k)) (p.ineqMultiplierBlock (u k))
  bound : ∀ k, ‖(u k).ofLp‖∞ ≤ σ
  symm : ∀ k, (B k).IsSymm
  lower : ∀ k v, μ * ‖v‖^2 ≤ ⟪(B k).toEuclideanLin v,v⟫
  upper : ∀ k v, ⟪(B k).toEuclideanLin v,v⟫ ≤ M * ‖v‖^2
  errors : Summable error
  nonneg : ∀ k, 0 ≤ error k
  search : ∀ k, IsApproximatePenaltyStep (fun z s => p.l1ExactPenalty s z)
    (x k) (d k) σ δ (α k) (error k)
  update : ∀ k, x (k+1) = x k + α k • d k

namespace Run

variable {p : StandardPenaltyProblem n m} (r : Run p)

theorem stage (k : ℕ) : Stage p (r.x k) (r.d k) (r.B k) (r.u k) :=
  (pack.mp (r.kkt k)).2

theorem comparison (k : ℕ) (t : ℝ) (ht : t ∈ Set.Icc 0 r.δ) :
    p.l1ExactPenalty r.σ (r.x (k+1)) ≤ p.l1ExactPenalty r.σ (r.x k + t • r.d k) + r.error k := by
  rw [r.update]
  exact (r.search k).2 t ht

theorem descent (k : ℕ) :
    ⟪gradient p.objective (r.x k),r.d k⟫ - cost p r.σ (r.x k) ≤ -(r.μ * ‖r.d k‖^2) :=
  ((r.stage k).descent (r.bound k)).trans (neg_le_neg (r.lower k _))

theorem directions (hf : ContDiff ℝ 1 p.objective)
    (hc : ∀ i, ContDiff ℝ 1 (p.constraint i)) {φ : ℕ → ℕ} {a : X}
    (hφ : Tendsto φ atTop atTop) (hx : Tendsto (r.x ∘ φ) atTop (𝓝 a)) :
    Tendsto (r.d ∘ φ) atTop (𝓝 0) := by
  refine ApproximateLineSearch.tendsto_direction_zero
    (merit_continuous hf hc r.σ) r.errors r.delta r.comparison
    (hf.contDiffAt.continuousAt_gradient one_ne_zero) (cost_continuous hc r.σ).continuousAt
    r.small r.descent hφ hx ?_
  intro v j hj hd
  exact slope_bound hf hc r.sigma.le a v
    (feasible_limit (model_tendsto hc (hx.comp hj) hd)
      (fun k => (r.stage (φ (j k))).feasible))

theorem action_bound (k : ℕ) :
    ‖(r.B k).toEuclideanLin (r.d k)‖ ≤ r.M * ‖r.d k‖ := by
  have hb : (r.B k).toEuclideanLin.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr (by
    simpa [Matrix.IsHermitian, Matrix.IsSymm] using r.symm k)
  exact (hb.norm_bounds_of_quadratic r.small.le r.big (r.lower k) (r.upper k) _).2

theorem multiplier_cluster (φ : ℕ → ℕ) :
    ∃ b : Y, ∃ j : ℕ → ℕ, StrictMono j ∧ Tendsto ((r.u ∘ φ) ∘ j) atTop (𝓝 b) := by
  have hb (k : ℕ) : (r.u ∘ φ) k ∈ Metric.closedBall (0 : Y) (m * r.σ) := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (multiplierNorm_le_nat_mul_linftyNorm _).trans
      (mul_le_mul_of_nonneg_left (r.bound (φ k)) (by positivity))
  obtain ⟨b, _, j, hj, hu⟩ := (isCompact_closedBall _ _).tendsto_subseq hb
  exact ⟨b, j, hj, hu⟩

end Run

end MixedWilsonHanPowell
