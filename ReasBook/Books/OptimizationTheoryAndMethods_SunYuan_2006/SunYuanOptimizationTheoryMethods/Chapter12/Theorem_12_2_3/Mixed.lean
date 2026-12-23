/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter12.Theorem_12_2_3.Mixed.Run
import SunYuanOptimizationTheoryMethods.Chapter12.Theorem_12_2_3.Mixed.Quadratic

/-! # Sun–Yuan 12.2.3 with both equality and inequality constraints -/

open Filter Matrix
open scoped Topology RealInnerProductSpace

noncomputable section

namespace MixedWilsonHanPowell

variable {n m : ℕ}

local notation "X" => EuclideanSpace ℝ (Fin n)
local notation "Y" => EuclideanSpace ℝ (Fin m)
local notation "H" => Matrix (Fin n) (Fin n) ℝ

namespace Run

variable {p : StandardPenaltyProblem n m} (r : Run p)

/-- Each joint accumulation point of the iterates and the *subproblem*
multipliers is a primal-dual KKT pair. In particular no constant active
set, multiplier convergence, or constraint qualification at the limit
is assumed. -/
theorem joint (hf : ContDiff ℝ 1 p.objective)
    (hc : ∀ i, ContDiff ℝ 1 (p.constraint i))
    {φ : ℕ → ℕ} {a : X} {b : Y} (hφ : Tendsto φ atTop atTop)
    (hx : Tendsto (r.x ∘ φ) atTop (𝓝 a)) (hu : Tendsto (r.u ∘ φ) atTop (𝓝 b)) :
    p.IsLagrangeMultiplier a b := by
  have hd := r.directions hf hc hφ hx
  have hm : Tendsto (fun k => model p (r.x (φ k)) (r.d (φ k))) atTop
      (𝓝 (p.constraintMap a)) := by
    have he : model p a 0 = p.constraintMap a := by simp [model, linearizedConstraintValue]
    rw [← he]
    exact model_tendsto hc hx hd
  have hfeas := (p.mem_iff_constraintMap_mem_feasibleConstraintSet a).mpr
    (feasible_limit hm (fun k => (r.stage (φ k)).feasible))
  have hgrad := lagrangian_grad hf hc a b
  refine (p.isLagrangeMultiplier_iff a b).mpr
    ⟨hfeas, ?_, hgrad.differentiableAt, ?_, ?_⟩
  · intro i hi
    exact ge_of_tendsto' (coord_limit hu i) fun k => (r.stage (φ k)).dual i hi
  · have ha := WilsonHanPowellMethod.tendstoAction
      ((A_continuous hc).continuousAt.tendsto.comp hx) hu
    have hg := (hf.contDiffAt.continuousAt_gradient one_ne_zero).tendsto.comp hx
    have hh : ‖gradient p.objective a - (A p a).toEuclideanLin b‖ ≤ r.M * ‖(0:X)‖ := by
      apply le_of_tendsto_of_tendsto' (hg.sub ha).norm (hd.norm.const_mul r.M)
      intro k
      change ‖gradient p.objective (r.x (φ k)) -
        (A p (r.x (φ k))).toEuclideanLin (r.u (φ k))‖ ≤ r.M * ‖r.d (φ k)‖
      rw [← (r.stage (φ k)).station, sub_add_cancel_left, norm_neg]
      exact r.action_bound _
    rw [hgrad.gradient]
    exact norm_le_zero_iff.mp (by simpa using! hh)
  · intro i hi
    apply tendsto_nhds_unique ((coord_limit hu i).mul (coord_limit hm i))
    exact tendsto_const_nhds.congr' (Eventually.of_forall fun k =>
      ((r.stage (φ k)).slack i hi).symm)

/-- Theorem 12.2.3 in the sign convention of (12.2.5)–(12.2.7).
Every primal cluster point has a KKT multiplier obtained as an actual
limit of a subsequence of the QP multipliers. -/
theorem accumulation (hf : ContDiff ℝ 1 p.objective)
    (hc : ∀ i, ContDiff ℝ 1 (p.constraint i))
    {φ : ℕ → ℕ} {a : X} (hφ : StrictMono φ)
    (hx : Tendsto (r.x ∘ φ) atTop (𝓝 a)) :
    ∃ b : Y, p.IsLagrangeMultiplier a b ∧
      ∃ j : ℕ → ℕ, StrictMono j ∧ Tendsto (r.u ∘ (φ ∘ j)) atTop (𝓝 b) := by
  obtain ⟨b,j,hj,hu⟩ := r.multiplier_cluster φ
  exact ⟨b,r.joint hf hc (hφ.comp hj).tendsto_atTop (hx.comp hj.tendsto_atTop) hu,j,hj,hu⟩

/-- An infinite run with a bounded subsequence must eventually meet
any positive stopping tolerance at arbitrarily late iterations. -/
theorem small_directions (hf : ContDiff ℝ 1 p.objective)
    (hc : ∀ i, ContDiff ℝ 1 (p.constraint i))
    {s : Set X} (hs : Bornology.IsBounded s) (hx : ∃ᶠ k in atTop, r.x k ∈ s)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ᶠ k in atTop, ‖r.d k‖ ≤ ε := by
  obtain ⟨a, _, φ, hφ, ha⟩ := tendsto_subseq_of_frequently_bounded hs hx
  have hd := r.directions hf hc hφ.tendsto_atTop ha
  intro hh
  obtain ⟨k,hk,hb⟩ := ((hφ.tendsto_atTop.eventually hh).and
    (hd.norm.eventually (gt_mem_nhds (by simpa using hε : ‖(0:X)‖ < ε)))).exists
  exact hk (le_of_lt hb)

end Run

/-- Sun–Yuan 12.2.3, for every mixture of equalities and inequalities.

The bounds (12.2.16) are on the quadratic forms alone. As a result, the
multipliers refer to the actual derivative of the QP objective. When the
Hessian approximations are symmetric, `pair_iff_of_symm` identifies this
hypothesis with the displayed system (12.2.2)–(12.2.7). Each stage already
minimizes the subproblem by `Stage.solves`. -/
theorem accumulationPoint_isKKTPoint
    (p : StandardPenaltyProblem n m)
    (hf : ContDiff ℝ 1 p.objective) (hc : ∀ i, ContDiff ℝ 1 (p.constraint i))
    (x d : ℕ → X) (B : ℕ → H) (u : ℕ → Y) (α e : ℕ → ℝ)
    {σ δ μ M : ℝ} (hσ : 0 < σ) (hδ : 0 < δ) (hm : 0 < μ) (hM : 0 < M)
    (hB : ∀ k v, μ * ‖v‖^2 ≤ ⟪(B k).toEuclideanLin v,v⟫ ∧
      ⟪(B k).toEuclideanLin v,v⟫ ≤ M * ‖v‖^2)
    (hqp : ∀ k, Pair p (x k) (d k) (B k) (u k)) (hu : ∀ k, ‖(u k).ofLp‖∞ ≤ σ)
    (he : Summable e) (he' : ∀ k, 0 ≤ e k)
    (hs : ∀ k, IsApproximatePenaltyStep (fun z s => p.l1ExactPenalty s z)
      (x k) (d k) σ δ (α k) (e k))
    (hx : ∀ k, x (k+1) = x k + α k • d k)
    {φ : ℕ → ℕ} {a : X} (hφ : StrictMono φ) (ha : Tendsto (x ∘ φ) atTop (𝓝 a)) :
    Tendsto (d ∘ φ) atTop (𝓝 0) ∧
      ∃ b : Y, p.IsLagrangeMultiplier a b ∧
        ∃ j : ℕ → ℕ, StrictMono j ∧ Tendsto (u ∘ (φ ∘ j)) atTop (𝓝 b) := by
  have hl (k : ℕ) (v : X) : μ * ‖v‖^2 ≤ ⟪(B k).symmetricPart.toEuclideanLin v,v⟫ := by
    rw [Matrix.inner_symmetricPart_self]
    exact (hB k v).1
  have hh (k : ℕ) (v : X) : ⟪(B k).symmetricPart.toEuclideanLin v,v⟫ ≤ M * ‖v‖^2 := by
    rw [Matrix.inner_symmetricPart_self]
    exact (hB k v).2
  have hw (k : ℕ) := pair_iff.mp (hqp k)
  let r : Run p :=
    ⟨x, d, fun k => (B k).symmetricPart, u, α, e, σ, δ, μ, M, hσ, hδ, hm, hM,
      fun k => pack.mpr ⟨(hw k).solves (B k).symmetricPart_isSymm hm.le (hl k), hw k⟩, hu,
      fun k => (B k).symmetricPart_isSymm, hl, hh, he, he', hs, hx⟩
  exact ⟨r.directions hf hc hφ.tendsto_atTop ha, r.accumulation hf hc hφ ha⟩

end MixedWilsonHanPowell
