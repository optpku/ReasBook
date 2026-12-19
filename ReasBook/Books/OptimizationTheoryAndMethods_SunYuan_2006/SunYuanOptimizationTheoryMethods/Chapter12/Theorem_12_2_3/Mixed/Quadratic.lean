/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter12.Theorem_12_2_3.Mixed.Blocks
import ReasLib.Analysis.Matrix.SymmetricPart

/-! # KKT with the derivative of the actual quadratic model -/

open Filter Matrix
open scoped Topology RealInnerProductSpace

noncomputable section

namespace MixedWilsonHanPowell

variable {n m : ℕ}

local notation "X" => EuclideanSpace ℝ (Fin n)
local notation "Y" => EuclideanSpace ℝ (Fin m)
local notation "H" => Matrix (Fin n) (Fin n) ℝ

variable {p : StandardPenaltyProblem n m}
    {x d : EuclideanSpace ℝ (Fin n)} {B : Matrix (Fin n) (Fin n) ℝ}
    {u : EuclideanSpace ℝ (Fin m)} {σ : ℝ}

theorem objective_eq (p : StandardPenaltyProblem n m) (x : X) (B : H) :
    (fun v : X => (QP p x B).objective v.ofLp) =
      quadraticObjective B (gradient p.objective x) 0 := by
  funext v
  rw [WilsonHanPowellSubproblem.objective_eq, quadraticObjective_apply, add_zero, add_comm]
  rfl

/-- These are (12.2.2)–(12.2.7) expressed using the derivative of
(12.2.1). They remain well-defined for an arbitrary representation of
the quadratic form. -/
structure Pair (p : StandardPenaltyProblem n m) (x d : X) (B : H) (u : Y) : Prop where
  primal : d.ofLp ∈ QP p x B
  station : HasGradientAt (fun v : X => (QP p x B).objective v.ofLp)
    ((A p x).toEuclideanLin u) d
  dual : ∀ i : Fin m, p.eqCount ≤ i.val → 0 ≤ u i
  slack : ∀ i : Fin m, p.eqCount ≤ i.val → u i * model p x d i = 0

theorem pair_iff : Pair p x d B u ↔ Stage p x d B.symmetricPart u := by
  have h := B.hasGradientAt_quadraticObjective_symmetricPart (gradient p.objective x) 0 d
  rw [← objective_eq, add_comm] at h
  constructor
  · intro z
    exact ⟨(p.mem_wilsonHanPowellSubproblem_iff _ _ _ _ d).mp z.primal,
      h.gradient.symm.trans z.station.gradient,z.dual,z.slack⟩
  · intro z
    rw [z.station] at h
    exact ⟨(p.mem_wilsonHanPowellSubproblem_iff _ _ _ _ d).mpr z.feasible,h,z.dual,z.slack⟩

theorem pair_iff_of_symm (hb : B.IsSymm) : Pair p x d B u ↔ Stage p x d B u := by
  rw [pair_iff,hb.symmetricPart_eq]

theorem Stage.linear_nonneg (h : Stage p x d B u) (v : X)
    (hv : model p x v ∈ p.feasibleConstraintSet) :
    0 ≤ dotProduct ((A p x).toEuclideanLin u) (v-d).ofLp := by
  have hm : 0 ≤ dotProduct (model p x v) u := by
    refine Finset.sum_nonneg fun i _ => ?_
    rcases lt_or_ge i.val p.eqCount with he | hi
    · exact le_of_eq (mul_eq_zero_of_left
        ((p.mem_feasibleConstraintSet_iff _).mp hv |>.1 i he) _).symm
    · exact mul_nonneg ((p.mem_feasibleConstraintSet_iff _).mp hv |>.2 i hi) (h.dual i hi)
  have ht (z : X) : dotProduct (model p x z) u =
      dotProduct (p.constraintMap x) u + dotProduct ((A p x).toEuclideanLin u) z := by
    simp [model, linearizedConstraintValue, toEuclideanLin, toLpLin_apply, mulVec_transpose,
      dotProduct_comm]
    rw [dotProduct_mulVec, dotProduct_comm]
  have ho := h.orthogonal
  rw [ht] at hm ho
  change 0 ≤ dotProduct ((A p x).toEuclideanLin u) (v.ofLp-d.ofLp)
  rw [dotProduct_sub]
  linarith only [ho,hm]

/-- Stationarity at a feasible complementary point suffices to solve
the subproblem. We also retain the quantitative objective separation. -/
theorem Stage.growth (h : Stage p x d B u) (hb : B.IsSymm) {μ : ℝ}
    (hl : ∀ v, μ * ‖v‖^2 ≤ ⟪B.toEuclideanLin v,v⟫)
    (v : X) (hv : model p x v ∈ p.feasibleConstraintSet) :
    (QP p x B).objective d.ofLp + μ/2*‖v-d‖^2 ≤ (QP p x B).objective v.ofLp := by
  have he := quadraticObjective_eq_at_reference_add_gradient_displacement B
    (gradient p.objective x) 0 hb d (v-d)
  rw [add_sub_cancel, gradient_quadraticObjective _ _ _ hb, add_comm (B.toEuclideanLin d),
    h.station, ← objective_eq] at he
  have hh := hl (v-d)
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, toEuclideanLin,
    toLpLin_apply] at hh
  linarith only [he, hh, h.linear_nonneg v hv]

theorem Stage.solves (h : Stage p x d B u) (hb : B.IsSymm) {μ : ℝ}
    (hm : 0 ≤ μ) (hl : ∀ v, μ * ‖v‖^2 ≤ ⟪B.toEuclideanLin v,v⟫) :
    (QP p x B).IsSearchDirection d.ofLp := by
  refine (WilsonHanPowellSubproblem.isSearchDirection_iff_mem_and_forall _ _).mpr
    ⟨(p.mem_wilsonHanPowellSubproblem_iff _ _ _ _ d).mpr h.feasible, fun y hy => ?_⟩
  let v : X := WithLp.toLp 2 y
  have hv : model p x v ∈ p.feasibleConstraintSet :=
    (p.mem_wilsonHanPowellSubproblem_iff _ _ _ _ v).mp hy
  exact (le_add_of_nonneg_right (by positivity)).trans (h.growth hb hl v hv)

end MixedWilsonHanPowell
