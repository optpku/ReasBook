/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter08.Definition_8_1_3
import SunYuanOptimizationTheoryMethods.Chapter08.Definition_8_3_1
import SunYuanOptimizationTheoryMethods.Chapter08.Theorem_8_2_18
import SunYuanOptimizationTheoryMethods.Chapter08.Theorem_8_3_4
import SunYuanOptimizationTheoryMethods.Chapter09.Theorem_9_1_1
import Mathlib.Analysis.Normed.Module.ContinuousInverse

noncomputable section

section Chapter09Theorem913

variable {n me mi : ℕ}

local notation "Point" => EuclideanSpace ℝ (Fin n)
local notation "pointEquiv" => EuclideanSpace.equiv (Fin n) ℝ

-- Domain sampling:
-- * primary domain: quadratic-program local optimality, KKT multipliers, and second-order
--   necessary conditions;
-- * inspected project owners:
--   `QuadraticProgram` from `Definition_9_1_extra_1`,
--   `ConstrainedOptimizationProblem.IsKKTPoint` from `Chapter08.Theorem_8_2_7`,
--   `QuadraticProgram.HasSecondOrderNecessaryCondition` from `Theorem_9_1_1`,
--   and `ConstrainedOptimizationProblem.sequentialNullConstraintDirections` from
--   `Chapter08.Definition_8_3_1`;
-- * best owner abstraction: the matrix-based Chapter 9 owner `QuadraticProgram n me mi`,
--   together with the Chapter 8 KKT owner on `P.toConstrainedOptimizationProblem` and the
--   Chapter 9 second-order owner `P.HasSecondOrderNecessaryCondition`;
-- * source/core/bridge triage:
--   - source-facing item here: Theorem 9.1.3 itself;
--   - core/canonical owners: `P.toConstrainedOptimizationProblem.IsKKTPoint` and
--     `P.HasSecondOrderNecessaryCondition`;
--   - bridge/view: the Euclidean-space transport `pointEquiv`;
-- * primitive data vs derived API:
--   - primitive data already live in the Chapter 9 owner `QuadraticProgram`;
--   - the theorem surface here is derived API over that owner, so the previous duplicate local
--     quadratic-program/KKT/critical-cone packaging is deleted in favor of the canonical owner.

namespace QuadraticProgram

/-- Helper for Chapter09 Theorem 9.1.3: negating ordinary constrained local minimality produces
a sequence of feasible points with strictly smaller objective values and radii shrinking like
`1 / (k + 1)`. -/
lemma existsCounterexampleSequence_of_not_isLocalMinOn
    {f : Point → ℝ} {s : Set Point} {xStar : Point}
    (hxStar : xStar ∈ s) (h_not : ¬ IsLocalMinOn f s xStar) :
    ∃ xSeq : ℕ → Point,
      ∀ k,
        xSeq k ∈ s ∧
          xSeq k ≠ xStar ∧
          ‖xSeq k - xStar‖ ≤ 1 / ((k : ℝ) + 1) ∧
          f (xSeq k) < f xStar := by
  classical
  have h_not_constrained : ¬ IsConstrainedLocalMinOn f s xStar := by
    intro h
    exact h_not h.2
  have h_no_ball :
      ¬ ∃ δ > 0, ∀ x : Point, x ∈ s ∩ Metric.closedBall xStar δ → f xStar ≤ f x := by
    intro h_ball
    exact h_not_constrained
      ((isConstrainedLocalMinOn_iff_exists_forall_mem_closedBall f s xStar).2 ⟨hxStar, h_ball⟩)
  push Not at h_no_ball
  have h_choose :
      ∀ k : ℕ,
        ∃ x : Point,
          x ∈ s ∩ Metric.closedBall xStar (1 / ((k : ℝ) + 1)) ∧
            f x < f xStar := by
    intro k
    have hk_pos : 0 < 1 / ((k : ℝ) + 1) := by
      positivity
    exact h_no_ball (1 / ((k : ℝ) + 1)) hk_pos
  choose xSeq hxSeq using h_choose
  refine ⟨xSeq, ?_⟩
  intro k
  rcases hxSeq k with ⟨hx_mem, hx_lt⟩
  refine ⟨hx_mem.1, ?_, ?_, hx_lt⟩
  · intro hx_eq
    exact lt_irrefl _ (hx_eq ▸ hx_lt)
  · simpa [Metric.mem_closedBall, dist_eq_norm] using hx_mem.2

/-- Helper for Chapter09 Theorem 9.1.3: the displacement from `xStar` to any other feasible
point is already a linearized feasible direction for the Chapter 8 bridge of `P`. -/
lemma sub_mem_linearizedFeasibleDirectionSet_of_feasible
    (P : QuadraticProgram n me mi) {xStar x : Point}
    (hxStar : xStar ∈ P.feasibleSet) (hx : x ∈ P.feasibleSet) :
    pointEquiv (x - xStar) ∈
      P.toConstrainedOptimizationProblem.linearizedFeasibleDirectionSet (pointEquiv xStar) := by
  let problem := P.toConstrainedOptimizationProblem
  let x0 : Fin n → ℝ := pointEquiv xStar
  let d : Fin n → ℝ := pointEquiv (x - xStar)
  have hx0 : x0 ∈ problem := (P.mem_toConstrainedOptimizationProblem_iff xStar).2 hxStar
  have hxfeasible : pointEquiv x ∈ problem := (P.mem_toConstrainedOptimizationProblem_iff x).2 hx
  have h_constraintsBase : problem.HasConstraintGradientsAt x0 :=
    P.toConstrainedOptimizationProblem_hasConstraintGradientsAt xStar
  have h_constraints : problem.HasActiveConstraintGradientsAt x0 :=
    h_constraintsBase.hasActiveConstraintGradientsAt
  rw [problem.mem_linearizedFeasibleDirectionSet_iff_explicit]
  refine ⟨hx0, h_constraints, ?_, ?_⟩
  · intro i hi_eq
    have hi_active : i ∈ problem.activeConstraintIndexSet x0 := by
      exact (problem.mem_activeConstraintIndexSet_iff x0 i).2 (Or.inl hi_eq)
    have hx_eq : pointEquiv x = x0 + 1 • d := by
      calc
        pointEquiv x = pointEquiv (xStar + (1 : ℝ) • (x - xStar)) := by simp
        _ = x0 + 1 • d := by simp [x0, d]
    have hconstraint_eq :
        P.toConstrainedOptimizationProblem.constraint i (pointEquiv xStar + (1 : ℝ) • d) =
          P.toConstrainedOptimizationProblem.constraint i (pointEquiv x) := by
      simpa [x0] using congrArg (P.toConstrainedOptimizationProblem.constraint i) hx_eq.symm
    have hconstraint_x :
        P.toConstrainedOptimizationProblem.constraint i (pointEquiv x) = 0 :=
      ((problem.mem_iff _).1 hxfeasible).1 i hi_eq
    -- Equality constraints are active and remain zero at every feasible comparison point.
    rw [← one_mul (problem.linearizedConstraintPairing x0 d i)]
    rw [← P.constraint_eq_smul_linearizedPairing_of_mem_activeConstraint xStar hxStar hi_active 1 d]
    exact hconstraint_eq.trans hconstraint_x
  · intro i hi_active
    have hi_activeConstraint : i ∈ problem.activeConstraintIndexSet x0 := by
      exact
        (problem.mem_activeConstraintIndexSet_iff x0 i).2
          (Or.inr ((problem.mem_activeIneqIndexSet_iff x0 i).1 hi_active))
    have hx_eq : pointEquiv x = x0 + 1 • d := by
      calc
        pointEquiv x = pointEquiv (xStar + (1 : ℝ) • (x - xStar)) := by simp
        _ = x0 + 1 • d := by simp [x0, d]
    have hconstraint_eq :
        P.toConstrainedOptimizationProblem.constraint i (pointEquiv xStar + (1 : ℝ) • d) =
          P.toConstrainedOptimizationProblem.constraint i (pointEquiv x) := by
      simpa [x0] using congrArg (P.toConstrainedOptimizationProblem.constraint i) hx_eq.symm
    have hconstraint_nonneg :
        0 ≤ P.toConstrainedOptimizationProblem.constraint i (pointEquiv x) := by
      exact
        ((problem.mem_iff _).1 hxfeasible).2 i
          ((problem.mem_activeIneqIndexSet_iff x0 i).1 hi_active).1
    -- Active inequalities stay nonnegative at feasible comparison points, so their pairings do
    -- as well because the constraints are affine.
    rw [← one_mul (problem.linearizedConstraintPairing x0 d i)]
    rw [← P.constraint_eq_smul_linearizedPairing_of_mem_activeConstraint
      xStar hxStar hi_activeConstraint 1 d]
    rw [hconstraint_eq]
    exact hconstraint_nonneg

/-- Helper for Chapter09 Theorem 9.1.3: the exact quadratic-program objective gap splits into
the stationary first-order pairing term and the pure quadratic curvature term. -/
lemma objectiveSub_eq_stationaryPairing_add_halfQuadratic
    (P : QuadraticProgram n me mi) {xStar x : Point} (lamStar : Fin (me + mi) → ℝ)
    (hKKT :
      P.toConstrainedOptimizationProblem.IsKKTPoint (pointEquiv xStar) lamStar) :
    P.objective x - P.objective xStar =
      (∑ i : Fin (me + mi),
        lamStar i *
          P.toConstrainedOptimizationProblem.linearizedConstraintPairing
            (pointEquiv xStar) (pointEquiv (x - xStar)) i) +
        (1 / 2 : ℝ) * inner ℝ (x - xStar) (Matrix.toEuclideanLin P.G (x - xStar)) := by
  let problem := P.toConstrainedOptimizationProblem
  let x0 : Fin n → ℝ := pointEquiv xStar
  let d : Point := x - xStar
  let d0 : Fin n → ℝ := pointEquiv d
  have hObjDiff : DifferentiableAt ℝ problem.objective x0 :=
    P.toConstrainedOptimizationProblem_differentiableAt_objective xStar
  have hConstrDiff : problem.HasConstraintGradientsAt x0 :=
    P.toConstrainedOptimizationProblem_hasConstraintGradientsAt xStar
  have hStationary :
      fderiv ℝ problem.objective x0 d0 =
        ∑ i : Fin (me + mi),
          lamStar i * problem.linearizedConstraintPairing x0 d0 i :=
    ConstrainedOptimizationProblem.stationarity_pairing_eq_weighted_constraint_sum
      hKKT hObjDiff hConstrDiff
  have hFDeriv :
      fderiv ℝ problem.objective x0 d0 =
        dotProduct d (P.G.mulVec xStar) + dotProduct P.g d := by
    -- Rewrite the objective derivative through the transported Euclidean gradient once.
    calc
      fderiv ℝ problem.objective x0 d0
          = fderiv ℝ problem.euclideanObjective (WithLp.toLp 2 x0) (WithLp.toLp 2 d0) := by
              symm
              exact problem.euclideanObjective_fderiv_eq x0 d0
      _ = inner ℝ (WithLp.toLp 2 d0)
            (gradient problem.euclideanObjective (WithLp.toLp 2 x0)) := by
            simpa using
              (inner_gradient_right (𝕜 := ℝ) (f := problem.euclideanObjective)
                (x := WithLp.toLp 2 d0) (y := WithLp.toLp 2 x0)).symm
      _ = inner ℝ d (P.g + Matrix.toEuclideanLin P.G xStar) := by
            simp [problem, x0, d0, d, P.toConstrainedOptimizationProblem_objectiveGradient_eq,
              pointEquiv_toLp]
      _ = dotProduct d (P.G.mulVec xStar) + dotProduct P.g d := by
            rw [inner_add_right]
            calc
              inner ℝ d P.g + inner ℝ d (Matrix.toEuclideanLin P.G xStar)
                  = dotProduct P.g d + dotProduct d (P.G.mulVec xStar) := by
                      have hg :
                          inner ℝ d P.g = dotProduct P.g d := by
                        simpa [dotProduct_comm] using
                          (EuclideanSpace.inner_eq_star_dotProduct d P.g)
                      have hG :
                          inner ℝ d (Matrix.toEuclideanLin P.G xStar) =
                            dotProduct d (P.G.mulVec xStar) := by
                        calc
                          inner ℝ d (Matrix.toEuclideanLin P.G xStar)
                              = dotProduct (Matrix.toEuclideanLin P.G xStar) d := by
                                  simpa using
                                    (EuclideanSpace.inner_eq_star_dotProduct
                                      d (Matrix.toEuclideanLin P.G xStar))
                          _ = dotProduct d (P.G.mulVec xStar) := by
                                rw [dotProduct_comm]
                                rfl
                      rw [hg, hG]
              _ = dotProduct d (P.G.mulVec xStar) + dotProduct P.g d := by
                    ring
  have hCross :
      dotProduct xStar (P.G.mulVec d) = dotProduct d (P.G.mulVec xStar) := by
    -- Symmetry of `G` lets us collapse the two mixed quadratic terms into one.
    have hsymmEq : P.G.transpose = P.G := by
      simpa [Matrix.IsSymm] using P.hG_symm
    have htransposeMul : P.G.mulVec d = P.G.transpose.mulVec d := by
      simpa [hsymmEq] using (rfl : P.G.mulVec d = P.G.mulVec d)
    calc
      dotProduct xStar (P.G.mulVec d) = dotProduct xStar (P.G.transpose.mulVec d) := by
        rw [htransposeMul]
      _ = dotProduct d (P.G.mulVec xStar) := by
        simpa using Matrix.dotProduct_transpose_mulVec (A := P.G) (x := xStar) (y := d)
  have hQuadratic :
      (1 / 2 : ℝ) * dotProduct d (P.G.mulVec d) =
        (1 / 2 : ℝ) * inner ℝ d (Matrix.toEuclideanLin P.G d) := by
    congr 1
    calc
      dotProduct d (P.G.mulVec d) = dotProduct (P.G.mulVec d) d := by
        rw [dotProduct_comm]
      _ = inner ℝ d (Matrix.toEuclideanLin P.G d) := by
        symm
        simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply] using
          (EuclideanSpace.inner_eq_star_dotProduct d (Matrix.toEuclideanLin P.G d))
  have hExpand :
      P.objective x - P.objective xStar =
        (dotProduct d (P.G.mulVec xStar) + dotProduct P.g d) +
          (1 / 2 : ℝ) * dotProduct d (P.G.mulVec d) := by
    -- Expand the quadratic objective at `xStar + d` and use symmetry to merge the mixed terms.
    rw [show x = xStar + d by simp [d], P.objective_eq, P.objective_eq]
    change
      (1 / 2 : ℝ) * dotProduct (xStar.ofLp + d.ofLp) (P.G.mulVec (xStar.ofLp + d.ofLp)) +
          dotProduct P.g.ofLp (xStar.ofLp + d.ofLp) -
        ((1 / 2 : ℝ) * dotProduct xStar.ofLp (P.G.mulVec xStar.ofLp) +
          dotProduct P.g.ofLp xStar.ofLp) =
      (dotProduct d (P.G.mulVec xStar) + dotProduct P.g d) +
        (1 / 2 : ℝ) * dotProduct d (P.G.mulVec d)
    rw [Matrix.mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct, dotProduct_add]
    rw [hCross]
    ring
  -- Assemble the exact gap identity by replacing the derivative pairing with the KKT sum.
  calc
    P.objective x - P.objective xStar
        = (dotProduct d (P.G.mulVec xStar) + dotProduct P.g d) +
            (1 / 2 : ℝ) * dotProduct d (P.G.mulVec d) := hExpand
    _ = fderiv ℝ problem.objective x0 d0 +
          (1 / 2 : ℝ) * dotProduct d (P.G.mulVec d) := by
          rw [hFDeriv]
    _ = (∑ i : Fin (me + mi),
          lamStar i * problem.linearizedConstraintPairing x0 d0 i) +
            (1 / 2 : ℝ) * dotProduct d (P.G.mulVec d) := by
          rw [hStationary]
    _ = (∑ i : Fin (me + mi),
          lamStar i * problem.linearizedConstraintPairing x0 d0 i) +
            (1 / 2 : ℝ) * inner ℝ d (Matrix.toEuclideanLin P.G d) := by
          rw [hQuadratic]
    _ = (∑ i : Fin (me + mi),
          lamStar i *
            P.toConstrainedOptimizationProblem.linearizedConstraintPairing
              (pointEquiv xStar) (pointEquiv (x - xStar)) i) +
            (1 / 2 : ℝ) * inner ℝ (x - xStar) (Matrix.toEuclideanLin P.G (x - xStar)) := by
          simp [problem, x0, d, d0]

/-- Helper for Chapter09 Theorem 9.1.3: every linearized-feasible direction has nonnegative
KKT-weighted linearized-constraint sum because only the positive-active block survives. -/
lemma weightedConstraintPairing_nonneg_of_linearizedFeasibleDirection
    (P : QuadraticProgram n me mi) {xStar d : Point} (lamStar : Fin (me + mi) → ℝ)
    (hKKT :
      P.toConstrainedOptimizationProblem.IsKKTPoint (pointEquiv xStar) lamStar)
    (hd :
      pointEquiv d ∈
        P.toConstrainedOptimizationProblem.linearizedFeasibleDirectionSet (pointEquiv xStar)) :
    0 ≤
      ∑ i : Fin (me + mi),
        lamStar i *
          P.toConstrainedOptimizationProblem.linearizedConstraintPairing
            (pointEquiv xStar) (pointEquiv d) i := by
  classical
  let problem := P.toConstrainedOptimizationProblem
  let x0 : Fin n → ℝ := pointEquiv xStar
  let d0 : Fin n → ℝ := pointEquiv d
  rcases (problem.mem_linearizedFeasibleDirectionSet_iff_explicit x0 d0).1 hd with
    ⟨_, _, h_eq, h_active_nonneg⟩
  let activePos : Finset (Fin (me + mi)) :=
    Finset.univ.filter (fun i ↦ i ∈ problem.positiveActiveIneqIndexSet x0 lamStar)
  have hrewrite :
      ∑ i : Fin (me + mi), lamStar i * problem.linearizedConstraintPairing x0 d0 i =
        Finset.sum activePos (fun i ↦ lamStar i * problem.linearizedConstraintPairing x0 d0 i) := by
  -- Remove every index whose linearized pairing or multiplier vanishes outside the
  -- positive-active inequality block.
    refine (Finset.sum_subset (by
      intro i hi
      simp [activePos]) ?_).symm
    intro i _ hi_not_mem
    have hi_not_pos : i ∉ problem.positiveActiveIneqIndexSet x0 lamStar := by
      simpa [activePos] using hi_not_mem
    have hi_union : i ∈ problem.eqIndices ∪ problem.ineqIndices := by
      change
        i ∈ P.toStandardConstrainedOptimizationProblem.eqIndices ∪
          P.toStandardConstrainedOptimizationProblem.ineqIndices
      rw [P.toStandardConstrainedOptimizationProblem.eqIndices_union_ineqIndices]
      simp
    rcases hi_union with hi_eq | hi_ineq
    · rw [h_eq i hi_eq, mul_zero]
    · rw [hKKT.multiplier_eq_zero_of_not_mem_positiveActiveIneqIndexSet hi_ineq hi_not_pos, zero_mul]
  rw [hrewrite]
  -- Each positive-active summand is a product of two nonnegative factors.
  refine Finset.sum_nonneg ?_
  intro i hi
  have hi_pos : i ∈ problem.positiveActiveIneqIndexSet x0 lamStar := by
    simpa using Finset.mem_filter.mp hi |>.2
  have hi_active :
      i ∈ problem.activeIneqIndexSet x0 :=
    (problem.mem_positiveActiveIneqIndexSet_iff x0 lamStar i).1 hi_pos |>.1
  have hlam_nonneg : 0 ≤ lamStar i :=
    (problem.mem_positiveActiveIneqIndexSet_iff x0 lamStar i).1 hi_pos |>.2 |>.le
  exact mul_nonneg hlam_nonneg (h_active_nonneg i hi_active)

/-- Helper for Chapter09 Theorem 9.1.3: the positive-active part of the KKT-weighted
linearized-constraint sum is nonnegative for every feasible displacement from `xStar`. -/
lemma weightedConstraintPairing_nonneg_of_feasibleDisplacement
    (P : QuadraticProgram n me mi) {xStar x : Point} (lamStar : Fin (me + mi) → ℝ)
    (hxStar : xStar ∈ P.feasibleSet) (hx : x ∈ P.feasibleSet)
    (hKKT :
      P.toConstrainedOptimizationProblem.IsKKTPoint (pointEquiv xStar) lamStar) :
    0 ≤
      ∑ i : Fin (me + mi),
        lamStar i *
          P.toConstrainedOptimizationProblem.linearizedConstraintPairing
            (pointEquiv xStar) (pointEquiv (x - xStar)) i := by
  classical
  let problem := P.toConstrainedOptimizationProblem
  let x0 : Fin n → ℝ := pointEquiv xStar
  let d : Fin n → ℝ := pointEquiv (x - xStar)
  have hd :
      d ∈ problem.linearizedFeasibleDirectionSet x0 :=
    P.sub_mem_linearizedFeasibleDirectionSet_of_feasible hxStar hx
  rcases (problem.mem_linearizedFeasibleDirectionSet_iff_explicit x0 d).1 hd with
    ⟨_, _, h_eq, h_active_nonneg⟩
  let activePos : Finset (Fin (me + mi)) :=
    Finset.univ.filter (fun i ↦ i ∈ problem.positiveActiveIneqIndexSet x0 lamStar)
  have hrewrite :
      ∑ i : Fin (me + mi), lamStar i * problem.linearizedConstraintPairing x0 d i =
        Finset.sum activePos (fun i ↦ lamStar i * problem.linearizedConstraintPairing x0 d i) := by
    -- Remove the indices whose terms vanish by equality feasibility or KKT multiplier support.
    refine (Finset.sum_subset (by
      intro i hi
      simp [activePos]) ?_).symm
    intro i _ hi_not_mem
    have hi_not_pos : i ∉ problem.positiveActiveIneqIndexSet x0 lamStar := by
      simpa [activePos] using hi_not_mem
    have hi_union : i ∈ problem.eqIndices ∪ problem.ineqIndices := by
      change
        i ∈ P.toStandardConstrainedOptimizationProblem.eqIndices ∪
          P.toStandardConstrainedOptimizationProblem.ineqIndices
      rw [P.toStandardConstrainedOptimizationProblem.eqIndices_union_ineqIndices]
      simp
    rcases hi_union with hi_eq | hi_ineq
    · rw [h_eq i hi_eq, mul_zero]
    · rw [hKKT.multiplier_eq_zero_of_not_mem_positiveActiveIneqIndexSet hi_ineq hi_not_pos, zero_mul]
  -- After restricting to positive-active indices, each surviving summand is a product of two
  -- nonnegative terms.
  rw [hrewrite]
  refine Finset.sum_nonneg ?_
  intro i hi
  have hi_pos : i ∈ problem.positiveActiveIneqIndexSet x0 lamStar := by
    simpa [activePos] using hi
  have hi_active :
      i ∈ problem.activeIneqIndexSet x0 :=
    (problem.mem_positiveActiveIneqIndexSet_iff x0 lamStar i).1 hi_pos |>.1
  have hlam_nonneg : 0 ≤ lamStar i :=
    (problem.mem_positiveActiveIneqIndexSet_iff x0 lamStar i).1 hi_pos |>.2 |>.le
  exact mul_nonneg hlam_nonneg (h_active_nonneg i hi_active)

/-- Helper for Chapter09 Theorem 9.1.3: if a feasible comparison point keeps every inequality
active at `xStar` equal to zero, then the displacement lies in the Chapter 8 null-direction set,
so the exact quadratic gap is already nonnegative by SONC. -/
lemma objective_le_of_feasible_of_activeIneq_eq_of_secondOrderNecessaryCondition
    (P : QuadraticProgram n me mi) {xStar x : Point} (lamStar : Fin (me + mi) → ℝ)
    (hxStar : xStar ∈ P.feasibleSet) (hx : x ∈ P.feasibleSet)
    (hActiveEq :
      ∀ i ∈ P.toConstrainedOptimizationProblem.activeIneqIndexSet (pointEquiv xStar),
        P.toConstrainedOptimizationProblem.constraint i (pointEquiv x) = 0)
    (hKKT :
      P.toConstrainedOptimizationProblem.IsKKTPoint (pointEquiv xStar) lamStar)
    (hSONC : P.HasSecondOrderNecessaryCondition xStar lamStar) :
    P.objective xStar ≤ P.objective x := by
  classical
  by_cases hxx : x = xStar
  · -- The comparison is trivial when the feasible point coincides with the base point.
    simpa [hxx]
  let problem := P.toConstrainedOptimizationProblem
  let x0 : Fin n → ℝ := pointEquiv xStar
  let d : Point := x - xStar
  let d0 : Fin n → ℝ := pointEquiv d
  have hd_linearized :
      d0 ∈ problem.linearizedFeasibleDirectionSet x0 :=
    P.sub_mem_linearizedFeasibleDirectionSet_of_feasible hxStar hx
  rcases (problem.mem_linearizedFeasibleDirectionSet_iff_explicit x0 d0).1 hd_linearized with
    ⟨hx0, h_grad, h_eq_pairing, h_active_nonneg⟩
  have hd_nonzero : d0 ≠ 0 := by
    intro hd_zero
    apply hxx
    apply sub_eq_zero.mp
    exact (EuclideanSpace.equiv (Fin n) ℝ).injective hd_zero
  have h_pos_pairing_zero :
      ∀ i ∈ problem.positiveActiveIneqIndexSet x0 lamStar,
        problem.linearizedConstraintPairing x0 d0 i = 0 := by
    intro i hi_pos
    have hi_active :
        i ∈ problem.activeIneqIndexSet x0 :=
      (problem.mem_positiveActiveIneqIndexSet_iff x0 lamStar i).1 hi_pos |>.1
    have hi_constraint :
        i ∈ problem.activeConstraintIndexSet x0 := by
      exact
        (problem.mem_activeConstraintIndexSet_iff x0 i).2 <|
          Or.inr ((problem.mem_activeIneqIndexSet_iff x0 i).1 hi_active)
    have hx_eq : pointEquiv x = x0 + 1 • d0 := by
      calc
        pointEquiv x = pointEquiv (xStar + (1 : ℝ) • d) := by simp [d]
        _ = x0 + 1 • d0 := by simp [x0, d0, d]
    have hconstraint_eq :
        problem.constraint i (x0 + 1 • d0) =
          problem.constraint i (pointEquiv x) := by
      simpa [x0] using congrArg (problem.constraint i) hx_eq.symm
    have hconstraint_eq' :
        problem.constraint i (pointEquiv xStar + (1 : ℝ) • d0) =
          problem.constraint i (pointEquiv x) := by
      simpa [x0] using hconstraint_eq
    -- Active affine inequalities keep their linearized pairing exactly when the comparison point
    -- stays on the same active face.
    rw [← one_mul (problem.linearizedConstraintPairing x0 d0 i)]
    rw [← P.constraint_eq_smul_linearizedPairing_of_mem_activeConstraint
      xStar hxStar hi_constraint 1 d0]
    exact hconstraint_eq'.trans (hActiveEq i hi_active)
  have hd_null :
      d0 ∈ problem.linearizedNullConstraintDirections x0 lamStar := by
    -- Package the active-face comparison as a Chapter 8 null direction.
    rw [problem.mem_linearizedNullConstraintDirections_iff_explicit]
    refine ⟨hx0, h_grad, hd_nonzero, ?_, ?_⟩
    · intro i hi
      rcases hi with hi_eq | hi_pos
      · exact h_eq_pairing i hi_eq
      · exact h_pos_pairing_zero i hi_pos
    · intro i hi
      exact h_active_nonneg i hi.1
  have h_quadratic_nonneg :
      0 ≤ inner ℝ d (Matrix.toEuclideanLin P.G d) := by
    exact hSONC d (by simpa [x0, d0, d] using hd_null)
  have h_weighted_zero :
      ∑ i : Fin (me + mi), lamStar i * problem.linearizedConstraintPairing x0 d0 i = 0 := by
    -- Every surviving KKT-weighted term vanishes on the active-face comparison.
    refine Finset.sum_eq_zero ?_
    intro i _
    have hi_union : i ∈ problem.eqIndices ∪ problem.ineqIndices := by
      change
        i ∈ P.toStandardConstrainedOptimizationProblem.eqIndices ∪
          P.toStandardConstrainedOptimizationProblem.ineqIndices
      rw [P.toStandardConstrainedOptimizationProblem.eqIndices_union_ineqIndices]
      simp
    rcases hi_union with hi_eq | hi_ineq
    · rw [h_eq_pairing i hi_eq, mul_zero]
    · by_cases hi_pos : i ∈ problem.positiveActiveIneqIndexSet x0 lamStar
      · rw [h_pos_pairing_zero i hi_pos, mul_zero]
      · rw [hKKT.multiplier_eq_zero_of_not_mem_positiveActiveIneqIndexSet hi_ineq hi_pos, zero_mul]
  have h_gap :
      P.objective x - P.objective xStar =
        (1 / 2 : ℝ) * inner ℝ d (Matrix.toEuclideanLin P.G d) := by
    -- The exact objective gap loses its first-order term because all active-face pairings vanish.
    rw [P.objectiveSub_eq_stationaryPairing_add_halfQuadratic
      (xStar := xStar) (x := x) lamStar hKKT, h_weighted_zero]
    simp [x0, d, d0]
  have h_gap_nonneg :
      0 ≤ P.objective x - P.objective xStar := by
    rw [h_gap]
    exact mul_nonneg (by norm_num) h_quadratic_nonneg
  linarith

/-- Helper for Chapter09 Theorem 9.1.3: a nonzero linearized-feasible direction whose
KKT-weighted linearized-constraint sum vanishes already lies in the Chapter 8 null-direction
set. -/
lemma mem_linearizedNullConstraintDirections_of_linearizedFeasibleDirection_of_weightedPairing_eq_zero
    (P : QuadraticProgram n me mi) {xStar d : Point} (lamStar : Fin (me + mi) → ℝ)
    (hKKT :
      P.toConstrainedOptimizationProblem.IsKKTPoint (pointEquiv xStar) lamStar)
    (hd :
      pointEquiv d ∈
        P.toConstrainedOptimizationProblem.linearizedFeasibleDirectionSet (pointEquiv xStar))
    (hd_ne : d ≠ 0)
    (hWeighted :
      ∑ i : Fin (me + mi),
        lamStar i *
          P.toConstrainedOptimizationProblem.linearizedConstraintPairing
            (pointEquiv xStar) (pointEquiv d) i = 0) :
    pointEquiv d ∈
      P.toConstrainedOptimizationProblem.linearizedNullConstraintDirections
        (pointEquiv xStar) lamStar := by
  let problem := P.toConstrainedOptimizationProblem
  let x0 : Fin n → ℝ := pointEquiv xStar
  let d0 : Fin n → ℝ := pointEquiv d
  have hObjDiff : DifferentiableAt ℝ problem.objective x0 :=
    P.toConstrainedOptimizationProblem_differentiableAt_objective xStar
  have hConstrDiff : problem.HasConstraintGradientsAt x0 :=
    P.toConstrainedOptimizationProblem_hasConstraintGradientsAt xStar
  have hStationary :
      fderiv ℝ problem.objective x0 d0 =
        ∑ i : Fin (me + mi),
          lamStar i * problem.linearizedConstraintPairing x0 d0 i :=
    ConstrainedOptimizationProblem.stationarity_pairing_eq_weighted_constraint_sum
      hKKT hObjDiff hConstrDiff
  have hd0_ne : d0 ≠ 0 := by
    intro hd0_zero
    exact hd_ne ((EuclideanSpace.equiv (Fin n) ℝ).injective hd0_zero)
  have hObjective_nonpos : fderiv ℝ problem.objective x0 d0 ≤ 0 := by
    -- The vanished weighted sum turns the objective pairing into `0`.
    calc
      fderiv ℝ problem.objective x0 d0
          = ∑ i : Fin (me + mi), lamStar i * problem.linearizedConstraintPairing x0 d0 i :=
            hStationary
      _ = 0 := hWeighted
      _ ≤ 0 := le_rfl
  -- Route correction: package the weighted-sum vanishing through the Chapter 8 owner theorem
  -- instead of reopening the positive-active term-by-term argument locally.
  exact
    ConstrainedOptimizationProblem.mem_linearizedNullConstraintDirections_of_linearizedFeasible_of_objective_pairing_nonpos
      problem x0 d0 lamStar hKKT hObjDiff hConstrDiff hd hd0_ne hObjective_nonpos

/-- Helper for Chapter09 Theorem 9.1.3: once a nonzero linearized-feasible direction has zero
KKT-weighted linearized pairing, the Chapter 9 SONC applies directly to its quadratic term. -/
lemma quadraticNonneg_of_linearizedFeasibleDirection_of_weightedPairing_eq_zero
    (P : QuadraticProgram n me mi) {xStar d : Point} (lamStar : Fin (me + mi) → ℝ)
    (hKKT :
      P.toConstrainedOptimizationProblem.IsKKTPoint (pointEquiv xStar) lamStar)
    (hSONC : P.HasSecondOrderNecessaryCondition xStar lamStar)
    (hd :
      pointEquiv d ∈
        P.toConstrainedOptimizationProblem.linearizedFeasibleDirectionSet (pointEquiv xStar))
    (hd_ne : d ≠ 0)
    (hWeighted :
      ∑ i : Fin (me + mi),
        lamStar i *
          P.toConstrainedOptimizationProblem.linearizedConstraintPairing
            (pointEquiv xStar) (pointEquiv d) i = 0) :
    0 ≤ inner ℝ d (Matrix.toEuclideanLin P.G d) := by
  have hdNull :
      pointEquiv d ∈
        P.toConstrainedOptimizationProblem.linearizedNullConstraintDirections
          (pointEquiv xStar) lamStar :=
    P.mem_linearizedNullConstraintDirections_of_linearizedFeasibleDirection_of_weightedPairing_eq_zero
      lamStar hKKT hd hd_ne hWeighted
  -- The second-order condition is now exactly the source quadratic nonnegativity on `G(xStar, λ*)`.
  exact hSONC d (by simpa using hdNull)

/-- Helper for Chapter09 Theorem 9.1.3: the KKT-weighted linearized-constraint sum scales
linearly with the direction. -/
lemma weightedConstraintPairing_smul
    (P : QuadraticProgram n me mi) {xStar d : Point} (lamStar : Fin (me + mi) → ℝ)
    (t : ℝ) :
    (∑ i : Fin (me + mi),
      lamStar i *
        P.toConstrainedOptimizationProblem.linearizedConstraintPairing
          (pointEquiv xStar) (pointEquiv (t • d)) i) =
      t *
        ∑ i : Fin (me + mi),
          lamStar i *
            P.toConstrainedOptimizationProblem.linearizedConstraintPairing
              (pointEquiv xStar) (pointEquiv d) i := by
  let problem := P.toConstrainedOptimizationProblem
  -- Expand the linearized pairings once and pull the common scalar outside the finite sum.
  calc
    (∑ i : Fin (me + mi),
      lamStar i * problem.linearizedConstraintPairing
        (pointEquiv xStar) (pointEquiv (t • d)) i) =
        ∑ i : Fin (me + mi),
          t * (lamStar i * problem.linearizedConstraintPairing
            (pointEquiv xStar) (pointEquiv d) i) := by
          refine Finset.sum_congr rfl ?_
          intro i hi
          simp [ConstrainedOptimizationProblem.linearizedConstraintPairing_eq, mul_assoc,
            mul_left_comm, mul_comm]
    _ =
        t *
          ∑ i : Fin (me + mi),
            lamStar i * problem.linearizedConstraintPairing
              (pointEquiv xStar) (pointEquiv d) i := by
          rw [Finset.mul_sum]

/-- Helper for Chapter09 Theorem 9.1.3: the quadratic form `d ↦ dᵀ G d` is homogeneous of
degree two. -/
lemma quadraticForm_smul
    (P : QuadraticProgram n me mi) (d : Point) (t : ℝ) :
    inner ℝ (t • d) (Matrix.toEuclideanLin P.G (t • d)) =
      t ^ (2 : ℕ) * inner ℝ d (Matrix.toEuclideanLin P.G d) := by
  -- Bilinearity of the inner product and linearity of `Matrix.toEuclideanLin` isolate `t²`.
  calc
    inner ℝ (t • d) (Matrix.toEuclideanLin P.G (t • d))
        = inner ℝ (t • d) (t • Matrix.toEuclideanLin P.G d) := by
            simp
    _ = t * (t * inner ℝ d (Matrix.toEuclideanLin P.G d)) := by
          rw [real_inner_smul_left, real_inner_smul_right]
    _ = t ^ (2 : ℕ) * inner ℝ d (Matrix.toEuclideanLin P.G d) := by
          ring

/-- Helper for Chapter09 Theorem 9.1.3: linearized-feasible directions stay linearized feasible
after scaling by a nonnegative scalar. -/
lemma smul_mem_linearizedFeasibleDirectionSet
    (P : QuadraticProgram n me mi) {xStar d : Point}
    (hd :
      pointEquiv d ∈
        P.toConstrainedOptimizationProblem.linearizedFeasibleDirectionSet (pointEquiv xStar))
    {t : ℝ} (ht : 0 ≤ t) :
    pointEquiv (t • d) ∈
      P.toConstrainedOptimizationProblem.linearizedFeasibleDirectionSet (pointEquiv xStar) := by
  let problem := P.toConstrainedOptimizationProblem
  rcases (problem.mem_linearizedFeasibleDirectionSet_iff_explicit
      (pointEquiv xStar) (pointEquiv d)).1 hd with ⟨hx0, hgrad, heq, hineq⟩
  -- Route correction: keep the scaling argument inside the canonical Chapter 8 owner instead of
  -- rebuilding a separate cone API.
  rw [problem.mem_linearizedFeasibleDirectionSet_iff_explicit]
  refine ⟨hx0, hgrad, ?_, ?_⟩
  · intro i hi
    have hzero :
        (fderiv ℝ (problem.constraint i) (pointEquiv xStar)) (pointEquiv d) = 0 := by
      simpa [ConstrainedOptimizationProblem.linearizedConstraintPairing_eq] using heq i hi
    rw [ConstrainedOptimizationProblem.linearizedConstraintPairing_eq, map_smul]
    simp [hzero]
  · intro i hi
    have hpair_nonneg :
        0 ≤ (fderiv ℝ (problem.constraint i) (pointEquiv xStar)) (pointEquiv d) := by
      simpa [ConstrainedOptimizationProblem.linearizedConstraintPairing_eq] using hineq i hi
    rw [ConstrainedOptimizationProblem.linearizedConstraintPairing_eq, map_smul]
    simpa [smul_eq_mul, mul_assoc, mul_left_comm, mul_comm] using smul_nonneg ht hpair_nonneg

/-- Helper for Chapter09 Theorem 9.1.3: on the closed unit ball, the quadratic form
`u ↦ ⟪u, G u⟫` is uniformly bounded by the operator norm of the Euclidean linear map induced by
`G`. -/
lemma abs_quadraticForm_le_opNorm_of_norm_le_one
    (P : QuadraticProgram n me mi) {u : Point} (hu : ‖u‖ ≤ 1) :
    |inner ℝ u (Matrix.toEuclideanLin P.G u)| ≤
      ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin P.G)‖ := by
  let T : Point →L[ℝ] Point := LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin P.G)
  -- Rewrite through the continuous linear map `T` so the operator-norm estimate is available.
  calc
    |inner ℝ u (Matrix.toEuclideanLin P.G u)|
        = |inner ℝ u (T u)| := by
            simp [T]
    _ ≤ ‖u‖ * ‖T u‖ := by
          exact abs_real_inner_le_norm u (T u)
    _ ≤ ‖u‖ * (‖T‖ * ‖u‖) := by
          gcongr
          exact T.le_opNorm u
    _ = ‖T‖ * ‖u‖ ^ (2 : ℕ) := by
          ring
    _ ≤ ‖T‖ := by
          have hu_sq : ‖u‖ ^ (2 : ℕ) ≤ 1 := by
            have hu_nonneg : 0 ≤ ‖u‖ := norm_nonneg u
            nlinarith [hu, hu_nonneg]
          simpa using mul_le_mul_of_nonneg_left hu_sq (norm_nonneg T)

/-- Helper for Chapter09 Theorem 9.1.3: if every unit linearized-feasible direction has
nonzero KKT-weighted pairing, then compactness of the unit slice gives a uniform positive lower
bound for that pairing. -/
lemma positiveActivePairing_pos_inf_of_unitSlice_no_zero
    (P : QuadraticProgram n me mi) (xStar : Point) (lamStar : Fin (me + mi) → ℝ)
    (hKKT :
      P.toConstrainedOptimizationProblem.IsKKTPoint (pointEquiv xStar) lamStar)
    (hnozero :
      ∀ u : Point,
        ‖u‖ = 1 →
        pointEquiv u ∈
          P.toConstrainedOptimizationProblem.linearizedFeasibleDirectionSet (pointEquiv xStar) →
          (∑ i : Fin (me + mi),
            lamStar i *
              P.toConstrainedOptimizationProblem.linearizedConstraintPairing
                (pointEquiv xStar) (pointEquiv u) i) ≠
            0) :
    ∃ m > 0,
      ∀ u : Point,
        ‖u‖ = 1 →
        pointEquiv u ∈
          P.toConstrainedOptimizationProblem.linearizedFeasibleDirectionSet (pointEquiv xStar) →
          m ≤
            ∑ i : Fin (me + mi),
              lamStar i *
                P.toConstrainedOptimizationProblem.linearizedConstraintPairing
                  (pointEquiv xStar) (pointEquiv u) i := by
  classical
  let problem := P.toConstrainedOptimizationProblem
  let pairing : Fin (me + mi) → Point → ℝ :=
    fun i u ↦
      problem.linearizedConstraintPairing (pointEquiv xStar) (pointEquiv u) i
  let weighted : Point → ℝ :=
    fun u ↦ ∑ i : Fin (me + mi), lamStar i * pairing i u
  let sphereSet : Set Point := {u | ‖u‖ = 1}
  let linearSet : Set Point :=
    {u | pointEquiv u ∈ problem.linearizedFeasibleDirectionSet (pointEquiv xStar)}
  let slice : Set Point := sphereSet ∩ linearSet
  have hsphereCompact : IsCompact sphereSet := by
    -- The unit sphere is compact in finite-dimensional Euclidean space.
    have hsphereEq : sphereSet = Metric.sphere (0 : Point) (1 : ℝ) := by
      ext u
      simp [sphereSet, Metric.mem_sphere, dist_eq_norm]
    rw [hsphereEq]
    exact isCompact_sphere (0 : Point) (1 : ℝ)
  have hx0 : pointEquiv xStar ∈ problem := hKKT.feasible
  have hgrad :
      problem.HasActiveConstraintGradientsAt (pointEquiv xStar) := by
    have hfull : problem.HasConstraintGradientsAt (pointEquiv xStar) :=
      P.toConstrainedOptimizationProblem_hasConstraintGradientsAt xStar
    exact hfull.hasActiveConstraintGradientsAt
  have hpairing_cont (i : Fin (me + mi)) : Continuous (pairing i) := by
    -- Each linearized pairing is evaluation of a fixed continuous linear functional.
    dsimp [pairing]
    exact
      (fderiv ℝ (problem.constraint i) (pointEquiv xStar)).continuous.comp
        (EuclideanSpace.equiv (Fin n) ℝ).continuous
  have heqClosed :
      IsClosed {u : Point | ∀ i ∈ problem.eqIndices, pairing i u = 0} := by
    have hclosed :
        IsClosed (⋂ i ∈ problem.eqIndices, {u : Point | pairing i u = 0}) := by
      exact isClosed_biInter fun i _ ↦ isClosed_eq (hpairing_cont i) continuous_const
    have hEq :
        {u : Point | ∀ i ∈ problem.eqIndices, pairing i u = 0} =
          ⋂ i ∈ problem.eqIndices, {u : Point | pairing i u = 0} := by
      ext u
      simp
    rw [hEq]
    exact hclosed
  have hineqClosed :
      IsClosed {u : Point | ∀ i ∈ problem.activeIneqIndexSet (pointEquiv xStar), 0 ≤ pairing i u} := by
    have hclosed :
        IsClosed
          (⋂ i ∈ problem.activeIneqIndexSet (pointEquiv xStar), {u : Point | 0 ≤ pairing i u}) := by
      exact isClosed_biInter fun i _ ↦ isClosed_Ici.preimage (hpairing_cont i)
    have hEq :
        {u : Point | ∀ i ∈ problem.activeIneqIndexSet (pointEquiv xStar), 0 ≤ pairing i u} =
          ⋂ i ∈ problem.activeIneqIndexSet (pointEquiv xStar), {u : Point | 0 ≤ pairing i u} := by
      ext u
      simp
    rw [hEq]
    exact hclosed
  have hlinearClosed : IsClosed linearSet := by
    -- At a KKT point, linearized feasibility is exactly the finite family of equality and
    -- active-inequality pairing conditions.
    have hEq :
        linearSet =
          {u : Point | ∀ i ∈ problem.eqIndices, pairing i u = 0} ∩
            {u : Point | ∀ i ∈ problem.activeIneqIndexSet (pointEquiv xStar), 0 ≤ pairing i u} := by
      ext u
      constructor
      · intro hu
        rcases (problem.mem_linearizedFeasibleDirectionSet_iff_explicit
            (pointEquiv xStar) (pointEquiv u)).1 hu with
          ⟨_, _, heq, hineq⟩
        exact ⟨heq, hineq⟩
      · intro hu
        rcases hu with ⟨heq, hineq⟩
        exact
          (problem.mem_linearizedFeasibleDirectionSet_iff_explicit
            (pointEquiv xStar) (pointEquiv u)).2 ⟨hx0, hgrad, heq, hineq⟩
    rw [hEq]
    exact heqClosed.inter hineqClosed
  have hsliceCompact : IsCompact slice := by
    -- The unit linearized-feasible slice is a closed subset of the compact unit sphere.
    dsimp [slice]
    exact hsphereCompact.inter_right hlinearClosed
  have hweighted_cont : Continuous weighted := by
    -- The weighted pairing is a finite sum of continuous linearized pairings.
    dsimp [weighted]
    fun_prop
  obtain ⟨m, hm_pos, hm_lower⟩ :=
    hsliceCompact.exists_forall_le' hweighted_cont.continuousOn (a := (0 : ℝ)) <| by
      intro u hu
      rcases hu with ⟨hu_norm, hu_linearized⟩
      have hnonneg :
          0 ≤ weighted u := by
        dsimp [weighted]
        simpa [pairing] using
          P.weightedConstraintPairing_nonneg_of_linearizedFeasibleDirection
            (xStar := xStar) (d := u) lamStar hKKT hu_linearized
      -- The branch assumption upgrades nonnegativity on the compact slice to strict positivity.
      exact lt_of_le_of_ne hnonneg (Ne.symm (hnozero u hu_norm hu_linearized))
  refine ⟨m, hm_pos, ?_⟩
  intro u hu_norm hu_linearized
  exact hm_lower u ⟨hu_norm, hu_linearized⟩

/-- Helper for Chapter09 Theorem 9.1.3: on the unit sphere, the quadratic form changes at most
linearly with the distance between the two directions. -/
lemma abs_quadraticForm_sub_le_two_mul_opNorm_mul_dist_of_unit
    (P : QuadraticProgram n me mi) {u v : Point}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    |inner ℝ u (Matrix.toEuclideanLin P.G u) -
        inner ℝ v (Matrix.toEuclideanLin P.G v)| ≤
      (2 * ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin P.G)‖) * ‖u - v‖ := by
  let T : Point →L[ℝ] Point := LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin P.G)
  have hu_le : ‖u‖ ≤ 1 := by simpa [hu]
  have hv_le : ‖v‖ ≤ 1 := by simpa [hv]
  have hsplit :
      inner ℝ u (Matrix.toEuclideanLin P.G u) -
          inner ℝ v (Matrix.toEuclideanLin P.G v) =
        inner ℝ (u - v) (T u) + inner ℝ v (T (u - v)) := by
    -- Split the quadratic-form difference into two bilinear pieces.
    calc
      inner ℝ u (Matrix.toEuclideanLin P.G u) -
          inner ℝ v (Matrix.toEuclideanLin P.G v) =
        (inner ℝ u (T u) - inner ℝ v (T u)) +
          (inner ℝ v (T u) - inner ℝ v (T v)) := by
            simp [T]
      _ = inner ℝ (u - v) (T u) + (inner ℝ v (T u) - inner ℝ v (T v)) := by
            rw [inner_sub_left]
      _ = inner ℝ (u - v) (T u) + inner ℝ v (T (u - v)) := by
            rw [map_sub, inner_sub_right]
  -- Control each bilinear piece separately by the operator norm of `T`.
  calc
    |inner ℝ u (Matrix.toEuclideanLin P.G u) -
        inner ℝ v (Matrix.toEuclideanLin P.G v)|
        = |inner ℝ (u - v) (T u) + inner ℝ v (T (u - v))| := by
            rw [hsplit]
    _ ≤ |inner ℝ (u - v) (T u)| + |inner ℝ v (T (u - v))| := by
          exact abs_add_le _ _
    _ ≤ ‖u - v‖ * ‖T u‖ + ‖v‖ * ‖T (u - v)‖ := by
          gcongr
          · exact abs_real_inner_le_norm (u - v) (T u)
          · exact abs_real_inner_le_norm v (T (u - v))
    _ ≤ ‖u - v‖ * (‖T‖ * ‖u‖) + ‖v‖ * (‖T‖ * ‖u - v‖) := by
          gcongr
          · exact T.le_opNorm u
          · exact T.le_opNorm (u - v)
    _ ≤ ‖u - v‖ * (‖T‖ * 1) + 1 * (‖T‖ * ‖u - v‖) := by
          have hleft :
              ‖u - v‖ * (‖T‖ * ‖u‖) ≤ ‖u - v‖ * (‖T‖ * 1) := by
            gcongr
          have hright :
              ‖v‖ * (‖T‖ * ‖u - v‖) ≤ 1 * (‖T‖ * ‖u - v‖) := by
            gcongr
          exact add_le_add hleft hright
    _ = (2 * ‖T‖) * ‖u - v‖ := by
          nlinarith

/-- Helper for Chapter09 Theorem 9.1.3: if a unit reference direction already has nonnegative
quadratic value, then any other unit direction can only have negative quadratic value in
proportion to its distance from that reference. -/
lemma quadraticFormNeg_le_mul_dist_of_unit_nonneg_reference
    (P : QuadraticProgram n me mi) :
    ∃ L ≥ 0,
      ∀ u v : Point,
        ‖u‖ = 1 →
        ‖v‖ = 1 →
        0 ≤ inner ℝ v (Matrix.toEuclideanLin P.G v) →
        - inner ℝ u (Matrix.toEuclideanLin P.G u) ≤ L * ‖u - v‖ := by
  let L : ℝ := 2 * ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin P.G)‖
  refine ⟨L, by positivity, ?_⟩
  intro u v hu hv hv_nonneg
  have habs :
      |inner ℝ v (Matrix.toEuclideanLin P.G v) -
          inner ℝ u (Matrix.toEuclideanLin P.G u)| ≤
        L * ‖u - v‖ := by
    simpa [L, abs_sub_comm] using
      P.abs_quadraticForm_sub_le_two_mul_opNorm_mul_dist_of_unit (u := u) (v := v) hu hv
  have hsub :
      inner ℝ v (Matrix.toEuclideanLin P.G v) -
          inner ℝ u (Matrix.toEuclideanLin P.G u) ≤
        L * ‖u - v‖ := (abs_le.mp habs).2
  -- The nonnegative reference value lets us discard `q(v)` and keep only the negative part of `q(u)`.
  linarith

/-- Helper for Chapter09 Theorem 9.1.3: the unit weighted-zero slice of linearized-feasible
directions is compact. -/
lemma isCompact_unitWeightedZeroSlice
    (P : QuadraticProgram n me mi) (xStar : Point) (lamStar : Fin (me + mi) → ℝ)
    (hKKT :
      P.toConstrainedOptimizationProblem.IsKKTPoint (pointEquiv xStar) lamStar) :
    IsCompact
      {u : Point |
          ‖u‖ = 1 ∧
            pointEquiv u ∈
              P.toConstrainedOptimizationProblem.linearizedFeasibleDirectionSet
                (pointEquiv xStar) ∧
            (∑ i : Fin (me + mi),
              lamStar i *
                P.toConstrainedOptimizationProblem.linearizedConstraintPairing
                  (pointEquiv xStar) (pointEquiv u) i) = 0} := by
  let problem := P.toConstrainedOptimizationProblem
  let pairing : Fin (me + mi) → Point → ℝ :=
    fun i u ↦
      problem.linearizedConstraintPairing (pointEquiv xStar) (pointEquiv u) i
  let weighted : Point → ℝ :=
    fun u ↦ ∑ i : Fin (me + mi), lamStar i * pairing i u
  let sphereSet : Set Point := {u | ‖u‖ = 1}
  let linearSet : Set Point :=
    {u | pointEquiv u ∈ problem.linearizedFeasibleDirectionSet (pointEquiv xStar)}
  let zeroSet : Set Point := {u | weighted u = 0}
  have hsphereCompact : IsCompact sphereSet := by
    -- The unit sphere is compact in finite-dimensional Euclidean space.
    have hsphereEq : sphereSet = Metric.sphere (0 : Point) (1 : ℝ) := by
      ext u
      simp [sphereSet, Metric.mem_sphere, dist_eq_norm]
    rw [hsphereEq]
    exact isCompact_sphere (0 : Point) (1 : ℝ)
  have hgrad :
      problem.HasActiveConstraintGradientsAt (pointEquiv xStar) := by
    have hfull : problem.HasConstraintGradientsAt (pointEquiv xStar) :=
      P.toConstrainedOptimizationProblem_hasConstraintGradientsAt xStar
    exact hfull.hasActiveConstraintGradientsAt
  have hpairing_cont (i : Fin (me + mi)) : Continuous (pairing i) := by
    -- Each pairing is evaluation of a fixed continuous linear functional after the Euclidean
    -- coordinate transport.
    dsimp [pairing]
    exact
      (fderiv ℝ (problem.constraint i) (pointEquiv xStar)).continuous.comp
        (EuclideanSpace.equiv (Fin n) ℝ).continuous
  have heqClosed :
      IsClosed {u : Point | ∀ i ∈ problem.eqIndices, pairing i u = 0} := by
    have hclosed :
        IsClosed (⋂ i ∈ problem.eqIndices, {u : Point | pairing i u = 0}) := by
      exact isClosed_biInter fun i _ ↦ isClosed_eq (hpairing_cont i) continuous_const
    have hEq :
        {u : Point | ∀ i ∈ problem.eqIndices, pairing i u = 0} =
          ⋂ i ∈ problem.eqIndices, {u : Point | pairing i u = 0} := by
      ext u
      simp
    rw [hEq]
    exact hclosed
  have hineqClosed :
      IsClosed
        {u : Point | ∀ i ∈ problem.activeIneqIndexSet (pointEquiv xStar), 0 ≤ pairing i u} := by
    have hclosed :
        IsClosed
          (⋂ i ∈ problem.activeIneqIndexSet (pointEquiv xStar), {u : Point | 0 ≤ pairing i u}) := by
      exact isClosed_biInter fun i _ ↦ isClosed_Ici.preimage (hpairing_cont i)
    have hEq :
        {u : Point | ∀ i ∈ problem.activeIneqIndexSet (pointEquiv xStar), 0 ≤ pairing i u} =
          ⋂ i ∈ problem.activeIneqIndexSet (pointEquiv xStar), {u : Point | 0 ≤ pairing i u} := by
      ext u
      simp
    rw [hEq]
    exact hclosed
  have hlinearClosed : IsClosed linearSet := by
    -- Rewrite linearized feasibility into finitely many equality and inequality pairing
    -- conditions so compactness can use closedness.
    have hEq :
        linearSet =
          {u : Point | ∀ i ∈ problem.eqIndices, pairing i u = 0} ∩
            {u : Point | ∀ i ∈ problem.activeIneqIndexSet (pointEquiv xStar), 0 ≤ pairing i u} := by
      ext u
      constructor
      · intro hu
        rcases (problem.mem_linearizedFeasibleDirectionSet_iff_explicit
            (pointEquiv xStar) (pointEquiv u)).1 hu with
          ⟨_, _, heq, hineq⟩
        exact ⟨heq, hineq⟩
      · intro hu
        rcases hu with ⟨heq, hineq⟩
        exact
          (problem.mem_linearizedFeasibleDirectionSet_iff_explicit
            (pointEquiv xStar) (pointEquiv u)).2 ⟨hKKT.feasible, hgrad, heq, hineq⟩
    rw [hEq]
    exact heqClosed.inter hineqClosed
  have hweighted_cont : Continuous weighted := by
    -- The weighted pairing is a finite sum of continuous linear pairings.
    dsimp [weighted]
    fun_prop
  have hzeroClosed : IsClosed zeroSet := by
    -- The weighted-zero condition is a single closed level set.
    dsimp [zeroSet]
    exact isClosed_eq hweighted_cont continuous_const
  have hsliceEq :
      {u : Point |
          ‖u‖ = 1 ∧
            pointEquiv u ∈ problem.linearizedFeasibleDirectionSet (pointEquiv xStar) ∧
            weighted u = 0} =
        sphereSet ∩ linearSet ∩ zeroSet := by
    ext u
    simp [sphereSet, linearSet, zeroSet, and_assoc]
  rw [hsliceEq]
  -- Intersect the compact sphere with the closed linearized-feasible slice and the weighted-zero
  -- level set.
  exact (hsphereCompact.inter_right hlinearClosed).inter_right hzeroClosed

/-- Helper for Chapter09 Theorem 9.1.3: on the linearized-feasible cone, the KKT-weighted
linearized-constraint sum vanishes exactly when every positive-active pairing vanishes. -/
lemma weightedPairing_eq_zero_iff_positiveActivePairings_eq_zero
    (P : QuadraticProgram n me mi) {xStar d : Point} (lamStar : Fin (me + mi) → ℝ)
    (hKKT :
      P.toConstrainedOptimizationProblem.IsKKTPoint (pointEquiv xStar) lamStar)
    (hd :
      pointEquiv d ∈
        P.toConstrainedOptimizationProblem.linearizedFeasibleDirectionSet (pointEquiv xStar)) :
    (∑ i : Fin (me + mi),
      lamStar i *
        P.toConstrainedOptimizationProblem.linearizedConstraintPairing
          (pointEquiv xStar) (pointEquiv d) i) = 0 ↔
      ∀ i ∈
          P.toConstrainedOptimizationProblem.positiveActiveIneqIndexSet
            (pointEquiv xStar) lamStar,
        P.toConstrainedOptimizationProblem.linearizedConstraintPairing
          (pointEquiv xStar) (pointEquiv d) i = 0 := by
  classical
  let problem := P.toConstrainedOptimizationProblem
  let pairing : Fin (me + mi) → ℝ :=
    fun i ↦ problem.linearizedConstraintPairing (pointEquiv xStar) (pointEquiv d) i
  let activePos : Finset (Fin (me + mi)) :=
    Finset.univ.filter (fun i ↦ i ∈ problem.positiveActiveIneqIndexSet (pointEquiv xStar) lamStar)
  rcases (problem.mem_linearizedFeasibleDirectionSet_iff_explicit
      (pointEquiv xStar) (pointEquiv d)).1 hd with
    ⟨_, _, hEqPairing, hActiveNonneg⟩
  have hrewrite :
      (∑ i : Fin (me + mi), lamStar i * pairing i) =
        Finset.sum activePos (fun i ↦ lamStar i * pairing i) := by
    -- Rewrite the weighted sum so only the positive-active indices survive.
    refine (Finset.sum_subset (by
      intro i hi
      simp [activePos]) ?_).symm
    intro i _ hi_not_mem
    have hi_not_pos :
        i ∉ problem.positiveActiveIneqIndexSet (pointEquiv xStar) lamStar := by
      simpa [activePos] using hi_not_mem
    have hi_union : i ∈ problem.eqIndices ∪ problem.ineqIndices := by
      change
        i ∈ P.toStandardConstrainedOptimizationProblem.eqIndices ∪
          P.toStandardConstrainedOptimizationProblem.ineqIndices
      rw [P.toStandardConstrainedOptimizationProblem.eqIndices_union_ineqIndices]
      simp
    rcases hi_union with hi_eq | hi_ineq
    · change
        lamStar i *
            problem.linearizedConstraintPairing (pointEquiv xStar) (pointEquiv d) i =
          0
      rw [hEqPairing i hi_eq, mul_zero]
    · change
        lamStar i *
            problem.linearizedConstraintPairing (pointEquiv xStar) (pointEquiv d) i =
          0
      rw [hKKT.multiplier_eq_zero_of_not_mem_positiveActiveIneqIndexSet hi_ineq hi_not_pos, zero_mul]
  have hterm_nonneg :
      ∀ i ∈ activePos, 0 ≤ lamStar i * pairing i := by
    intro i hi
    have hi_pos :
        i ∈ problem.positiveActiveIneqIndexSet (pointEquiv xStar) lamStar := by
      simpa [activePos] using hi
    have hi_active :
        i ∈ problem.activeIneqIndexSet (pointEquiv xStar) :=
      (problem.mem_positiveActiveIneqIndexSet_iff (pointEquiv xStar) lamStar i).1 hi_pos |>.1
    have hlam_nonneg : 0 ≤ lamStar i :=
      (problem.mem_positiveActiveIneqIndexSet_iff (pointEquiv xStar) lamStar i).1 hi_pos |>.2 |>.le
    exact mul_nonneg hlam_nonneg (hActiveNonneg i hi_active)
  constructor
  · intro hWeighted
    intro i hi_pos
    have hi_mem : i ∈ activePos := by
      simpa [activePos] using hi_pos
    have hterm_zero :
        lamStar i * pairing i = 0 := by
      have hsum_zero : Finset.sum activePos (fun j ↦ lamStar j * pairing j) = 0 := by
        rw [← hrewrite]
        simpa [pairing, problem] using hWeighted
      exact (Finset.sum_eq_zero_iff_of_nonneg hterm_nonneg).1 hsum_zero i hi_mem
    have hlam_ne : lamStar i ≠ 0 := by
      exact ne_of_gt ((problem.mem_positiveActiveIneqIndexSet_iff (pointEquiv xStar) lamStar i).1 hi_pos).2
    exact (mul_eq_zero.mp hterm_zero).resolve_left hlam_ne
  · intro hzero
    -- Once every positive-active pairing vanishes, all other weighted terms already vanish by
    -- equality feasibility or zero multipliers.
    rw [hrewrite]
    refine Finset.sum_eq_zero ?_
    intro i hi
    have hi_pos :
        i ∈ problem.positiveActiveIneqIndexSet (pointEquiv xStar) lamStar := by
      simpa [activePos] using hi
    change
      lamStar i *
          problem.linearizedConstraintPairing (pointEquiv xStar) (pointEquiv d) i =
        0
    rw [hzero i hi_pos, mul_zero]

/-- Helper for Chapter09 Theorem 9.1.3: finitely many strictly positive zero-multiplier active
pairings stay strictly positive in a small neighborhood of the reference direction. -/
lemma zeroMultiplierFaceStable_near_zeroSlicePoint
    (P : QuadraticProgram n me mi) (xStar v0 : Point) (lamStar : Fin (me + mi) → ℝ) :
    ∃ ε > 0,
      ∀ u : Point,
        dist u v0 < ε →
        ∀ i : Fin (me + mi),
          i ∈
            P.toConstrainedOptimizationProblem.activeIneqIndexSet (pointEquiv xStar) →
          lamStar i = 0 →
          0 <
            P.toConstrainedOptimizationProblem.linearizedConstraintPairing
              (pointEquiv xStar) (pointEquiv v0) i →
          0 <
            P.toConstrainedOptimizationProblem.linearizedConstraintPairing
              (pointEquiv xStar) (pointEquiv u) i := by
  classical
  let problem := P.toConstrainedOptimizationProblem
  let pairing : Fin (me + mi) → Point → ℝ :=
    fun i u ↦ problem.linearizedConstraintPairing (pointEquiv xStar) (pointEquiv u) i
  have hpairing_cont (i : Fin (me + mi)) : Continuous (pairing i) := by
    -- Each row pairing is a continuous linear functional evaluated on the Euclidean direction.
    dsimp [pairing]
    exact
      (fderiv ℝ (problem.constraint i) (pointEquiv xStar)).continuous.comp
        (EuclideanSpace.equiv (Fin n) ℝ).continuous
  have hpositive_stable :
      ∀ s : Finset (Fin (me + mi)),
        (∀ i ∈ s, 0 < pairing i v0) →
        ∃ ε > 0, ∀ u : Point, dist u v0 < ε → ∀ i ∈ s, 0 < pairing i u := by
    intro s
    refine Finset.induction_on s ?_ ?_
    · intro _
      refine ⟨1, by norm_num, ?_⟩
      intro u hu i hi
      simpa using hi
    · intro k s hk_not_mem ih hs_pos
      have hk_pos : 0 < pairing k v0 := hs_pos k (by simp)
      have hk_half_pos : 0 < pairing k v0 / 2 := by linarith
      rcases (Metric.continuousAt_iff.1 (hpairing_cont k).continuousAt) (pairing k v0 / 2)
          hk_half_pos with
        ⟨εi, hεi_pos, hεi⟩
      have hs_pos' : ∀ j ∈ s, 0 < pairing j v0 := by
        intro j hj
        exact hs_pos j (by simp [hj])
      rcases ih hs_pos' with ⟨εs, hεs_pos, hεs⟩
      refine ⟨min εi εs, lt_min hεi_pos hεs_pos, ?_⟩
      intro u hu j hj
      rcases Finset.mem_insert.mp hj with rfl | hjs
      · have hu_i : dist u v0 < εi := lt_of_lt_of_le hu (min_le_left _ _)
        have habs :
            |pairing j u - pairing j v0| < pairing j v0 / 2 := by
          simpa [Real.dist_eq] using hεi hu_i
        have habs' := abs_sub_lt_iff.mp habs
        have hhalf_lt : pairing j v0 / 2 < pairing j u := by
          linarith [habs'.2]
        exact lt_trans hk_half_pos hhalf_lt
      · exact hεs u (lt_of_lt_of_le hu (min_le_right _ _)) j hjs
  let face : Finset (Fin (me + mi)) :=
    Finset.univ.filter (fun i ↦
      i ∈ problem.activeIneqIndexSet (pointEquiv xStar) ∧
        lamStar i = 0 ∧
        0 < pairing i v0)
  have hface_pos : ∀ i ∈ face, 0 < pairing i v0 := by
    intro i hi
    exact (Finset.mem_filter.mp hi).2.2.2
  rcases hpositive_stable face hface_pos with ⟨ε, hε_pos, hε⟩
  refine ⟨ε, hε_pos, ?_⟩
  intro u hu i hi_active hi_zero hi_pos
  have hi_face : i ∈ face := by
    refine Finset.mem_filter.mpr ?_
    refine ⟨?_, ?_⟩
    · exact Finset.mem_univ i
    · exact ⟨hi_active, hi_zero, by simpa [pairing] using hi_pos⟩
  exact hε u hu i hi_face

/-- Helper for Chapter09 Theorem 9.1.3: every finite-dimensional continuous linear map has a
uniformly bounded correction from any point to its kernel, with size controlled by the norm of
its image. -/
lemma existsKernelCorrection_of_finiteDimensional
    {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E →L[ℝ] F) :
    ∃ K ≥ 0,
      ∀ x : E,
        ∃ y : E, f y = 0 ∧ ‖x - y‖ ≤ K * ‖f x‖ := by
  let fr : E →L[ℝ] f.range := f.rangeRestrict
  have hfr_surj : Function.Surjective fr := by
    intro z
    rcases z with ⟨z, hz⟩
    rcases hz with ⟨x, rfl⟩
    exact ⟨x, rfl⟩
  have hRight : fr.HasRightInverse := by
    -- Finite-dimensional surjectivity gives a continuous linear right inverse on the range.
    exact ContinuousLinearMap.HasRightInverse.of_surjective_of_finiteDimensional
      (f := fr) hfr_surj
  let rightInverse : f.range →L[ℝ] E :=
    hRight.rightInverse
  refine ⟨‖rightInverse‖, by positivity, ?_⟩
  intro x
  refine ⟨x - rightInverse (fr x), ?_, ?_⟩
  · have hright :
        f (rightInverse (fr x)) = f x := by
      simpa [fr] using
        congrArg Subtype.val
          (hRight.rightInverse_rightInverse (fr x))
    -- The correction subtracts an exact preimage of the current residual in the range of `f`.
    rw [ContinuousLinearMap.map_sub]
    simpa [hright]
  · -- The correction norm is controlled by the operator norm of the chosen right inverse.
    calc
      ‖x - (x - rightInverse (fr x))‖ = ‖rightInverse (fr x)‖ := by simp
      _ ≤ ‖rightInverse‖ * ‖fr x‖ := rightInverse.le_opNorm _
      _ = ‖rightInverse‖ * ‖f x‖ := rfl

/-- Helper for Chapter09 Theorem 9.1.3: a finite family of continuous linear maps on the same
finite-dimensional source has one common kernel-correction constant by summing the
individual finite-dimensional bounds. -/
lemma existsUniformKernelCorrection_of_finiteFamily
    {ι E F : Type*} [Fintype ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : ι → E →L[ℝ] F) :
    ∃ K ≥ 0,
      ∀ i : ι,
        ∀ x : E, ∃ y : E, f i y = 0 ∧ ‖x - y‖ ≤ K * ‖f i x‖ := by
  classical
  choose K hK_nonneg hK using
    fun i : ι => existsKernelCorrection_of_finiteDimensional (f := f i)
  refine ⟨∑ i, K i, Finset.sum_nonneg fun i _ ↦ hK_nonneg i, ?_⟩
  intro i x
  rcases hK i x with ⟨y, hy_zero, hxy_bound⟩
  refine ⟨y, hy_zero, ?_⟩
  have hKi_le : K i ≤ ∑ j, K j := by
    exact Finset.single_le_sum (fun j _ ↦ hK_nonneg j) (by simp)
  calc
    ‖x - y‖ ≤ K i * ‖f i x‖ := hxy_bound
    _ ≤ (∑ j, K j) * ‖f i x‖ := by
          gcongr

/-- Helper for Chapter09 Theorem 9.1.3: scaling by a nonnegative scalar scales the coordinatewise
negative-part norm by the same factor. -/
lemma nonnegativePartNegNorm_smul
    {ι : Type*} [Fintype ι] (a : ℝ) (ha : 0 ≤ a) (x : ι → ℝ) :
    ‖fun i ↦ max (-(a • x) i) 0‖ = a * ‖fun i ↦ max (-(x i)) 0‖ := by
  have hcoord :
      (fun i ↦ max (-(a • x) i) 0) = a • fun i ↦ max (-(x i)) 0 := by
    ext i
    by_cases hxi : 0 ≤ x i
    · have hxneg : -x i ≤ 0 := by linarith
      have hax : 0 ≤ a * x i := mul_nonneg ha hxi
      have haxneg : -(a * x i) ≤ 0 := by linarith
      simp [Pi.smul_apply, hxi, hxneg, hax, haxneg]
    · have hxi_lt : x i < 0 := lt_of_not_ge hxi
      have hxneg_pos : 0 < -x i := by linarith
      have hax_lt : a * x i ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ha hxi_lt.le
      have haxneg_nonneg : 0 ≤ -(a * x i) := by linarith
      simp [Pi.smul_apply, hxi, hxi_lt.le, hax_lt, haxneg_nonneg, max_eq_left, max_eq_right,
        mul_comm, mul_left_comm, mul_assoc]
  -- Rewrite the coordinatewise negative part as a scalar multiple before taking norms.
  calc
    ‖fun i ↦ max (-(a • x) i) 0‖ = ‖a • fun i ↦ max (-(x i)) 0‖ := by rw [hcoord]
    _ = |a| * ‖fun i ↦ max (-(x i)) 0‖ := norm_smul _ _
    _ = a * ‖fun i ↦ max (-(x i)) 0‖ := by rw [abs_of_nonneg ha]

/-- Helper for Chapter09 Theorem 9.1.3: the coordinatewise negative-part norm vanishes exactly
when every coordinate is already nonnegative. -/
lemma nonnegativePartNegNorm_eq_zero_iff
    {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    ‖fun i ↦ max (-(x i)) 0‖ = 0 ↔ ∀ i : ι, 0 ≤ x i := by
  constructor
  · intro hx i
    have hfun : (fun j ↦ max (-(x j)) 0) = 0 := norm_eq_zero.mp hx
    have hi : max (-(x i)) 0 = 0 := by
      simpa using congrFun hfun i
    by_cases hxi : 0 ≤ x i
    · exact hxi
    · have hxi_lt : x i < 0 := lt_of_not_ge hxi
      -- A strictly negative coordinate forces a strictly positive negative part.
      rw [max_eq_left (by linarith)] at hi
      linarith
  · intro hx
    apply norm_eq_zero.mpr
    ext i
    have hneg : -(x i) ≤ 0 := by
      linarith [hx i]
    -- Nonnegative coordinates make the negative-part vector identically zero.
    simp [max_eq_right hneg]

/-- Helper for Chapter09 Theorem 9.1.3: restricting to a subtype of coordinates can only decrease
the coordinatewise negative-part norm. -/
lemma nonnegativePartNegNorm_subtype_le
    {ι : Type*} [Fintype ι] (J : Set ι) [Fintype J] (x : ι → ℝ) :
    ‖fun j : J ↦ max (-(x j.1)) 0‖ ≤ ‖fun i : ι ↦ max (-(x i)) 0‖ := by
  -- Control the restricted norm coordinatewise by the ambient norm, then reassemble with the
  -- product-space `ℓ∞` norm characterization.
  refine
    (pi_norm_le_iff_of_nonneg
      (x := fun j : J ↦ max (-(x j.1)) 0)
      (r := ‖fun i : ι ↦ max (-(x i)) 0‖)
      (by positivity)).2 ?_
  intro j
  simpa using
    (norm_le_pi_norm (fun i : ι ↦ max (-(x i)) 0) j.1)

/-- Helper for Chapter09 Theorem 9.1.3: a unit coordinatewise nonnegative vector has a strictly
positive coordinate. -/
lemma exists_pos_coordinate_of_norm_eq_one_of_nonnegative
    {ι : Type*} [Fintype ι] (z : ι → ℝ)
    (hz_norm : ‖z‖ = 1) (hz_nonneg : ∀ i : ι, 0 ≤ z i) :
    ∃ i : ι, 0 < z i := by
  by_contra hpos
  push Not at hpos
  have hz_zero : z = 0 := by
    ext i
    exact le_antisymm (hpos i) (hz_nonneg i)
  have : ‖z‖ = 0 := by simpa [hz_zero]
  linarith

/-- Helper for Chapter09 Theorem 9.1.3: a unit coordinatewise nonnegative vector has a strictly
positive coordinate, so its zero-face subtype is strictly smaller than the ambient index type. -/
lemma card_zeroFace_lt_of_norm_eq_one_of_nonnegative
    {ι : Type*} [Fintype ι] (z : ι → ℝ)
    (hz_norm : ‖z‖ = 1) (hz_nonneg : ∀ i : ι, 0 ≤ z i) :
    Fintype.card {i : ι // z i = 0} < Fintype.card ι := by
  rcases exists_pos_coordinate_of_norm_eq_one_of_nonnegative z hz_norm hz_nonneg with ⟨i, hi_pos⟩
  -- A strictly positive coordinate cannot belong to the zero face, so the subtype omits `i`.
  exact Fintype.card_subtype_lt (x := i) (by linarith)

universe u

/-- Helper for Chapter09 Theorem 9.1.3: if the unit sphere of a nonzero subspace contains no
coordinatewise nonnegative vector, then compactness forces the negative-part norm to stay
uniformly positive there. -/
lemma positiveNegPartLowerBound_onUnitSphere
    {ι : Type u} [Fintype ι] (S : Submodule ℝ (ι → ℝ))
    (hS_ne_bot : S ≠ ⊥)
    (hno_nonnegative :
      ∀ z : S, ‖z‖ = 1 → ¬ ∀ i : ι, 0 ≤ (z : ι → ℝ) i) :
    ∃ m > 0,
      ∀ u : S, ‖u‖ = 1 → m ≤ ‖fun i ↦ max (-(u : ι → ℝ) i) 0‖ := by
  let sphereSet : Set S := {u | ‖u‖ = 1}
  let negPartNorm : S → ℝ := fun u ↦ ‖fun i ↦ max (-(u : ι → ℝ) i) 0‖
  have hsphereCompact : IsCompact sphereSet := by
    -- Rewrite the unit sphere into the metric-space sphere form so compactness is available.
    have hsphereEq : sphereSet = Metric.sphere (0 : S) (1 : ℝ) := by
      ext u
      simp [sphereSet, Metric.mem_sphere, dist_eq_norm]
    rw [hsphereEq]
    exact isCompact_sphere (0 : S) (1 : ℝ)
  have hnegPartNorm_cont : Continuous negPartNorm := by
    -- Each coordinate contributes continuously to the negative-part vector, so the product norm
    -- is continuous as well.
    have hcoord (i : ι) : Continuous fun u : S ↦ max (-((u : ι → ℝ) i)) 0 := by
      exact
        (continuous_neg.comp ((continuous_apply i).comp continuous_subtype_val)).max
          continuous_const
    dsimp [negPartNorm]
    exact continuous_norm.comp (continuous_pi hcoord)
  rcases (Submodule.ne_bot_iff S).1 hS_ne_bot with ⟨x, hx_mem, hx_ne⟩
  let u0 : S := ⟨‖x‖⁻¹ • x, S.smul_mem _ hx_mem⟩
  have hu0_mem : u0 ∈ sphereSet := by
    -- A nonzero vector can be normalized to produce a point on the unit sphere.
    dsimp [sphereSet, u0]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (norm_nonneg x))]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.2 hx_ne)
  obtain ⟨m, hm_pos, hm_lower⟩ :=
    hsphereCompact.exists_forall_le' hnegPartNorm_cont.continuousOn (a := (0 : ℝ)) <| by
      intro u hu
      have hu_nonzero :
          negPartNorm u ≠ 0 := by
        intro hu_zero
        have hu_nonneg : ∀ i : ι, 0 ≤ (u : ι → ℝ) i :=
          (nonnegativePartNegNorm_eq_zero_iff (x := (u : ι → ℝ))).1 hu_zero
        exact hno_nonnegative u hu hu_nonneg
      exact lt_of_le_of_ne (norm_nonneg _) (Ne.symm hu_nonzero)
  refine ⟨m, hm_pos, ?_⟩
  intro u hu
  exact hm_lower u hu

/-- Helper for Chapter09 Theorem 9.1.3: a unit coordinatewise nonnegative vector is uniformly
positive away from its zero face. -/
lemma zeroFacePositiveLowerBound
    {ι : Type u} [Fintype ι] {S : Submodule ℝ (ι → ℝ)}
    (z : S) (hz_norm : ‖z‖ = 1) (hz_nonneg : ∀ i : ι, 0 ≤ (z : ι → ℝ) i) :
    ∃ c > 0, ∀ i : ι, (z : ι → ℝ) i ≠ 0 → c ≤ (z : ι → ℝ) i := by
  classical
  rcases exists_pos_coordinate_of_norm_eq_one_of_nonnegative (z := (z : ι → ℝ)) hz_norm hz_nonneg with
    ⟨i0, hi0_pos⟩
  let support : Finset ι := Finset.univ.filter fun i ↦ (z : ι → ℝ) i ≠ 0
  have hsupport_nonempty : support.Nonempty := by
    refine ⟨i0, ?_⟩
    simp [support, hi0_pos.ne']
  let values : Finset ℝ := support.image fun i ↦ (z : ι → ℝ) i
  have hvalues_nonempty : values.Nonempty := hsupport_nonempty.image fun i ↦ (z : ι → ℝ) i
  refine ⟨values.min' hvalues_nonempty, ?_, ?_⟩
  · -- The minimum comes from a coordinate in the positive support, so it is strictly positive.
    rcases Finset.mem_image.mp (Finset.min'_mem values hvalues_nonempty) with
      ⟨j, hj_support, hj_value⟩
    have hj_nonzero : (z : ι → ℝ) j ≠ 0 := by
      simpa [support] using (Finset.mem_filter.mp hj_support).2
    have hj_nonneg : 0 ≤ (z : ι → ℝ) j := hz_nonneg j
    have hj_pos : 0 < (z : ι → ℝ) j := lt_of_le_of_ne hj_nonneg (Ne.symm hj_nonzero)
    simpa [hj_value] using hj_pos
  · intro i hi_nonzero
    have hi_mem : (z : ι → ℝ) i ∈ values := by
      refine Finset.mem_image.mpr ?_
      exact ⟨i, by simp [support, hi_nonzero], rfl⟩
    exact Finset.min'_le values ((z : ι → ℝ) i) hi_mem

/-- Helper for Chapter09 Theorem 9.1.3: a unit coordinatewise nonnegative direction reduces the
repair problem to its zero-face coordinates and then lifts the repaired vector back to the full
subspace. -/
lemma subspaceNonnegativeConeRepair_of_unitNonnegative
    {ι : Type u} [Fintype ι] (S : Submodule ℝ (ι → ℝ))
    (hind :
      ∀ {κ : Type u} [Fintype κ] (T : Submodule ℝ (κ → ℝ)),
        Fintype.card κ < Fintype.card ι →
        ∃ K ≥ 0,
          ∀ r : T,
            ∃ s : T,
              (∀ i : κ, 0 ≤ (s : κ → ℝ) i) ∧
              ‖r - s‖ ≤ K * ‖fun i ↦ max (-(r : κ → ℝ) i) 0‖)
    (z : S) (hz_norm : ‖z‖ = 1) (hz_nonneg : ∀ i : ι, 0 ≤ (z : ι → ℝ) i) :
    ∃ K ≥ 0,
      ∀ r : S,
        ∃ s : S,
          (∀ i : ι, 0 ≤ (s : ι → ℝ) i) ∧
          ‖r - s‖ ≤ K * ‖fun i ↦ max (-(r : ι → ℝ) i) 0‖ := by
  classical
  rcases zeroFacePositiveLowerBound z hz_norm hz_nonneg with ⟨c, hc_pos, hc_lower⟩
  let ρ : S →L[ℝ] ({i : ι // (z : ι → ℝ) i = 0} → ℝ) :=
    { toLinearMap :=
        { toFun := fun x j ↦ (x : ι → ℝ) j.1
          map_add' := by
            intro x y
            ext j
            rfl
          map_smul' := by
            intro a x
            ext j
            rfl }
      cont := by
        exact continuous_pi fun j ↦ (continuous_apply j.1).comp continuous_subtype_val }
  have hcard_lt :
      Fintype.card {i : ι // (z : ι → ℝ) i = 0} < Fintype.card ι := by
    simpa using
      card_zeroFace_lt_of_norm_eq_one_of_nonnegative (z := (z : ι → ℝ)) hz_norm hz_nonneg
  rcases hind (T := ρ.range) hcard_lt with ⟨KJ, hKJ_nonneg, hKJ⟩
  let ρrange : S →L[ℝ] ρ.range := ρ.rangeRestrict
  have hρrange_surj : Function.Surjective ρrange := by
    -- Every element of the range has a canonical preimage by unpacking the subtype witness.
    intro q
    rcases q with ⟨q, hq⟩
    rcases hq with ⟨x, rfl⟩
    exact ⟨x, rfl⟩
  let hRight :=
    ContinuousLinearMap.HasRightInverse.of_surjective_of_finiteDimensional
      (f := ρrange) hρrange_surj
  let lift : ρ.range →L[ℝ] S := hRight.rightInverse
  let A : ℝ := ‖lift‖ * KJ
  let K : ℝ := A + c⁻¹ * (1 + A)
  have hA_nonneg : 0 ≤ A := by
    dsimp [A]
    exact mul_nonneg (norm_nonneg lift) hKJ_nonneg
  have hK_nonneg : 0 ≤ K := by
    dsimp [K]
    have hc_inv_nonneg : 0 ≤ c⁻¹ := inv_nonneg.2 hc_pos.le
    positivity
  refine ⟨K, hK_nonneg, ?_⟩
  intro r
  let τ : ℝ := ‖fun i ↦ max (-(r : ι → ℝ) i) 0‖
  have hτ_nonneg : 0 ≤ τ := by
    dsimp [τ]
    exact norm_nonneg _
  rcases hKJ (ρrange r) with ⟨sJ, hsJ_nonneg, hsJ_bound_raw⟩
  have hsJ_bound :
      ‖ρrange r - sJ‖ ≤
        KJ * ‖fun j : {i : ι // (z : ι → ℝ) i = 0} ↦ max (-((r : ι → ℝ) j.1)) 0‖ := by
    -- Unfold the restricted coordinate map so the recursive bound is stated on ambient coordinates.
    simpa [ρrange, ρ] using hsJ_bound_raw
  let δ : S := lift (ρrange r - sJ)
  let y0 : S := r - δ
  have hρy0 : ρrange y0 = sJ := by
    -- The lifted correction exactly replaces the restricted coordinates by the recursive repair.
    calc
      ρrange y0 = ρrange r - ρrange δ := by
        simp [y0]
      _ = ρrange r - (ρrange r - sJ) := by
        rw [hRight.rightInverse_rightInverse]
      _ = sJ := by
        abel
  have hdelta_norm : ‖δ‖ ≤ A * τ := by
    -- The lifted residual is controlled by the operator norm of the chosen right inverse and by
    -- the recursive estimate on the zero face.
    calc
      ‖δ‖ ≤ ‖lift‖ * ‖ρrange r - sJ‖ := lift.le_opNorm _
      _ ≤ ‖lift‖ * (KJ * ‖fun j : {i : ι // (z : ι → ℝ) i = 0} ↦ max (-((r : ι → ℝ) j.1)) 0‖) := by
            gcongr
      _ = A * ‖fun j : {i : ι // (z : ι → ℝ) i = 0} ↦ max (-((r : ι → ℝ) j.1)) 0‖ := by
            dsimp [A]
            ring
      _ ≤ A * τ := by
            gcongr
            exact
              nonnegativePartNegNorm_subtype_le
                (J := {i : ι | (z : ι → ℝ) i = 0}) (x := (r : ι → ℝ))
  have hcoord_bound (i : ι) : |(δ : ι → ℝ) i| ≤ A * τ := by
    simpa using (norm_le_pi_norm (δ : ι → ℝ) i).trans hdelta_norm
  have hr_lower (i : ι) : -τ ≤ (r : ι → ℝ) i := by
    -- Each coordinate is bounded below by minus the sup norm of the negative-part vector.
    have hcoord :
        max (-((r : ι → ℝ) i)) 0 ≤ τ := by
      have hcoord_abs :=
        norm_le_pi_norm (fun j : ι ↦ max (-((r : ι → ℝ) j)) 0) i
      have hcoord_nonneg : 0 ≤ max (-((r : ι → ℝ) i)) 0 := le_max_right _ _
      simpa [τ, abs_of_nonneg hcoord_nonneg] using hcoord_abs
    have : -((r : ι → ℝ) i) ≤ τ := (le_max_left _ _).trans hcoord
    linarith
  have hy0_lower (i : ι) : -((1 + A) * τ) ≤ (y0 : ι → ℝ) i := by
    -- Outside the repaired zero face, the lifted correction can only push a coordinate down by
    -- at most `A * τ`.
    have hδ_upper : (δ : ι → ℝ) i ≤ A * τ := (abs_le.mp (hcoord_bound i)).2
    have hri_lower := hr_lower i
    have : -((1 + A) * τ) ≤ (r : ι → ℝ) i - (δ : ι → ℝ) i := by
      linarith [hri_lower, hδ_upper, hA_nonneg, hτ_nonneg]
    simpa [y0]
  let β : ℝ := c⁻¹ * ((1 + A) * τ)
  let s : S := y0 + β • z
  refine ⟨s, ?_, ?_⟩
  · intro i
    by_cases hzi : (z : ι → ℝ) i = 0
    · -- On the zero face, the recursive repair already produces nonnegative coordinates.
      have hy0_coord :
          (y0 : ι → ℝ) i =
            (sJ : ({i : ι // (z : ι → ℝ) i = 0} → ℝ)) ⟨i, hzi⟩ := by
        have hy0_coord' :=
          congrArg
            (fun q : ρ.range ↦
              ((q : ({i : ι // (z : ι → ℝ) i = 0} → ℝ)) ⟨i, hzi⟩))
            hρy0
        simpa [ρrange, ρ] using hy0_coord'
      have hy0_nonneg : 0 ≤ (y0 : ι → ℝ) i := by
        simpa [hy0_coord] using hsJ_nonneg ⟨i, hzi⟩
      simpa [s, β, hzi] using hy0_nonneg
    · -- Off the zero face, add enough of `z` to dominate the remaining negative drift.
      have hc_le_zi : c ≤ (z : ι → ℝ) i := hc_lower i hzi
      have hc_inv_nonneg : 0 ≤ c⁻¹ := inv_nonneg.2 hc_pos.le
      have hfactor_nonneg : 0 ≤ (1 + A) * τ := by
        positivity
      have hratio : 1 ≤ c⁻¹ * (z : ι → ℝ) i := by
        have hmul := mul_le_mul_of_nonneg_left hc_le_zi hc_inv_nonneg
        simpa [hc_pos.ne', mul_comm, mul_left_comm, mul_assoc] using hmul
      have hz_term : (1 + A) * τ ≤ β * (z : ι → ℝ) i := by
        have hmul :
            (1 : ℝ) * ((1 + A) * τ) ≤ (c⁻¹ * (z : ι → ℝ) i) * ((1 + A) * τ) :=
          mul_le_mul_of_nonneg_right hratio hfactor_nonneg
        calc
          (1 + A) * τ ≤ (c⁻¹ * (z : ι → ℝ) i) * ((1 + A) * τ) := by
            simpa using hmul
          _ = β * (z : ι → ℝ) i := by
            dsimp [β]
            ring
      have hy0i_lower := hy0_lower i
      have : 0 ≤ (y0 : ι → ℝ) i + β * (z : ι → ℝ) i := by
        linarith
      simpa [s] using this
  · have hβ_nonneg : 0 ≤ β := by
      dsimp [β]
      positivity
    have hβ_norm : ‖β • z‖ = c⁻¹ * (1 + A) * τ := by
      -- The cleanup term has the same size as the chosen scalar because `‖z‖ = 1`.
      calc
        ‖β • z‖ = |β| * ‖z‖ := norm_smul _ _
        _ = β * 1 := by rw [abs_of_nonneg hβ_nonneg, hz_norm]
        _ = c⁻¹ * (1 + A) * τ := by
              dsimp [β]
              ring
    have hrs_eq : r - s = δ - β • z := by
      ext i
      simp [s, y0, δ]
      ring
    -- The full displacement splits into the lifted zero-face correction and the final cleanup
    -- along the nonnegative direction `z`.
    calc
      ‖r - s‖ = ‖δ - β • z‖ := by rw [hrs_eq]
      _ ≤ ‖δ‖ + ‖β • z‖ := norm_sub_le _ _
      _ ≤ A * τ + ‖β • z‖ := by
            gcongr
      _ = A * τ + c⁻¹ * (1 + A) * τ := by rw [hβ_norm]
      _ = K * τ := by
            dsimp [K]
            ring

/-- Helper for Chapter09 Theorem 9.1.3: every finite-dimensional subspace of a finite coordinate
space has a uniform correction to the nonnegative orthant, with size controlled by the
coordinatewise negative part. -/
lemma subspaceNonnegativeConeRepairFintype
    {ι : Type u} [Fintype ι] (S : Submodule ℝ (ι → ℝ)) :
    ∃ K ≥ 0,
      ∀ r : S,
        ∃ s : S,
          (∀ i : ι, 0 ≤ (s : ι → ℝ) i) ∧
          ‖r - s‖ ≤ K * ‖fun i ↦ max (-(r : ι → ℝ) i) 0‖ := by
  classical
  let Repair : ℕ → Prop :=
    fun m =>
      ∀ {κ : Type u} [Fintype κ], Fintype.card κ = m →
        ∀ T : Submodule ℝ (κ → ℝ),
          ∃ K ≥ 0,
            ∀ r : T,
              ∃ s : T,
                (∀ i : κ, 0 ≤ (s : κ → ℝ) i) ∧
                ‖r - s‖ ≤ K * ‖fun i ↦ max (-(r : κ → ℝ) i) 0‖
  have hRepair : ∀ m : ℕ, Repair m := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m IH =>
        intro κ _ hκ_card T
        by_cases hT_bot : T = ⊥
        · -- The zero subspace is already nonnegative, so no repair is needed.
          refine ⟨0, le_rfl, ?_⟩
          intro r
          refine ⟨r, ?_, ?_⟩
          · have hr_zero_val : (r : κ → ℝ) = 0 := by
              simpa [hT_bot] using r.2
            intro i
            simp [hr_zero_val]
          · simp
        · by_cases hunit_nonnegative :
            ∃ z : T, ‖z‖ = 1 ∧ ∀ i : κ, 0 ≤ (z : κ → ℝ) i
          · -- A nonnegative unit vector lets us recurse on the smaller zero face and then lift.
            rcases hunit_nonnegative with ⟨z, hz_norm, hz_nonneg⟩
            exact
              subspaceNonnegativeConeRepair_of_unitNonnegative
                (S := T)
                (hind := fun {κ'} _ T' hlt ↦ by
                  have hlt' : Fintype.card κ' < m := by
                    simpa [hκ_card] using hlt
                  exact IH (Fintype.card κ') hlt' rfl T')
                z hz_norm hz_nonneg
          · -- If the unit sphere avoids the orthant, compactness gives a uniform lower bound on
            -- the negative part and `s = 0` is a controlled repair.
            have hno_nonnegative :
                ∀ z : T, ‖z‖ = 1 → ¬ ∀ i : κ, 0 ≤ (z : κ → ℝ) i := by
              intro z hz_norm hz_nonneg
              exact hunit_nonnegative ⟨z, hz_norm, hz_nonneg⟩
            rcases
                positiveNegPartLowerBound_onUnitSphere
                  (S := T) hT_bot hno_nonnegative with
              ⟨m0, hm0_pos, hm0_lower⟩
            refine ⟨m0⁻¹, inv_nonneg.2 hm0_pos.le, ?_⟩
            intro r
            refine ⟨0, ?_, ?_⟩
            · intro i
              simp
            · by_cases hr_zero : r = 0
              · have hrhs_nonneg :
                    0 ≤ m0⁻¹ * ‖fun i : κ ↦ max (-(0 : ℝ)) 0‖ := by
                  positivity
                simpa [hr_zero] using hrhs_nonneg
              · let τ : ℝ := ‖fun i ↦ max (-(r : κ → ℝ) i) 0‖
                have hr_norm_pos : 0 < ‖r‖ := norm_pos_iff.2 hr_zero
                have hu_norm : ‖(‖r‖⁻¹ • r : T)‖ = 1 := by
                  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hr_norm_pos.le)]
                  exact inv_mul_cancel₀ (norm_ne_zero_iff.2 hr_zero)
                have hscaled_lower :
                    m0 ≤ ‖fun i ↦ max (-(((‖r‖⁻¹ • r : T) : κ → ℝ) i)) 0‖ := by
                  exact hm0_lower (‖r‖⁻¹ • r) hu_norm
                have hscaled_negPart :
                    ‖fun i ↦ max (-(((‖r‖⁻¹ • r : T) : κ → ℝ) i)) 0‖ = ‖r‖⁻¹ * τ := by
                  simpa [τ] using
                    nonnegativePartNegNorm_smul
                      (a := ‖r‖⁻¹)
                      (ha := inv_nonneg.2 hr_norm_pos.le)
                      (x := (r : κ → ℝ))
                have hscaled_div : m0 ≤ τ / ‖r‖ := by
                  rw [hscaled_negPart] at hscaled_lower
                  simpa [τ, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hscaled_lower
                have hmul_bound : m0 * ‖r‖ ≤ τ := by
                  exact (le_div_iff₀ hr_norm_pos).1 hscaled_div
                have hr_bound : ‖r‖ ≤ m0⁻¹ * τ := by
                  have hdiv : ‖r‖ ≤ τ / m0 := by
                    refine (le_div_iff₀ hm0_pos).2 ?_
                    simpa [mul_comm, mul_left_comm, mul_assoc] using hmul_bound
                  simpa [τ, div_eq_mul_inv, mul_comm] using hdiv
                simpa [τ] using hr_bound
  -- Route correction: the repair constant is obtained by strong induction on the coordinate
  -- cardinality, splitting into the empty-unit-cone branch and the zero-face recursion branch.
  exact hRepair (Fintype.card ι) rfl S

/-- Helper for Chapter09 Theorem 9.1.3: every finite-dimensional subspace of a coordinate space
has a uniform correction from any point to the nonnegative orthant, with size controlled by the
norm of the negative part. -/
lemma subspaceNonnegativeConeRepair_of_finiteDimensional
    {m : ℕ} (S : Submodule ℝ (Fin m → ℝ)) :
    ∃ K ≥ 0,
      ∀ r : S,
        ∃ s : S,
          (∀ i : Fin m, 0 ≤ (s : Fin m → ℝ) i) ∧
          ‖r - s‖ ≤ K * ‖fun i ↦ max (-(r : Fin m → ℝ) i) 0‖ := by
  -- Route correction: the nonempty-cone branch is handled by recursive zero-face repair, not by
  -- a false global positive minimum on the whole cone complement.
  simpa using subspaceNonnegativeConeRepairFintype (S := S)

/-- Helper for Chapter09 Theorem 9.1.3: normalizing a nonzero comparison vector changes a unit
reference direction by at most twice the original displacement. -/
lemma dist_normalize_le_two_mul_dist_of_unit
    {u w : Point} (hu : ‖u‖ = 1) (hw : w ≠ 0) :
    ‖u - (‖w‖⁻¹ • w)‖ ≤ 2 * ‖u - w‖ := by
  have hw_norm_ne : ‖w‖ ≠ 0 := norm_ne_zero_iff.2 hw
  have hnorm_diff :
      ‖w - (‖w‖⁻¹ • w)‖ = |‖w‖ - 1| := by
    -- Rewrite the collinear difference through the normalized direction and evaluate its norm.
    have hsub : w - ‖w‖⁻¹ • w = (1 - ‖w‖⁻¹) • w := by
      simpa using (sub_smul (1 : ℝ) ‖w‖⁻¹ w).symm
    have hw_norm_pos : 0 < ‖w‖ := norm_pos_iff.2 hw
    calc
      ‖w - (‖w‖⁻¹ • w)‖ = ‖(1 - ‖w‖⁻¹) • w‖ := by rw [hsub]
      _ = |1 - ‖w‖⁻¹| * ‖w‖ := norm_smul _ _
      _ = |‖w‖ - 1| := by
            calc
              |1 - ‖w‖⁻¹| * ‖w‖ = |(1 - ‖w‖⁻¹) * ‖w‖| := by
                rw [abs_mul, abs_of_pos hw_norm_pos]
              _ = |‖w‖ - 1| := by
                congr 1
                field_simp [hw_norm_ne]
  have hnorm_control : ‖w - (‖w‖⁻¹ • w)‖ ≤ ‖u - w‖ := by
    -- The norm of `w` already differs from `1 = ‖u‖` by at most the original displacement.
    rw [hnorm_diff]
    have hreverse :
        |‖w‖ - ‖u‖| ≤ ‖w - u‖ := by
      simpa [dist_eq_norm] using abs_dist_sub_le w u 0
    simpa [hu, abs_sub_comm, norm_sub_rev] using hreverse
  -- The target distance splits into the original displacement plus the normalization error.
  have hsplit :
      u - (‖w‖⁻¹ • w) = (u - w) + (w - (‖w‖⁻¹ • w)) := by
    abel
  calc
    ‖u - (‖w‖⁻¹ • w)‖ = ‖(u - w) + (w - (‖w‖⁻¹ • w))‖ := by rw [hsplit]
    _ ≤ ‖u - w‖ + ‖w - (‖w‖⁻¹ • w)‖ := norm_add_le _ _
    _ ≤ ‖u - w‖ + ‖u - w‖ := by gcongr
    _ = 2 * ‖u - w‖ := by ring

/-- Helper for Chapter09 Theorem 9.1.3: the unit slice of the linearized-feasible cone is
compact. -/
lemma isCompact_unitLinearizedFeasibleSlice
    (P : QuadraticProgram n me mi) (xStar : Point) (lamStar : Fin (me + mi) → ℝ) (hKKT :
      P.toConstrainedOptimizationProblem.IsKKTPoint (pointEquiv xStar) lamStar) :
    IsCompact
      {u : Point |
          ‖u‖ = 1 ∧
            pointEquiv u ∈
              P.toConstrainedOptimizationProblem.linearizedFeasibleDirectionSet
                (pointEquiv xStar)} := by
  let problem := P.toConstrainedOptimizationProblem
  let pairing : Fin (me + mi) → Point → ℝ :=
    fun i u ↦
      problem.linearizedConstraintPairing (pointEquiv xStar) (pointEquiv u) i
  let sphereSet : Set Point := {u | ‖u‖ = 1}
  let linearSet : Set Point :=
    {u | pointEquiv u ∈ problem.linearizedFeasibleDirectionSet (pointEquiv xStar)}
  have hsphereCompact : IsCompact sphereSet := by
    -- The unit sphere is compact in finite-dimensional Euclidean space.
    have hsphereEq : sphereSet = Metric.sphere (0 : Point) (1 : ℝ) := by
      ext u
      simp [sphereSet, Metric.mem_sphere, dist_eq_norm]
    rw [hsphereEq]
    exact isCompact_sphere (0 : Point) (1 : ℝ)
  have hx0 :
      pointEquiv xStar ∈ problem := by
    -- The base point of the linearized cone is feasible because we work at a KKT point.
    exact hKKT.feasible
  have hgrad :
      problem.HasActiveConstraintGradientsAt (pointEquiv xStar) := by
    have hfull : problem.HasConstraintGradientsAt (pointEquiv xStar) :=
      P.toConstrainedOptimizationProblem_hasConstraintGradientsAt xStar
    exact hfull.hasActiveConstraintGradientsAt
  have hpairing_cont (i : Fin (me + mi)) : Continuous (pairing i) := by
    -- Each linearized pairing is a continuous linear functional after the Euclidean transport.
    dsimp [pairing]
    exact
      (fderiv ℝ (problem.constraint i) (pointEquiv xStar)).continuous.comp
        (EuclideanSpace.equiv (Fin n) ℝ).continuous
  have heqClosed :
      IsClosed {u : Point | ∀ i ∈ problem.eqIndices, pairing i u = 0} := by
    have hclosed :
        IsClosed (⋂ i ∈ problem.eqIndices, {u : Point | pairing i u = 0}) := by
      exact isClosed_biInter fun i _ ↦ isClosed_eq (hpairing_cont i) continuous_const
    have hEq :
        {u : Point | ∀ i ∈ problem.eqIndices, pairing i u = 0} =
          ⋂ i ∈ problem.eqIndices, {u : Point | pairing i u = 0} := by
      ext u
      simp
    rw [hEq]
    exact hclosed
  have hineqClosed :
      IsClosed
        {u : Point | ∀ i ∈ problem.activeIneqIndexSet (pointEquiv xStar), 0 ≤ pairing i u} := by
    have hclosed :
        IsClosed
          (⋂ i ∈ problem.activeIneqIndexSet (pointEquiv xStar), {u : Point | 0 ≤ pairing i u}) := by
      exact isClosed_biInter fun i _ ↦ isClosed_Ici.preimage (hpairing_cont i)
    have hEq :
        {u : Point | ∀ i ∈ problem.activeIneqIndexSet (pointEquiv xStar), 0 ≤ pairing i u} =
          ⋂ i ∈ problem.activeIneqIndexSet (pointEquiv xStar), {u : Point | 0 ≤ pairing i u} := by
      ext u
      simp
    rw [hEq]
    exact hclosed
  have hlinearClosed : IsClosed linearSet := by
    -- Linearized feasibility is a finite family of equality and active-inequality conditions.
    have hEq :
        linearSet =
          {u : Point | ∀ i ∈ problem.eqIndices, pairing i u = 0} ∩
            {u : Point | ∀ i ∈ problem.activeIneqIndexSet (pointEquiv xStar), 0 ≤ pairing i u} := by
      ext u
      constructor
      · intro hu
        rcases (problem.mem_linearizedFeasibleDirectionSet_iff_explicit
            (pointEquiv xStar) (pointEquiv u)).1 hu with
          ⟨_, _, heq, hineq⟩
        exact ⟨heq, hineq⟩
      · intro hu
        rcases hu with ⟨heq, hineq⟩
        exact
          (problem.mem_linearizedFeasibleDirectionSet_iff_explicit
            (pointEquiv xStar) (pointEquiv u)).2 ⟨hx0, hgrad, heq, hineq⟩
    rw [hEq]
    exact heqClosed.inter hineqClosed
  have hsliceEq :
      {u : Point |
          ‖u‖ = 1 ∧
            pointEquiv u ∈ problem.linearizedFeasibleDirectionSet (pointEquiv xStar)} =
        sphereSet ∩ linearSet := by
    ext u
    simp [sphereSet, linearSet]
  rw [hsliceEq]
  -- Intersect the compact sphere with the closed linearized-feasible slice.
  exact hsphereCompact.inter_right hlinearClosed

/-- Helper for Chapter09 Theorem 9.1.3: the coordinate-function norm of `pointEquiv u` is bounded
by the Euclidean norm of `u`. -/
lemma pointEquiv_norm_le (u : Point) :
    ‖pointEquiv u‖ ≤ ‖u‖ := by
  -- Every coordinate is bounded by the ambient Euclidean norm, so the sup norm is as well.
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg u)]
  intro i
  simpa using (PiLp.norm_apply_le (x := u) i)

/-- Helper for Chapter09 Theorem 9.1.3: every active linearized pairing changes at most linearly
with the ambient Euclidean displacement. -/
lemma activeConstraintPairing_lipschitz
    (P : QuadraticProgram n me mi) (xStar : Point) :
    ∃ L ≥ 0,
      ∀ u w : Point,
        ∀ i : Fin (me + mi),
          i ∈
            P.toConstrainedOptimizationProblem.activeIneqIndexSet (pointEquiv xStar) →
          |P.toConstrainedOptimizationProblem.linearizedConstraintPairing
              (pointEquiv xStar) (pointEquiv u) i -
            P.toConstrainedOptimizationProblem.linearizedConstraintPairing
              (pointEquiv xStar) (pointEquiv w) i| ≤
            L * ‖u - w‖ := by
  let problem := P.toConstrainedOptimizationProblem
  let pairingMap : Fin (me + mi) → (Fin n → ℝ) →L[ℝ] ℝ :=
    fun i ↦ fderiv ℝ (problem.constraint i) (pointEquiv xStar)
  let L : ℝ := ∑ i : Fin (me + mi), ‖pairingMap i‖
  refine ⟨L, Finset.sum_nonneg fun i _ ↦ norm_nonneg _, ?_⟩
  intro u w i hi
  have hi_le : ‖pairingMap i‖ ≤ L := by
    -- The chosen global constant dominates every individual operator norm.
    exact Finset.single_le_sum (fun j _ ↦ norm_nonneg _) (by simp)
  have hcoord_norm :
      ‖pointEquiv (u - w)‖ ≤ ‖u - w‖ := by
    -- The coordinate-function norm is controlled by the Euclidean norm.
    simpa using pointEquiv_norm_le (u - w)
  have hsub :
      P.toConstrainedOptimizationProblem.linearizedConstraintPairing
          (pointEquiv xStar) (pointEquiv u) i -
        P.toConstrainedOptimizationProblem.linearizedConstraintPairing
          (pointEquiv xStar) (pointEquiv w) i =
      pairingMap i (pointEquiv (u - w)) := by
    -- The row pairing is linear in the direction variable, so the difference is one evaluation.
    simp [pairingMap, problem, ConstrainedOptimizationProblem.linearizedConstraintPairing_eq,
      map_sub]
  calc
    |P.toConstrainedOptimizationProblem.linearizedConstraintPairing
        (pointEquiv xStar) (pointEquiv u) i -
      P.toConstrainedOptimizationProblem.linearizedConstraintPairing
        (pointEquiv xStar) (pointEquiv w) i|
        = ‖pairingMap i (pointEquiv (u - w))‖ := by
            rw [hsub]
            simp
    _ ≤ ‖pairingMap i‖ * ‖pointEquiv (u - w)‖ := (pairingMap i).le_opNorm _
    _ ≤ ‖pairingMap i‖ * ‖u - w‖ := by
          gcongr
    _ ≤ L * ‖u - w‖ := by
          gcongr

/-- Helper for Chapter09 Theorem 9.1.3: on linearized-feasible directions, the sum of the
positive-active pairings is controlled by the KKT-weighted pairing. -/
lemma positiveActivePairingSum_le_mul_weightedPairing
    (P : QuadraticProgram n me mi) (xStar : Point) (lamStar : Fin (me + mi) → ℝ)
    (hKKT :
      P.toConstrainedOptimizationProblem.IsKKTPoint (pointEquiv xStar) lamStar) :
    by
      classical
      exact
        ∃ C ≥ 0,
          ∀ u : Point,
            pointEquiv u ∈
              P.toConstrainedOptimizationProblem.linearizedFeasibleDirectionSet
                (pointEquiv xStar) →
            Finset.sum
                (Finset.univ.filter (fun i ↦
                  i ∈
                    P.toConstrainedOptimizationProblem.positiveActiveIneqIndexSet
                      (pointEquiv xStar) lamStar))
                (fun i ↦
                  P.toConstrainedOptimizationProblem.linearizedConstraintPairing
                    (pointEquiv xStar) (pointEquiv u) i) ≤
              C *
                (∑ i : Fin (me + mi),
                  lamStar i *
                    P.toConstrainedOptimizationProblem.linearizedConstraintPairing
                      (pointEquiv xStar) (pointEquiv u) i) := by
  classical
  let problem := P.toConstrainedOptimizationProblem
  let activePos : Finset (Fin (me + mi)) :=
    Finset.univ.filter (fun i ↦ i ∈ problem.positiveActiveIneqIndexSet (pointEquiv xStar) lamStar)
  let C : ℝ := Finset.sum activePos fun i ↦ (lamStar i)⁻¹
  refine ⟨C, Finset.sum_nonneg fun i hi ↦ inv_nonneg.mpr ?_, ?_⟩
  · have hi_pos :
        i ∈ problem.positiveActiveIneqIndexSet (pointEquiv xStar) lamStar := by
      simpa [activePos] using hi
    exact (problem.mem_positiveActiveIneqIndexSet_iff (pointEquiv xStar) lamStar i).1 hi_pos |>.2 |>.le
  · intro u hu_linearized
    let pairing : Fin (me + mi) → ℝ :=
      fun i ↦ problem.linearizedConstraintPairing (pointEquiv xStar) (pointEquiv u) i
    let weighted : ℝ := ∑ i : Fin (me + mi), lamStar i * pairing i
    have hweighted_nonneg : 0 ≤ weighted := by
      -- Linearized feasibility already forces the weighted pairing to be nonnegative.
      simpa [weighted, pairing, problem] using
        P.weightedConstraintPairing_nonneg_of_linearizedFeasibleDirection
          (xStar := xStar) (d := u) lamStar hKKT hu_linearized
    have hrewrite :
        weighted =
          Finset.sum activePos (fun i ↦ lamStar i * pairing i) := by
      -- Only the positive-active block survives in the KKT-weighted sum.
      refine (Finset.sum_subset (by
        intro i hi
        simp [activePos]) ?_).symm
      intro i _ hi_not_mem
      have hi_not_pos :
          i ∉ problem.positiveActiveIneqIndexSet (pointEquiv xStar) lamStar := by
        simpa [activePos] using hi_not_mem
      have hi_union : i ∈ problem.eqIndices ∪ problem.ineqIndices := by
        change
          i ∈ P.toStandardConstrainedOptimizationProblem.eqIndices ∪
            P.toStandardConstrainedOptimizationProblem.ineqIndices
        rw [P.toStandardConstrainedOptimizationProblem.eqIndices_union_ineqIndices]
        simp
      rcases hi_union with hi_eq | hi_ineq
      · have heq :
            pairing i = 0 := by
          rcases (problem.mem_linearizedFeasibleDirectionSet_iff_explicit
              (pointEquiv xStar) (pointEquiv u)).1 hu_linearized with
            ⟨_, _, heq, _⟩
          exact heq i hi_eq
        rw [heq, mul_zero]
      · rw [hKKT.multiplier_eq_zero_of_not_mem_positiveActiveIneqIndexSet hi_ineq hi_not_pos, zero_mul]
    have hcoord_nonneg :
        ∀ i ∈ activePos, 0 ≤ pairing i := by
      intro i hi
      have hi_pos :
          i ∈ problem.positiveActiveIneqIndexSet (pointEquiv xStar) lamStar := by
        simpa [activePos] using hi
      have hi_active :
          i ∈ problem.activeIneqIndexSet (pointEquiv xStar) :=
        (problem.mem_positiveActiveIneqIndexSet_iff (pointEquiv xStar) lamStar i).1 hi_pos |>.1
      rcases (problem.mem_linearizedFeasibleDirectionSet_iff_explicit
          (pointEquiv xStar) (pointEquiv u)).1 hu_linearized with
        ⟨_, _, _, hineq⟩
      exact hineq i hi_active
    have hterm_nonneg :
        ∀ i ∈ activePos, 0 ≤ lamStar i * pairing i := by
      intro i hi
      have hi_pos :
          i ∈ problem.positiveActiveIneqIndexSet (pointEquiv xStar) lamStar := by
        simpa [activePos] using hi
      have hlam_nonneg :
          0 ≤ lamStar i :=
        (problem.mem_positiveActiveIneqIndexSet_iff (pointEquiv xStar) lamStar i).1 hi_pos |>.2 |>.le
      exact mul_nonneg hlam_nonneg (hcoord_nonneg i hi)
    have hcoord_bound :
        ∀ i ∈ activePos, pairing i ≤ (lamStar i)⁻¹ * weighted := by
      intro i hi
      have hi_term :
          lamStar i * pairing i ≤ weighted := by
        rw [hrewrite]
        exact Finset.single_le_sum hterm_nonneg hi
      have hi_pos :
          0 < lamStar i :=
        (problem.mem_positiveActiveIneqIndexSet_iff (pointEquiv xStar) lamStar i).1
          (by simpa [activePos] using hi) |>.2
      have hi_inv_nonneg : 0 ≤ (lamStar i)⁻¹ := inv_nonneg.mpr hi_pos.le
      have hi_mul :
          (lamStar i)⁻¹ * (lamStar i * pairing i) ≤
            (lamStar i)⁻¹ * weighted := by
        exact mul_le_mul_of_nonneg_left hi_term hi_inv_nonneg
      calc
        pairing i = (lamStar i)⁻¹ * (lamStar i * pairing i) := by
          field_simp [hi_pos.ne']
        _ ≤ (lamStar i)⁻¹ * weighted := hi_mul
    have hfinal :
        Finset.sum activePos pairing ≤ C * weighted := by
      calc
      Finset.sum activePos pairing ≤
          Finset.sum activePos (fun i ↦ (lamStar i)⁻¹ * weighted) := by
            exact Finset.sum_le_sum fun i hi ↦ hcoord_bound i hi
      _ = C * weighted := by
            rw [Finset.sum_mul]
    simpa [activePos, pairing, weighted] using hfinal

/-- Helper for Chapter09 Theorem 9.1.3: every individual positive-active pairing is bounded by
the same weighted KKT pairing that controls their sum. -/
lemma positiveActivePairing_le_mul_weightedPairing
    (P : QuadraticProgram n me mi) (xStar : Point) (lamStar : Fin (me + mi) → ℝ)
    (hKKT :
      P.toConstrainedOptimizationProblem.IsKKTPoint (pointEquiv xStar) lamStar) :
    ∃ C ≥ 0,
      ∀ u : Point,
        pointEquiv u ∈
          P.toConstrainedOptimizationProblem.linearizedFeasibleDirectionSet (pointEquiv xStar) →
        ∀ i :
            Fin (me + mi),
          i ∈
            P.toConstrainedOptimizationProblem.positiveActiveIneqIndexSet
              (pointEquiv xStar) lamStar →
          P.toConstrainedOptimizationProblem.linearizedConstraintPairing
              (pointEquiv xStar) (pointEquiv u) i ≤
            C *
              (∑ j : Fin (me + mi),
                lamStar j *
                  P.toConstrainedOptimizationProblem.linearizedConstraintPairing
                    (pointEquiv xStar) (pointEquiv u) j) := by
  classical
  let problem := P.toConstrainedOptimizationProblem
  let activePos : Finset (Fin (me + mi)) :=
    Finset.univ.filter (fun i ↦ i ∈ problem.positiveActiveIneqIndexSet (pointEquiv xStar) lamStar)
  let pairing : Point → Fin (me + mi) → ℝ :=
    fun u i ↦ problem.linearizedConstraintPairing (pointEquiv xStar) (pointEquiv u) i
  let weighted : Point → ℝ :=
    fun u ↦ ∑ i : Fin (me + mi), lamStar i * pairing u i
  rcases P.positiveActivePairingSum_le_mul_weightedPairing xStar lamStar hKKT with
    ⟨C, hC_nonneg, hC⟩
  refine ⟨C, hC_nonneg, ?_⟩
  intro u hu_linearized i hi_pos
  have hi_mem : i ∈ activePos := by
    simpa [activePos] using hi_pos
  have hcoord_nonneg :
      ∀ j ∈ activePos, 0 ≤ pairing u j := by
    intro j hj
    have hj_pos :
        j ∈ problem.positiveActiveIneqIndexSet (pointEquiv xStar) lamStar := by
      simpa [activePos] using hj
    have hj_active :
        j ∈ problem.activeIneqIndexSet (pointEquiv xStar) :=
      (problem.mem_positiveActiveIneqIndexSet_iff (pointEquiv xStar) lamStar j).1 hj_pos |>.1
    rcases (problem.mem_linearizedFeasibleDirectionSet_iff_explicit
        (pointEquiv xStar) (pointEquiv u)).1 hu_linearized with
      ⟨_, _, _, hineq⟩
    exact hineq j hj_active
  have hsingle :
      pairing u i ≤ Finset.sum activePos (fun j ↦ pairing u j) := by
    exact Finset.single_le_sum hcoord_nonneg hi_mem
  exact le_trans hsingle (by simpa [activePos, pairing, weighted, problem] using hC u hu_linearized)

/-- Helper for Chapter09 Theorem 9.1.3: a face vector whose selected coordinates are each bounded
by either `Cpos * w` or `τ * w` has sup norm bounded by `max Cpos τ * w`. -/
lemma faceSelection_norm_le_of_coordinate_bounds
    {pairing : Fin (me + mi) → ℝ} {eqSet activePos J : Finset (Fin (me + mi))}
    {w Cpos τ : ℝ}
    (hw_nonneg : 0 ≤ w) (hCpos_nonneg : 0 ≤ Cpos) (hτ_nonneg : 0 ≤ τ)
    (hEq : ∀ i ∈ eqSet, pairing i = 0)
    (hPos_nonneg : ∀ i ∈ activePos, 0 ≤ pairing i)
    (hPos : ∀ i ∈ activePos, pairing i ≤ Cpos * w)
    (hJ_nonneg : ∀ i ∈ J, 0 ≤ pairing i)
    (hJ : ∀ i ∈ J, pairing i ≤ τ * w) :
    ‖fun i ↦
        if i ∈ eqSet then pairing i
        else if i ∈ activePos then pairing i
        else if i ∈ J then pairing i
        else 0‖ ≤
      max Cpos τ * w := by
  -- Control the sup norm coordinatewise on the finite product codomain.
  rw [pi_norm_le_iff_of_nonneg]
  · intro i
    by_cases hi_eq : i ∈ eqSet
    · simp [hi_eq, hEq i hi_eq, mul_nonneg (le_trans hCpos_nonneg (le_max_left _ _)) hw_nonneg]
    · by_cases hi_pos : i ∈ activePos
      · have hpair_nonneg : 0 ≤ pairing i := hPos_nonneg i hi_pos
        calc
          ‖if i ∈ eqSet then pairing i else if i ∈ activePos then pairing i else if i ∈ J then pairing i else 0‖
              = pairing i := by simp [hi_eq, hi_pos, abs_of_nonneg hpair_nonneg]
          _ ≤ Cpos * w := hPos i hi_pos
          _ ≤ max Cpos τ * w := by
                gcongr
                exact le_max_left _ _
      · by_cases hi_J : i ∈ J
        · have hpair_nonneg : 0 ≤ pairing i := hJ_nonneg i hi_J
          calc
            ‖if i ∈ eqSet then pairing i else if i ∈ activePos then pairing i else if i ∈ J then pairing i else 0‖
                = pairing i := by simp [hi_eq, hi_pos, hi_J, abs_of_nonneg hpair_nonneg]
            _ ≤ τ * w := hJ i hi_J
            _ ≤ max Cpos τ * w := by
                  gcongr
                  exact le_max_right _ _
        · simp [hi_eq, hi_pos, hi_J,
            mul_nonneg (le_trans hCpos_nonneg (le_max_left _ _)) hw_nonneg]
  · exact
      mul_nonneg
        (le_trans hCpos_nonneg (le_max_left _ _))
        hw_nonneg

/-- Helper for Chapter09 Theorem 9.1.3: scaling the positive-active and threshold-face
coordinates by `(Cpos + 1)⁻¹` and `(τ + 1)⁻¹` turns the same coordinate bounds into the sharper
sup-norm estimate `≤ w`. -/
lemma scaledFaceSelection_norm_le_of_coordinate_bounds
    {pairing : Fin (me + mi) → ℝ} {eqSet activePos J : Finset (Fin (me + mi))}
    {w Cpos τ : ℝ}
    (hw_nonneg : 0 ≤ w) (hCpos_nonneg : 0 ≤ Cpos) (hτ_nonneg : 0 ≤ τ)
    (hEq : ∀ i ∈ eqSet, pairing i = 0)
    (hPos_nonneg : ∀ i ∈ activePos, 0 ≤ pairing i)
    (hPos : ∀ i ∈ activePos, pairing i ≤ Cpos * w)
    (hJ_nonneg : ∀ i ∈ J, 0 ≤ pairing i)
    (hJ : ∀ i ∈ J, pairing i ≤ τ * w) :
    ‖fun i ↦
        if i ∈ eqSet then pairing i
        else if i ∈ activePos then (Cpos + 1)⁻¹ * pairing i
        else if i ∈ J then (τ + 1)⁻¹ * pairing i
        else 0‖ ≤
      w := by
  -- Control the scaled face vector coordinatewise; each selected coordinate now fits inside the
  -- common budget `w`.
  rw [pi_norm_le_iff_of_nonneg hw_nonneg]
  intro i
  by_cases hi_eq : i ∈ eqSet
  · simpa [hi_eq, hEq i hi_eq] using hw_nonneg
  · by_cases hi_pos : i ∈ activePos
    · have hpair_nonneg : 0 ≤ pairing i := hPos_nonneg i hi_pos
      have hscale_nonneg : 0 ≤ (Cpos + 1)⁻¹ := by positivity
      have hscaled_le :
          (Cpos + 1)⁻¹ * pairing i ≤ (Cpos + 1)⁻¹ * (Cpos * w) := by
        gcongr
        exact hPos i hi_pos
      have hfrac_le : (Cpos + 1)⁻¹ * Cpos ≤ 1 := by
        have hden_ne : Cpos + 1 ≠ 0 := by linarith
        field_simp [hden_ne]
        linarith
      calc
        ‖if i ∈ eqSet then pairing i
            else if i ∈ activePos then (Cpos + 1)⁻¹ * pairing i
            else if i ∈ J then (τ + 1)⁻¹ * pairing i
            else 0‖
            = (Cpos + 1)⁻¹ * pairing i := by
                calc
                  ‖if i ∈ eqSet then pairing i
                      else if i ∈ activePos then (Cpos + 1)⁻¹ * pairing i
                      else if i ∈ J then (τ + 1)⁻¹ * pairing i
                      else 0‖
                      = |(Cpos + 1)⁻¹ * pairing i| := by simp [hi_eq, hi_pos]
                  _ = |(Cpos + 1)⁻¹| * |pairing i| := by rw [abs_mul]
                  _ = (Cpos + 1)⁻¹ * pairing i := by
                        rw [abs_of_nonneg hscale_nonneg, abs_of_nonneg hpair_nonneg]
        _ ≤ (Cpos + 1)⁻¹ * (Cpos * w) := hscaled_le
        _ = ((Cpos + 1)⁻¹ * Cpos) * w := by ring
        _ ≤ 1 * w := by
              gcongr
        _ = w := by ring
    · by_cases hi_J : i ∈ J
      · have hpair_nonneg : 0 ≤ pairing i := hJ_nonneg i hi_J
        have hscale_nonneg : 0 ≤ (τ + 1)⁻¹ := by positivity
        have hscaled_le :
            (τ + 1)⁻¹ * pairing i ≤ (τ + 1)⁻¹ * (τ * w) := by
          gcongr
          exact hJ i hi_J
        have hfrac_le : (τ + 1)⁻¹ * τ ≤ 1 := by
          have hden_ne : τ + 1 ≠ 0 := by linarith
          field_simp [hden_ne]
          linarith
        calc
          ‖if i ∈ eqSet then pairing i
              else if i ∈ activePos then (Cpos + 1)⁻¹ * pairing i
              else if i ∈ J then (τ + 1)⁻¹ * pairing i
              else 0‖
              = (τ + 1)⁻¹ * pairing i := by
                  calc
                    ‖if i ∈ eqSet then pairing i
                        else if i ∈ activePos then (Cpos + 1)⁻¹ * pairing i
                        else if i ∈ J then (τ + 1)⁻¹ * pairing i
                        else 0‖
                        = |(τ + 1)⁻¹ * pairing i| := by simp [hi_eq, hi_pos, hi_J]
                    _ = |(τ + 1)⁻¹| * |pairing i| := by rw [abs_mul]
                    _ = (τ + 1)⁻¹ * pairing i := by
                          rw [abs_of_nonneg hscale_nonneg, abs_of_nonneg hpair_nonneg]
          _ ≤ (τ + 1)⁻¹ * (τ * w) := hscaled_le
          _ = ((τ + 1)⁻¹ * τ) * w := by ring
          _ ≤ 1 * w := by
                gcongr
          _ = w := by ring
      · simpa [hi_eq, hi_pos, hi_J] using hw_nonneg

/-- Helper for Chapter09 Theorem 9.1.3: the scaled face correction map records the equality,
positive-active, and selected zero-face linearized pairings in one continuous linear map. -/
def scaledZeroFaceCorrectionMap
    (P : QuadraticProgram n me mi) (xStar : Point) (lamStar : Fin (me + mi) → ℝ)
    (Cpos τ : ℝ) (J : Finset (Fin (me + mi))) :
    Point →L[ℝ] (Fin (me + mi) → ℝ) :=
  let problem := P.toConstrainedOptimizationProblem
  let _ : DecidableEq (Fin (me + mi)) := Classical.decEq _
  let _ : DecidablePred (fun i : Fin (me + mi) ↦ i ∈ problem.eqIndices) := Classical.decPred _
  let _ :
      DecidablePred
        (fun i : Fin (me + mi) ↦
          i ∈ problem.positiveActiveIneqIndexSet (pointEquiv xStar) lamStar) :=
    Classical.decPred _
  let _ : DecidablePred (fun i : Fin (me + mi) ↦ i ∈ J) := Classical.decPred _
  let pointEquivL : Point →L[ℝ] (Fin n → ℝ) :=
    (EuclideanSpace.equiv (Fin n) ℝ).toContinuousLinearMap
  let pairingMap : Fin (me + mi) → Point →L[ℝ] ℝ :=
    fun i ↦ (fderiv ℝ (problem.constraint i) (pointEquiv xStar)).comp pointEquivL
  ContinuousLinearMap.pi fun i ↦
    if i ∈ problem.eqIndices then pairingMap i
    else if i ∈ problem.positiveActiveIneqIndexSet (pointEquiv xStar) lamStar then
      (Cpos + 1)⁻¹ • pairingMap i
    else if i ∈ J then
      (τ + 1)⁻¹ • pairingMap i
    else 0

/-- Helper for Chapter09 Theorem 9.1.3: evaluating the scaled face correction map exposes the
selected linearized pairings with the expected coordinate scalings. -/
lemma scaledZeroFaceCorrectionMap_apply
    (P : QuadraticProgram n me mi) (xStar u : Point) (lamStar : Fin (me + mi) → ℝ)
    (Cpos τ : ℝ) (J : Finset (Fin (me + mi))) (i : Fin (me + mi))
    [Decidable (i ∈ P.toConstrainedOptimizationProblem.eqIndices)]
    [Decidable
      (i ∈
        P.toConstrainedOptimizationProblem.positiveActiveIneqIndexSet
          (pointEquiv xStar) lamStar)]
    [Decidable (i ∈ J)] :
    P.scaledZeroFaceCorrectionMap xStar lamStar Cpos τ J u i =
      if i ∈ P.toConstrainedOptimizationProblem.eqIndices then
        P.toConstrainedOptimizationProblem.linearizedConstraintPairing
          (pointEquiv xStar) (pointEquiv u) i
      else if i ∈
          P.toConstrainedOptimizationProblem.positiveActiveIneqIndexSet
            (pointEquiv xStar) lamStar then
        (Cpos + 1)⁻¹ *
          P.toConstrainedOptimizationProblem.linearizedConstraintPairing
            (pointEquiv xStar) (pointEquiv u) i
      else if i ∈ J then
        (τ + 1)⁻¹ *
          P.toConstrainedOptimizationProblem.linearizedConstraintPairing
            (pointEquiv xStar) (pointEquiv u) i
      else
        0 := by
  classical
  -- Evaluate the `ContinuousLinearMap.pi` coordinate and rewrite the bundled pairing map once.
  by_cases hi_eq : i ∈ P.toConstrainedOptimizationProblem.eqIndices
  · simp [scaledZeroFaceCorrectionMap, hi_eq,
      ConstrainedOptimizationProblem.linearizedConstraintPairing_eq]
  · by_cases hi_pos :
        i ∈
          P.toConstrainedOptimizationProblem.positiveActiveIneqIndexSet
            (pointEquiv xStar) lamStar
    · simp [scaledZeroFaceCorrectionMap, hi_eq, hi_pos,
        ConstrainedOptimizationProblem.linearizedConstraintPairing_eq]
    · by_cases hiJ : i ∈ J
      · simp [scaledZeroFaceCorrectionMap, hi_eq, hi_pos, hiJ,
          ConstrainedOptimizationProblem.linearizedConstraintPairing_eq]
      · simp [scaledZeroFaceCorrectionMap, hi_eq, hi_pos, hiJ,
          ConstrainedOptimizationProblem.linearizedConstraintPairing_eq]

/-- Helper for Chapter09 Theorem 9.1.3: if the scaled face correction map vanishes, then every
equality-row pairing vanishes as well. -/
lemma linearizedConstraintPairing_eq_zero_of_mem_eqIndices_of_scaledZeroFaceCorrectionMap_eq_zero
    (P : QuadraticProgram n me mi) (xStar w : Point) (lamStar : Fin (me + mi) → ℝ)
    (Cpos τ : ℝ) (J : Finset (Fin (me + mi)))
    (hzero : P.scaledZeroFaceCorrectionMap xStar lamStar Cpos τ J w = 0)
    {i : Fin (me + mi)}
    (hi : i ∈ P.toConstrainedOptimizationProblem.eqIndices) :
    P.toConstrainedOptimizationProblem.linearizedConstraintPairing
        (pointEquiv xStar) (pointEquiv w) i = 0 := by
  classical
  have hcoord :
      P.scaledZeroFaceCorrectionMap xStar lamStar Cpos τ J w i = 0 := by
    simpa using congrArg (fun z ↦ z i) hzero
  -- On equality rows the face map stores the raw linearized pairing without any scaling.
  simpa [P.scaledZeroFaceCorrectionMap_apply, hi] using hcoord

/-- Helper for Chapter09 Theorem 9.1.3: if the scaled face correction map vanishes, then every
positive-active pairing vanishes. -/
lemma linearizedConstraintPairing_eq_zero_of_mem_positiveActive_of_scaledZeroFaceCorrectionMap_eq_zero
    (P : QuadraticProgram n me mi) (xStar w : Point) (lamStar : Fin (me + mi) → ℝ)
    (Cpos τ : ℝ) (J : Finset (Fin (me + mi))) (hCpos_nonneg : 0 ≤ Cpos)
    (hzero : P.scaledZeroFaceCorrectionMap xStar lamStar Cpos τ J w = 0)
    {i : Fin (me + mi)}
    (hi :
      i ∈
        P.toConstrainedOptimizationProblem.positiveActiveIneqIndexSet
          (pointEquiv xStar) lamStar) :
    P.toConstrainedOptimizationProblem.linearizedConstraintPairing
        (pointEquiv xStar) (pointEquiv w) i = 0 := by
  classical
  let problem := P.toConstrainedOptimizationProblem
  have hcoord :
      P.scaledZeroFaceCorrectionMap xStar lamStar Cpos τ J w i = 0 := by
    simpa using congrArg (fun z ↦ z i) hzero
  have hi_active :
      i ∈ problem.activeIneqIndexSet (pointEquiv xStar) :=
    (problem.mem_positiveActiveIneqIndexSet_iff (pointEquiv xStar) lamStar i).1 hi |>.1
  have hi_ineq : i ∈ problem.ineqIndices :=
    (problem.mem_activeIneqIndexSet_iff (pointEquiv xStar) i).1 hi_active |>.1
  have hi_eq : i ∉ problem.eqIndices := by
    have hdisj : Disjoint problem.eqIndices problem.ineqIndices := by
      simpa [ConstrainedOptimizationProblem.eqIndices, ConstrainedOptimizationProblem.ineqIndices]
        using problem.eqIndices_disjoint_ineqIndices
    exact fun hmem ↦ Set.disjoint_left.mp hdisj hmem hi_ineq
  have hscale_ne : (Cpos + 1)⁻¹ ≠ 0 := by
    have hscale_pos : 0 < (Cpos + 1)⁻¹ := by
      positivity
    exact hscale_pos.ne'
  -- Positive-active rows occupy the middle branch, so only the nonzero fixed scale remains.
  rw [P.scaledZeroFaceCorrectionMap_apply (xStar := xStar) (u := w) (lamStar := lamStar)
    (Cpos := Cpos) (τ := τ) (J := J) (i := i)] at hcoord
  have hscaled :
      (Cpos + 1)⁻¹ *
          problem.linearizedConstraintPairing (pointEquiv xStar) (pointEquiv w) i =
        0 := by
    simpa [problem, hi_eq, hi] using hcoord
  exact (mul_eq_zero.mp hscaled).resolve_left hscale_ne

/-- Helper for Chapter09 Theorem 9.1.3: if the scaled face correction map vanishes, then every
selected zero-face pairing vanishes. -/
lemma linearizedConstraintPairing_eq_zero_of_mem_selectedFace_of_scaledZeroFaceCorrectionMap_eq_zero
    (P : QuadraticProgram n me mi) (xStar w : Point) (lamStar : Fin (me + mi) → ℝ)
    (Cpos τ : ℝ) (J : Finset (Fin (me + mi))) (hτ_nonneg : 0 ≤ τ)
    (hzero : P.scaledZeroFaceCorrectionMap xStar lamStar Cpos τ J w = 0)
    {i : Fin (me + mi)}
    (hiJ : i ∈ J)
    (hi_eq : i ∉ P.toConstrainedOptimizationProblem.eqIndices)
    (hi_pos :
      i ∉
        P.toConstrainedOptimizationProblem.positiveActiveIneqIndexSet
          (pointEquiv xStar) lamStar) :
    P.toConstrainedOptimizationProblem.linearizedConstraintPairing
        (pointEquiv xStar) (pointEquiv w) i = 0 := by
  classical
  let problem := P.toConstrainedOptimizationProblem
  have hcoord :
      P.scaledZeroFaceCorrectionMap xStar lamStar Cpos τ J w i = 0 := by
    simpa using congrArg (fun z ↦ z i) hzero
  have hscale_ne : (τ + 1)⁻¹ ≠ 0 := by
    have hscale_pos : 0 < (τ + 1)⁻¹ := by
      positivity
    exact hscale_pos.ne'
  -- The selected zero-face rows occupy the third branch of the scaled face map.
  rw [P.scaledZeroFaceCorrectionMap_apply (xStar := xStar) (u := w) (lamStar := lamStar)
    (Cpos := Cpos) (τ := τ) (J := J) (i := i)] at hcoord
  have hscaled :
      (τ + 1)⁻¹ *
          problem.linearizedConstraintPairing (pointEquiv xStar) (pointEquiv w) i =
        0 := by
    simpa [problem, hi_eq, hi_pos, hiJ] using hcoord
  exact (mul_eq_zero.mp hscaled).resolve_left hscale_ne

/-- Helper for Chapter09 Theorem 9.1.3: the finite powerset family of scaled face correction maps
has one uniform kernel-correction constant. -/
lemma existsUniformKernelCorrection_onZeroFaceSubsets
    (P : QuadraticProgram n me mi) (xStar : Point) (lamStar : Fin (me + mi) → ℝ)
    (Cpos τ : ℝ) (zeroFace : Finset (Fin (me + mi))) :
    ∃ K ≥ 0,
      ∀ J : Finset (Fin (me + mi)),
        J ∈ zeroFace.powerset →
        ∀ u : Point,
          ∃ w : Point,
            P.scaledZeroFaceCorrectionMap xStar lamStar Cpos τ J w = 0 ∧
            ‖u - w‖ ≤
              K * ‖P.scaledZeroFaceCorrectionMap xStar lamStar Cpos τ J u‖ := by
  classical
  let ι := {J : Finset (Fin (me + mi)) // J ∈ zeroFace.powerset}
  rcases
      existsUniformKernelCorrection_of_finiteFamily
        (f := fun s : ι ↦ P.scaledZeroFaceCorrectionMap xStar lamStar Cpos τ s.1) with
    ⟨K, hK_nonneg, hK⟩
  refine ⟨K, hK_nonneg, ?_⟩
  intro J hJ u
  simpa using hK ⟨J, hJ⟩ u

/-- Helper for Chapter09 Theorem 9.1.3: every active linearized pairing at `w` keeps the
corresponding pairing at `u` minus a uniform Lipschitz loss. -/
lemma omittedZeroFace_pairing_lowerBound_of_lipschitz
    (P : QuadraticProgram n me mi) (xStar : Point) :
    ∃ L ≥ 0,
      ∀ u w : Point,
        ∀ i : Fin (me + mi),
          i ∈ P.toConstrainedOptimizationProblem.activeIneqIndexSet (pointEquiv xStar) →
          P.toConstrainedOptimizationProblem.linearizedConstraintPairing
              (pointEquiv xStar) (pointEquiv w) i ≥
            P.toConstrainedOptimizationProblem.linearizedConstraintPairing
              (pointEquiv xStar) (pointEquiv u) i -
            L * ‖u - w‖ := by
  rcases P.activeConstraintPairing_lipschitz xStar with ⟨L, hL_nonneg, hL⟩
  refine ⟨L, hL_nonneg, ?_⟩
  intro u w i hi_active
  have habs :
      |P.toConstrainedOptimizationProblem.linearizedConstraintPairing
          (pointEquiv xStar) (pointEquiv u) i -
        P.toConstrainedOptimizationProblem.linearizedConstraintPairing
          (pointEquiv xStar) (pointEquiv w) i| ≤
        L * ‖u - w‖ :=
    hL u w i hi_active
  have hupper :
      P.toConstrainedOptimizationProblem.linearizedConstraintPairing
          (pointEquiv xStar) (pointEquiv u) i -
        P.toConstrainedOptimizationProblem.linearizedConstraintPairing
          (pointEquiv xStar) (pointEquiv w) i ≤
        L * ‖u - w‖ := by
    exact (abs_le.mp habs).2
  -- Rearranging the Lipschitz control exposes the lower bound needed for omitted zero-face rows.
  linarith

/-- Helper for Chapter09 Theorem 9.1.3: near a unit weighted-zero slice point, a mixed-cone
direction already lies in the true linearized-feasible cone. -/
lemma linearizedFeasible_of_memLocalMixedCone_near_zeroSlicePoint
    (P : QuadraticProgram n me mi) (xStar v0 : Point) (lamStar : Fin (me + mi) → ℝ)
    (hKKT :
      P.toConstrainedOptimizationProblem.IsKKTPoint (pointEquiv xStar) lamStar)
    (hv0_linearized :
      pointEquiv v0 ∈
        P.toConstrainedOptimizationProblem.linearizedFeasibleDirectionSet (pointEquiv xStar)) :
    ∃ ε > 0,
      ∀ w : Point,
        dist w v0 < ε →
        (∀ i ∈ P.toConstrainedOptimizationProblem.eqIndices,
          P.toConstrainedOptimizationProblem.linearizedConstraintPairing
            (pointEquiv xStar) (pointEquiv w) i = 0) →
        (∀ i ∈
            P.toConstrainedOptimizationProblem.positiveActiveIneqIndexSet
              (pointEquiv xStar) lamStar,
          P.toConstrainedOptimizationProblem.linearizedConstraintPairing
            (pointEquiv xStar) (pointEquiv w) i = 0) →
        (∀ i : Fin (me + mi),
          i ∈ P.toConstrainedOptimizationProblem.activeIneqIndexSet (pointEquiv xStar) →
          lamStar i = 0 →
          P.toConstrainedOptimizationProblem.linearizedConstraintPairing
              (pointEquiv xStar) (pointEquiv v0) i = 0 →
          0 ≤
            P.toConstrainedOptimizationProblem.linearizedConstraintPairing
              (pointEquiv xStar) (pointEquiv w) i) →
        pointEquiv w ∈
          P.toConstrainedOptimizationProblem.linearizedFeasibleDirectionSet
            (pointEquiv xStar) := by
  classical
  let problem := P.toConstrainedOptimizationProblem
  let pairing : Point → Fin (me + mi) → ℝ :=
    fun u i ↦ problem.linearizedConstraintPairing (pointEquiv xStar) (pointEquiv u) i
  rcases P.zeroMultiplierFaceStable_near_zeroSlicePoint xStar v0 lamStar with
    ⟨ε, hε_pos, hstable⟩
  rcases (problem.mem_linearizedFeasibleDirectionSet_iff_explicit
      (pointEquiv xStar) (pointEquiv v0)).1 hv0_linearized with
    ⟨hxStar_mem, hgrad, hv0_eq, hv0_ineq⟩
  refine ⟨ε, hε_pos, ?_⟩
  intro w hw_dist hEq hPos hZeroFace
  -- The mixed-cone equations already provide the equality part of linearized feasibility.
  rw [problem.mem_linearizedFeasibleDirectionSet_iff_explicit]
  refine ⟨hxStar_mem, hgrad, ?_, ?_⟩
  · intro i hi_eq
    exact hEq i hi_eq
  · intro i hi_active
    by_cases hi_pos :
        i ∈ problem.positiveActiveIneqIndexSet (pointEquiv xStar) lamStar
    · have hpair_zero : pairing w i = 0 := by
        simpa [pairing] using hPos i hi_pos
      -- Positive-active rows vanish on the mixed cone, hence satisfy the nonnegativity side.
      linarith
    · have hi_ineq : i ∈ problem.ineqIndices :=
        (problem.mem_activeIneqIndexSet_iff (pointEquiv xStar) i).1 hi_active |>.1
      have hlam_zero : lamStar i = 0 := by
        exact hKKT.multiplier_eq_zero_of_not_mem_positiveActiveIneqIndexSet hi_ineq hi_pos
      by_cases hpair_v0_pos : 0 < pairing v0 i
      · -- Rows that are strictly positive at `v0` stay positive after shrinking once.
        exact le_of_lt (hstable w hw_dist i hi_active hlam_zero (by simpa [pairing] using hpair_v0_pos))
      · have hpair_v0_nonneg : 0 ≤ pairing v0 i := by
          simpa [pairing] using hv0_ineq i hi_active
        have hpair_v0_zero : pairing v0 i = 0 := by
          linarith
        -- The remaining zero-multiplier rows are exactly the zero face tracked in the mixed cone.
        simpa [pairing] using hZeroFace i hi_active hlam_zero hpair_v0_zero

/-- Helper for Chapter09 Theorem 9.1.3: a scaled face-correction witness whose omitted zero-face
rows dominate the Lipschitz loss already satisfies the local mixed-cone conditions. -/
lemma mixedConeWitness_of_faceCorrection_and_margin
    (P : QuadraticProgram n me mi) (xStar v0 u w : Point) (lamStar : Fin (me + mi) → ℝ)
    (Cpos τ Lpair : ℝ) (J zeroFace : Finset (Fin (me + mi)))
    (hCpos_nonneg : 0 ≤ Cpos) (hτ_nonneg : 0 ≤ τ)
    (hzeroFace :
      ∀ ⦃i : Fin (me + mi)⦄,
        i ∈ zeroFace →
        i ∈ P.toConstrainedOptimizationProblem.activeIneqIndexSet (pointEquiv xStar) ∧
          lamStar i = 0 ∧
          P.toConstrainedOptimizationProblem.linearizedConstraintPairing
            (pointEquiv xStar) (pointEquiv v0) i = 0)
    (hLpair :
      ∀ u w : Point,
        ∀ i : Fin (me + mi),
          i ∈ P.toConstrainedOptimizationProblem.activeIneqIndexSet (pointEquiv xStar) →
          P.toConstrainedOptimizationProblem.linearizedConstraintPairing
              (pointEquiv xStar) (pointEquiv w) i ≥
            P.toConstrainedOptimizationProblem.linearizedConstraintPairing
              (pointEquiv xStar) (pointEquiv u) i -
            Lpair * ‖u - w‖)
    (hzero :
      P.scaledZeroFaceCorrectionMap xStar lamStar Cpos τ J w = 0)
    (hmargin :
      ∀ ⦃i : Fin (me + mi)⦄,
        i ∈ zeroFace →
        i ∉ J →
        Lpair * ‖u - w‖ ≤
          P.toConstrainedOptimizationProblem.linearizedConstraintPairing
            (pointEquiv xStar) (pointEquiv u) i) :
    (∀ i ∈ P.toConstrainedOptimizationProblem.eqIndices,
      P.toConstrainedOptimizationProblem.linearizedConstraintPairing
        (pointEquiv xStar) (pointEquiv w) i = 0) ∧
    (∀ i ∈
        P.toConstrainedOptimizationProblem.positiveActiveIneqIndexSet
          (pointEquiv xStar) lamStar,
      P.toConstrainedOptimizationProblem.linearizedConstraintPairing
        (pointEquiv xStar) (pointEquiv w) i = 0) ∧
    (∀ i : Fin (me + mi),
      i ∈ zeroFace →
      0 ≤
        P.toConstrainedOptimizationProblem.linearizedConstraintPairing
          (pointEquiv xStar) (pointEquiv w) i) := by
  classical
  let problem := P.toConstrainedOptimizationProblem
  let pairing : Point → Fin (me + mi) → ℝ :=
    fun z i ↦ problem.linearizedConstraintPairing (pointEquiv xStar) (pointEquiv z) i
  refine ⟨?_, ?_, ?_⟩
  · intro i hi_eq
    -- Equality rows are encoded without scaling in the face-correction map.
    exact
      P.linearizedConstraintPairing_eq_zero_of_mem_eqIndices_of_scaledZeroFaceCorrectionMap_eq_zero
        (xStar := xStar) (w := w) (lamStar := lamStar) (Cpos := Cpos) (τ := τ) (J := J)
        hzero hi_eq
  · intro i hi_pos
    -- Positive-active rows occupy the fixed scaled block, so vanishing of the map kills them.
    exact
      P.linearizedConstraintPairing_eq_zero_of_mem_positiveActive_of_scaledZeroFaceCorrectionMap_eq_zero
        (xStar := xStar) (w := w) (lamStar := lamStar) (Cpos := Cpos) (τ := τ) (J := J)
        hCpos_nonneg hzero hi_pos
  · intro i hi_zeroFace
    rcases hzeroFace hi_zeroFace with ⟨hi_active, hlam_zero, hv0_zero⟩
    by_cases hiJ : i ∈ J
    · have hi_pos :
          i ∉
            problem.positiveActiveIneqIndexSet (pointEquiv xStar) lamStar := by
        intro hi_pos
        have hlam_pos :
            0 < lamStar i :=
          (problem.mem_positiveActiveIneqIndexSet_iff (pointEquiv xStar) lamStar i).1 hi_pos |>.2
        linarith
      have hi_ineq : i ∈ problem.ineqIndices :=
        (problem.mem_activeIneqIndexSet_iff (pointEquiv xStar) i).1 hi_active |>.1
      have hi_eq :
          i ∉ problem.eqIndices := by
        have hdisj : Disjoint problem.eqIndices problem.ineqIndices := by
          simpa [ConstrainedOptimizationProblem.eqIndices, ConstrainedOptimizationProblem.ineqIndices]
            using problem.eqIndices_disjoint_ineqIndices
        exact fun hmem ↦ Set.disjoint_left.mp hdisj hmem hi_ineq
      have hpair_zero :
          pairing w i = 0 := by
        exact
          P.linearizedConstraintPairing_eq_zero_of_mem_selectedFace_of_scaledZeroFaceCorrectionMap_eq_zero
            (xStar := xStar) (w := w) (lamStar := lamStar) (Cpos := Cpos) (τ := τ) (J := J)
            hτ_nonneg hzero hiJ hi_eq hi_pos
      -- Selected zero-face rows are corrected all the way to equality.
      have hpair_nonneg : 0 ≤ pairing w i := by
        simpa [hpair_zero]
      simpa [pairing] using hpair_nonneg
    · have hw_lower :
          pairing w i ≥ pairing u i - Lpair * ‖u - w‖ := by
        simpa [pairing, problem] using hLpair u w i hi_active
      have hu_margin :
          Lpair * ‖u - w‖ ≤ pairing u i := hmargin hi_zeroFace hiJ
      -- Omitted rows stay nonnegative because their original margin absorbs the Lipschitz loss.
      linarith

/-- Helper for Chapter09 Theorem 9.1.3: vanishing of the scaled face-correction map already
forces the whole KKT-weighted linearized pairing to vanish. -/
lemma weightedConstraintPairing_eq_zero_of_scaledZeroFaceCorrectionMap_eq_zero
    (P : QuadraticProgram n me mi) (xStar w : Point) (lamStar : Fin (me + mi) → ℝ)
    (hKKT :
      P.toConstrainedOptimizationProblem.IsKKTPoint (pointEquiv xStar) lamStar)
    (Cpos τ : ℝ) (J : Finset (Fin (me + mi))) (hCpos_nonneg : 0 ≤ Cpos)
    (hzero : P.scaledZeroFaceCorrectionMap xStar lamStar Cpos τ J w = 0) :
    (∑ i : Fin (me + mi),
      lamStar i *
        P.toConstrainedOptimizationProblem.linearizedConstraintPairing
          (pointEquiv xStar) (pointEquiv w) i) = 0 := by
  classical
  let problem := P.toConstrainedOptimizationProblem
  let activePos : Finset (Fin (me + mi)) :=
    Finset.univ.filter (fun i ↦ i ∈ problem.positiveActiveIneqIndexSet (pointEquiv xStar) lamStar)
  have hrewrite :
      ∑ i : Fin (me + mi),
          lamStar i * problem.linearizedConstraintPairing (pointEquiv xStar) (pointEquiv w) i =
        Finset.sum activePos
          (fun i ↦ lamStar i * problem.linearizedConstraintPairing (pointEquiv xStar) (pointEquiv w) i) := by
    -- Outside the positive-active block, every weighted term vanishes by equality feasibility or
    -- by the KKT multiplier support.
    refine (Finset.sum_subset (by intro i hi; simp [activePos]) ?_).symm
    intro i _ hi_not_mem
    have hi_not_pos :
        i ∉ problem.positiveActiveIneqIndexSet (pointEquiv xStar) lamStar := by
      simpa [activePos] using hi_not_mem
    have hi_union : i ∈ problem.eqIndices ∪ problem.ineqIndices := by
      change
        i ∈ P.toStandardConstrainedOptimizationProblem.eqIndices ∪
          P.toStandardConstrainedOptimizationProblem.ineqIndices
      rw [P.toStandardConstrainedOptimizationProblem.eqIndices_union_ineqIndices]
      simp
    rcases hi_union with hi_eq | hi_ineq
    · rw [P.linearizedConstraintPairing_eq_zero_of_mem_eqIndices_of_scaledZeroFaceCorrectionMap_eq_zero
        (xStar := xStar) (w := w) (lamStar := lamStar) (Cpos := Cpos) (τ := τ) (J := J)
        hzero hi_eq, mul_zero]
    · rw [hKKT.multiplier_eq_zero_of_not_mem_positiveActiveIneqIndexSet hi_ineq hi_not_pos, zero_mul]
  rw [hrewrite]
  -- The remaining positive-active terms vanish because the face-correction map kills that block.
  refine Finset.sum_eq_zero ?_
  intro i hi
  have hi_pos :
      i ∈ problem.positiveActiveIneqIndexSet (pointEquiv xStar) lamStar := by
    simpa [activePos] using hi
  rw [P.linearizedConstraintPairing_eq_zero_of_mem_positiveActive_of_scaledZeroFaceCorrectionMap_eq_zero
    (xStar := xStar) (w := w) (lamStar := lamStar) (Cpos := Cpos) (τ := τ) (J := J)
    hCpos_nonneg hzero hi_pos, mul_zero]

/-- Helper for Chapter09 Theorem 9.1.3: the weighted-zero unit slice remains compact after
intersecting with a closed ball around the reference direction. -/
lemma isCompact_localUnitWeightedZeroSlice
    (P : QuadraticProgram n me mi) (xStar v0 : Point) (lamStar : Fin (me + mi) → ℝ)
    (hKKT :
      P.toConstrainedOptimizationProblem.IsKKTPoint (pointEquiv xStar) lamStar)
    (r : ℝ) :
    IsCompact
      {u : Point |
          ‖u‖ = 1 ∧
            pointEquiv u ∈
              P.toConstrainedOptimizationProblem.linearizedFeasibleDirectionSet
                (pointEquiv xStar) ∧
            (∑ i : Fin (me + mi),
              lamStar i *
                P.toConstrainedOptimizationProblem.linearizedConstraintPairing
                  (pointEquiv xStar) (pointEquiv u) i) = 0 ∧
            dist u v0 ≤ r} := by
  let problem := P.toConstrainedOptimizationProblem
  let weighted : Point → ℝ :=
    fun u ↦
      ∑ i : Fin (me + mi),
        lamStar i *
          problem.linearizedConstraintPairing (pointEquiv xStar) (pointEquiv u) i
  let zeroSlice : Set Point :=
    {u : Point |
      ‖u‖ = 1 ∧
        pointEquiv u ∈ problem.linearizedFeasibleDirectionSet (pointEquiv xStar) ∧
        weighted u = 0}
  have hzeroCompact : IsCompact zeroSlice := by
    -- The global weighted-zero unit slice is already compact.
    simpa [zeroSlice, weighted, problem] using P.isCompact_unitWeightedZeroSlice xStar lamStar hKKT
  have hsliceEq :
      {u : Point |
          ‖u‖ = 1 ∧
            pointEquiv u ∈ problem.linearizedFeasibleDirectionSet (pointEquiv xStar) ∧
            weighted u = 0 ∧
            dist u v0 ≤ r} =
        zeroSlice ∩ Metric.closedBall v0 r := by
    ext u
    simp [zeroSlice, and_assoc]
  rw [hsliceEq]
  -- Intersect the compact zero slice with the closed ball that localizes the later cover.
  exact hzeroCompact.inter_right Metric.isClosed_closedBall

/-- Helper for Chapter09 Theorem 9.1.3: finitely many pairings that are strictly positive at a
chart center stay above half of their base value on a small neighborhood of that center. -/
lemma positiveFacePairings_half_lowerBound_near_point
    (P : QuadraticProgram n me mi) (xStar z : Point) (s : Finset (Fin (me + mi))) :
    ∃ ε > 0,
      ∀ u : Point,
        dist u z < ε →
        ∀ i ∈ s,
          0 <
            P.toConstrainedOptimizationProblem.linearizedConstraintPairing
              (pointEquiv xStar) (pointEquiv z) i →
          P.toConstrainedOptimizationProblem.linearizedConstraintPairing
              (pointEquiv xStar) (pointEquiv z) i / 2 <
            P.toConstrainedOptimizationProblem.linearizedConstraintPairing
              (pointEquiv xStar) (pointEquiv u) i := by
  classical
  let problem := P.toConstrainedOptimizationProblem
  let pairing : Fin (me + mi) → Point → ℝ :=
    fun i u ↦ problem.linearizedConstraintPairing (pointEquiv xStar) (pointEquiv u) i
  have hpairing_cont (i : Fin (me + mi)) : Continuous (pairing i) := by
    -- Each row pairing is a continuous linear functional after the Euclidean coordinate change.
    dsimp [pairing]
    exact
      (fderiv ℝ (problem.constraint i) (pointEquiv xStar)).continuous.comp
        (EuclideanSpace.equiv (Fin n) ℝ).continuous
  refine Finset.induction_on s ?_ ?_
  · refine ⟨1, by norm_num, ?_⟩
    intro u hu i hi
    simpa using hi
  · intro k s hk_not_mem ih
    by_cases hk_pos :
        0 <
          P.toConstrainedOptimizationProblem.linearizedConstraintPairing
            (pointEquiv xStar) (pointEquiv z) k
    · have hk_half_pos :
          0 <
            P.toConstrainedOptimizationProblem.linearizedConstraintPairing
              (pointEquiv xStar) (pointEquiv z) k / 2 := by
        linarith
      rcases
          (Metric.continuousAt_iff.1 (hpairing_cont k).continuousAt)
            (P.toConstrainedOptimizationProblem.linearizedConstraintPairing
                (pointEquiv xStar) (pointEquiv z) k / 2)
            hk_half_pos with
        ⟨εk, hεk_pos, hεk⟩
      rcases ih with ⟨εs, hεs_pos, hεs⟩
      refine ⟨min εk εs, lt_min hεk_pos hεs_pos, ?_⟩
      intro u hu i hi hi_pos
      rcases Finset.mem_insert.mp hi with hi_eq | hi_s
      · have hu_k : dist u z < εk := lt_of_lt_of_le hu (min_le_left _ _)
        subst hi_eq
        have habs :
            |pairing i u - pairing i z| < pairing i z / 2 := by
          simpa [pairing, Real.dist_eq] using hεk hu_k
        have habs' := abs_sub_lt_iff.mp habs
        linarith [habs'.2]
      · exact hεs u (lt_of_lt_of_le hu (min_le_right _ _)) i hi_s hi_pos
    · rcases ih with ⟨εs, hεs_pos, hεs⟩
      refine ⟨εs, hεs_pos, ?_⟩
      intro u hu i hi hi_pos
      rcases Finset.mem_insert.mp hi with hi_eq | hi_s
      · exfalso
        subst hi_eq
        linarith
      · exact hεs u hu i hi_s hi_pos

/-- Helper for Chapter09 Theorem 9.1.3: if a zero-face row is already strictly positive at a
chart center `z`, then it stays uniformly positive on a small neighborhood of `z`. -/
lemma centerPositiveZeroFace_margin_near_point
    (P : QuadraticProgram n me mi) (xStar z : Point)
    (zeroFace : Finset (Fin (me + mi)))
    (hz_linearized :
      pointEquiv z ∈
        P.toConstrainedOptimizationProblem.linearizedFeasibleDirectionSet
          (pointEquiv xStar))
    (hzeroFace_active :
      ∀ ⦃i : Fin (me + mi)⦄,
        i ∈ zeroFace →
        i ∈ P.toConstrainedOptimizationProblem.activeIneqIndexSet (pointEquiv xStar)) :
    let problem := P.toConstrainedOptimizationProblem
    let pairing : Point → Fin (me + mi) → ℝ :=
      fun u i ↦ problem.linearizedConstraintPairing (pointEquiv xStar) (pointEquiv u) i
    ∃ ε > 0,
      ∀ u : Point,
        dist u z < ε →
        ∀ i : Fin (me + mi),
          i ∈ zeroFace →
          i ∉ zeroFace.filter (fun j ↦ pairing z j = 0) →
          pairing z i / 2 < pairing u i := by
  classical
  let problem := P.toConstrainedOptimizationProblem
  let pairing : Point → Fin (me + mi) → ℝ :=
    fun u i ↦ problem.linearizedConstraintPairing (pointEquiv xStar) (pointEquiv u) i
  rcases
      P.positiveFacePairings_half_lowerBound_near_point xStar z zeroFace with
    ⟨ε, hε_pos, hε⟩
  rcases (problem.mem_linearizedFeasibleDirectionSet_iff_explicit
      (pointEquiv xStar) (pointEquiv z)).1 hz_linearized with
    ⟨_, _, _, hz_nonneg⟩
  refine ⟨ε, hε_pos, ?_⟩
  intro u hu i hi_zeroFace hi_notJ
  have hi_active : i ∈ problem.activeIneqIndexSet (pointEquiv xStar) :=
    hzeroFace_active hi_zeroFace
  have hz_pair_nonneg : 0 ≤ pairing z i := hz_nonneg i hi_active
  have hz_pair_ne : pairing z i ≠ 0 := by
    intro hz_pair_zero
    exact hi_notJ (by
      refine Finset.mem_filter.mpr ?_
      exact ⟨hi_zeroFace, hz_pair_zero⟩)
  have hz_pair_pos : 0 < pairing z i := lt_of_le_of_ne hz_pair_nonneg (Ne.symm hz_pair_ne)
  -- The chart-center row is positive, so the generic half-lower-bound lemma applies.
  exact hε u hu i hi_zeroFace hz_pair_pos

/-- Helper for Chapter09 Theorem 9.1.3: once an open set covers the local weighted-zero slice,
continuity and compactness force the weighted pairing to stay uniformly positive on the local
unit slice outside that cover. -/
lemma weightedPositiveInf_on_localUnitSliceComplement
    (P : QuadraticProgram n me mi) (xStar v0 : Point) (lamStar : Fin (me + mi) → ℝ)
    (hKKT :
      P.toConstrainedOptimizationProblem.IsKKTPoint (pointEquiv xStar) lamStar)
    (r : ℝ) (U : Set Point) (hU_open : IsOpen U)
    (hzero_subset :
      {u : Point |
          ‖u‖ = 1 ∧
            pointEquiv u ∈
              P.toConstrainedOptimizationProblem.linearizedFeasibleDirectionSet
                (pointEquiv xStar) ∧
            (∑ i : Fin (me + mi),
              lamStar i *
                P.toConstrainedOptimizationProblem.linearizedConstraintPairing
                  (pointEquiv xStar) (pointEquiv u) i) = 0 ∧
            dist u v0 ≤ r} ⊆ U) :
    ∃ m > 0,
      ∀ u : Point,
        ‖u‖ = 1 →
        pointEquiv u ∈
          P.toConstrainedOptimizationProblem.linearizedFeasibleDirectionSet (pointEquiv xStar) →
        dist u v0 ≤ r →
        u ∉ U →
        m ≤
          ∑ i : Fin (me + mi),
            lamStar i *
              P.toConstrainedOptimizationProblem.linearizedConstraintPairing
                (pointEquiv xStar) (pointEquiv u) i := by
  classical
  let problem := P.toConstrainedOptimizationProblem
  let weighted : Point → ℝ :=
    fun u ↦
      ∑ i : Fin (me + mi),
        lamStar i *
          problem.linearizedConstraintPairing (pointEquiv xStar) (pointEquiv u) i
  let localUnitSlice : Set Point :=
    {u : Point |
      ‖u‖ = 1 ∧
        pointEquiv u ∈ problem.linearizedFeasibleDirectionSet (pointEquiv xStar) ∧
        dist u v0 ≤ r}
  have hlocalUnitCompact : IsCompact localUnitSlice := by
    let unitSlice : Set Point :=
      {u : Point |
        ‖u‖ = 1 ∧ pointEquiv u ∈ problem.linearizedFeasibleDirectionSet (pointEquiv xStar)}
    have hunitCompact : IsCompact unitSlice := by
      -- The local slice starts from the compact global unit linearized-feasible slice.
      simpa [unitSlice, problem] using P.isCompact_unitLinearizedFeasibleSlice xStar lamStar hKKT
    have hsliceEq :
        localUnitSlice = unitSlice ∩ Metric.closedBall v0 r := by
      ext u
      simp [localUnitSlice, unitSlice, and_assoc]
    rw [hsliceEq]
    -- The local unit slice is the closed-ball truncation of the compact global unit slice.
    exact hunitCompact.inter_right Metric.isClosed_closedBall
  have hweighted_cont : Continuous weighted := by
    -- The weighted pairing is a finite sum of continuous linearized pairings.
    dsimp [weighted]
    fun_prop
  have hcompCompact : IsCompact (localUnitSlice \ U) := hlocalUnitCompact.diff hU_open
  obtain ⟨m, hm_pos, hm_lower⟩ :=
    hcompCompact.exists_forall_le' hweighted_cont.continuousOn (a := (0 : ℝ)) <| by
      intro u hu
      have hu_slice : u ∈ localUnitSlice := hu.1
      have hu_notU : u ∉ U := hu.2
      rcases hu_slice with ⟨hu_norm, hu_linearized, hu_dist⟩
      have hnonneg :
          0 ≤ weighted u := by
        -- Linearized feasibility keeps the KKT-weighted pairing nonnegative.
        simpa [weighted, problem] using
          P.weightedConstraintPairing_nonneg_of_linearizedFeasibleDirection
            (xStar := xStar) (d := u) lamStar hKKT hu_linearized
      have hne : weighted u ≠ 0 := by
        intro hzero
        exact hu_notU (hzero_subset ⟨hu_norm, hu_linearized, hzero, hu_dist⟩)
      -- Outside the open cover, the weighted pairing cannot vanish on the local unit slice.
      exact lt_of_le_of_ne hnonneg (Ne.symm hne)
  refine ⟨m, hm_pos, ?_⟩
  intro u hu_norm hu_linearized hu_dist hu_notU
  exact hm_lower u ⟨⟨hu_norm, hu_linearized, hu_dist⟩, hu_notU⟩

/-- Helper for Chapter09 Theorem 9.1.3: for the selected zero-face set
`J(u) = zeroFace.filter (fun i ↦ pairing u i ≤ τ * weighted u)`, the scaled face-correction map
is already controlled by the weighted pairing. -/
lemma selectedZeroFace_scaledMap_norm_le_weightedPairing
    (P : QuadraticProgram n me mi) (xStar v0 u : Point) (lamStar : Fin (me + mi) → ℝ)
    (Cpos τ : ℝ)
    (J : Finset (Fin (me + mi)))
    (hKKT :
      P.toConstrainedOptimizationProblem.IsKKTPoint (pointEquiv xStar) lamStar)
    (hCpos_nonneg : 0 ≤ Cpos) (hτ_nonneg : 0 ≤ τ)
    (hu_linearized :
      pointEquiv u ∈
        P.toConstrainedOptimizationProblem.linearizedFeasibleDirectionSet (pointEquiv xStar))
    (hCpos :
      ∀ i :
          Fin (me + mi),
        i ∈
          P.toConstrainedOptimizationProblem.positiveActiveIneqIndexSet
            (pointEquiv xStar) lamStar →
        P.toConstrainedOptimizationProblem.linearizedConstraintPairing
            (pointEquiv xStar) (pointEquiv u) i ≤
          Cpos *
            (∑ j : Fin (me + mi),
              lamStar j *
                P.toConstrainedOptimizationProblem.linearizedConstraintPairing
                  (pointEquiv xStar) (pointEquiv u) j))
    (hJ :
      ∀ i : Fin (me + mi),
        i ∈ J →
          i ∈ P.toConstrainedOptimizationProblem.activeIneqIndexSet (pointEquiv xStar) ∧
            P.toConstrainedOptimizationProblem.linearizedConstraintPairing
                (pointEquiv xStar) (pointEquiv u) i ≤
              τ *
                (∑ j : Fin (me + mi),
                  lamStar j *
                    P.toConstrainedOptimizationProblem.linearizedConstraintPairing
                      (pointEquiv xStar) (pointEquiv u) j)) :
    let problem := P.toConstrainedOptimizationProblem
    let pairing : Fin (me + mi) → ℝ :=
      fun i ↦ problem.linearizedConstraintPairing (pointEquiv xStar) (pointEquiv u) i
    let weighted : ℝ :=
      ∑ i : Fin (me + mi), lamStar i * pairing i
    ‖P.scaledZeroFaceCorrectionMap xStar lamStar Cpos τ J u‖ ≤ weighted := by
  classical
  let problem := P.toConstrainedOptimizationProblem
  let pairing : Fin (me + mi) → ℝ :=
    fun i ↦ problem.linearizedConstraintPairing (pointEquiv xStar) (pointEquiv u) i
  let weighted : ℝ :=
    ∑ i : Fin (me + mi), lamStar i * pairing i
  let eqSet : Finset (Fin (me + mi)) := Finset.univ.filter (fun i ↦ i ∈ problem.eqIndices)
  let activePos : Finset (Fin (me + mi)) :=
    Finset.univ.filter (fun i ↦ i ∈ problem.positiveActiveIneqIndexSet (pointEquiv xStar) lamStar)
  have hweighted_nonneg : 0 ≤ weighted := by
    -- Linearized feasibility keeps the KKT-weighted pairing nonnegative.
    simpa [weighted, pairing, problem] using
      P.weightedConstraintPairing_nonneg_of_linearizedFeasibleDirection
        (xStar := xStar) (d := u) lamStar hKKT hu_linearized
  rcases (problem.mem_linearizedFeasibleDirectionSet_iff_explicit
      (pointEquiv xStar) (pointEquiv u)).1 hu_linearized with
    ⟨_, _, hEqPairing, hIneqPairing⟩
  have hPos_nonneg : ∀ i ∈ activePos, 0 ≤ pairing i := by
    intro i hi_pos
    have hi_pos_set :
        i ∈ problem.positiveActiveIneqIndexSet (pointEquiv xStar) lamStar := by
      simpa [activePos] using hi_pos
    have hi_active :
        i ∈ problem.activeIneqIndexSet (pointEquiv xStar) :=
      (problem.mem_positiveActiveIneqIndexSet_iff (pointEquiv xStar) lamStar i).1 hi_pos_set |>.1
    exact hIneqPairing i hi_active
  have hJ_nonneg : ∀ i ∈ J, 0 ≤ pairing i := by
    intro i hiJ
    have hi_active :
        i ∈ problem.activeIneqIndexSet (pointEquiv xStar) := (hJ i hiJ).1
    exact hIneqPairing i hi_active
  have hJ_bound : ∀ i ∈ J, pairing i ≤ τ * weighted := by
    intro i hiJ
    exact (hJ i hiJ).2
  have hnorm :
      ‖fun i ↦
          if i ∈ problem.eqIndices then pairing i
          else if i ∈ problem.positiveActiveIneqIndexSet (pointEquiv xStar) lamStar then
            (Cpos + 1)⁻¹ * pairing i
          else if i ∈ J then
            (τ + 1)⁻¹ * pairing i
          else
            0‖ ≤
        weighted := by
    -- Rewrite the face map into the coordinatewise selection norm estimate.
    simpa [pairing, weighted, eqSet, activePos, problem] using
      (scaledFaceSelection_norm_le_of_coordinate_bounds
      (pairing := pairing)
      (eqSet := eqSet)
      (activePos := activePos)
      (J := J)
      (w := weighted)
      (Cpos := Cpos)
      (τ := τ)
      hweighted_nonneg
      hCpos_nonneg
      hτ_nonneg
      (by
        intro i hi_eqSet
        exact hEqPairing i (by simpa [eqSet] using hi_eqSet))
      hPos_nonneg
      (by
        intro i hi_activePos
        exact hCpos i (by simpa [activePos] using hi_activePos))
      hJ_nonneg
      hJ_bound)
  have hmap_eq :
      (P.scaledZeroFaceCorrectionMap xStar lamStar Cpos τ J) u =
        fun i ↦
          if i ∈ problem.eqIndices then pairing i
          else if i ∈ problem.positiveActiveIneqIndexSet (pointEquiv xStar) lamStar then
            (Cpos + 1)⁻¹ * pairing i
          else if i ∈ J then
            (τ + 1)⁻¹ * pairing i
          else
            0 := by
    ext i
    simp [P.scaledZeroFaceCorrectionMap_apply, pairing, problem]
  rw [hmap_eq]
  exact hnorm

/-- Helper for Chapter09 Theorem 9.1.3: dividing a linearized-feasible direction by a nonnegative
weighted pairing keeps it inside the linearized-feasible cone. -/
lemma invWeightedConstraintPairing_smul_mem_linearizedFeasibleDirectionSet
    (P : QuadraticProgram n me mi) (xStar u : Point) (lamStar : Fin (me + mi) → ℝ)
    (hu_linearized :
      pointEquiv u ∈
        P.toConstrainedOptimizationProblem.linearizedFeasibleDirectionSet (pointEquiv xStar))
    (hu_weighted_nonneg :
      0 ≤
        (∑ i : Fin (me + mi),
          lamStar i *
            P.toConstrainedOptimizationProblem.linearizedConstraintPairing
              (pointEquiv xStar) (pointEquiv u) i)) :
    pointEquiv
        (((∑ i : Fin (me + mi),
              lamStar i *
                P.toConstrainedOptimizationProblem.linearizedConstraintPairing
                  (pointEquiv xStar) (pointEquiv u) i)⁻¹) • u) ∈
      P.toConstrainedOptimizationProblem.linearizedFeasibleDirectionSet (pointEquiv xStar) := by
  -- The linearized-feasible cone is closed under nonnegative scaling.
  simpa using
    P.smul_mem_linearizedFeasibleDirectionSet (xStar := xStar) (d := u) hu_linearized
      (t := (∑ i : Fin (me + mi),
        lamStar i *
          P.toConstrainedOptimizationProblem.linearizedConstraintPairing
            (pointEquiv xStar) (pointEquiv u) i)⁻¹)
      (inv_nonneg.mpr hu_weighted_nonneg)

/-- Helper for Chapter09 Theorem 9.1.3: normalizing by a positive weighted pairing makes that
weighted pairing equal to `1`. -/
lemma weightedConstraintPairing_invWeighted_smul_eq_one
    (P : QuadraticProgram n me mi) (xStar u : Point) (lamStar : Fin (me + mi) → ℝ)
    (hu_weighted_pos :
      0 <
        (∑ i : Fin (me + mi),
          lamStar i *
            P.toConstrainedOptimizationProblem.linearizedConstraintPairing
              (pointEquiv xStar) (pointEquiv u) i)) :
    (∑ i : Fin (me + mi),
      lamStar i *
        P.toConstrainedOptimizationProblem.linearizedConstraintPairing
          (pointEquiv xStar)
          (pointEquiv
            (((∑ i : Fin (me + mi),
                  lamStar i *
                    P.toConstrainedOptimizationProblem.linearizedConstraintPairing
                      (pointEquiv xStar) (pointEquiv u) i)⁻¹) • u)) i) = 1 := by
  let problem := P.toConstrainedOptimizationProblem
  let weighted : Point → ℝ :=
    fun z ↦
      ∑ i : Fin (me + mi),
        lamStar i *
          problem.linearizedConstraintPairing (pointEquiv xStar) (pointEquiv z) i
  have hu_weighted_ne : weighted u ≠ 0 := ne_of_gt hu_weighted_pos
  -- Homogeneity turns the weighted pairing of the normalized direction into `weighted u / weighted u`.
  calc
    weighted (((weighted u)⁻¹) • u) = (weighted u)⁻¹ * weighted u := by
      simpa [weighted, problem] using
        P.weightedConstraintPairing_smul (xStar := xStar) (d := u) lamStar (weighted u)⁻¹
    _ = 1 := by
      field_simp [hu_weighted_ne]

/-- Helper for Chapter09 Theorem 9.1.3: scaling a weighted-zero witness back from a positive
normalization preserves linearized feasibility and rescales the distance bound. -/
lemma scaleBack_rawWeightedZeroWitness_of_normalizedWitness
    (P : QuadraticProgram n me mi) (xStar u w1 : Point) (lamStar : Fin (me + mi) → ℝ)
    {α K : ℝ}
    (hα_pos : 0 < α)
    (hw1_linearized :
      pointEquiv w1 ∈
        P.toConstrainedOptimizationProblem.linearizedFeasibleDirectionSet (pointEquiv xStar))
    (hw1_weighted :
      (∑ i : Fin (me + mi),
        lamStar i *
          P.toConstrainedOptimizationProblem.linearizedConstraintPairing
            (pointEquiv xStar) (pointEquiv w1) i) = 0)
    (huw1 :
      ‖α⁻¹ • u - w1‖ ≤ K) :
    let w : Point := α • w1
    pointEquiv w ∈
        P.toConstrainedOptimizationProblem.linearizedFeasibleDirectionSet (pointEquiv xStar) ∧
      (∑ i : Fin (me + mi),
        lamStar i *
          P.toConstrainedOptimizationProblem.linearizedConstraintPairing
            (pointEquiv xStar) (pointEquiv w) i) = 0 ∧
      ‖u - w‖ ≤ K * α := by
  let problem := P.toConstrainedOptimizationProblem
  let weighted : Point → ℝ :=
    fun z ↦
      ∑ i : Fin (me + mi),
        lamStar i *
          problem.linearizedConstraintPairing (pointEquiv xStar) (pointEquiv z) i
  let w : Point := α • w1
  have hα_nonneg : 0 ≤ α := hα_pos.le
  have hw_linearized :
      pointEquiv w ∈ problem.linearizedFeasibleDirectionSet (pointEquiv xStar) := by
    -- Linearized-feasibility is homogeneous on the cone, so scaling back preserves it.
    simpa [w] using
      P.smul_mem_linearizedFeasibleDirectionSet (xStar := xStar) (d := w1) hw1_linearized
        (t := α) hα_nonneg
  have hw_weighted_zero :
      (∑ i : Fin (me + mi),
        lamStar i *
          problem.linearizedConstraintPairing (pointEquiv xStar) (pointEquiv w) i) = 0 := by
    -- Weighted-zero also scales homogeneously.
    calc
      (∑ i : Fin (me + mi),
        lamStar i *
          problem.linearizedConstraintPairing (pointEquiv xStar) (pointEquiv w) i) =
          α *
            (∑ i : Fin (me + mi),
              lamStar i *
                problem.linearizedConstraintPairing (pointEquiv xStar) (pointEquiv w1) i) := by
        simpa [w, problem] using
          P.weightedConstraintPairing_smul (xStar := xStar) (d := w1) lamStar α
      _ = 0 := by rw [hw1_weighted, mul_zero]
  have hu_eq :
      u = α • (α⁻¹ • u) := by
    -- The positive scalar `α` reconstructs the original direction from its normalization.
    calc
      u = (1 : ℝ) • u := by simp
      _ = (α * α⁻¹) • u := by
            congr 1
            field_simp [hα_pos.ne']
      _ = α • (α⁻¹ • u) := by rw [smul_smul]
  have hsub :
      u - w = α • (α⁻¹ • u - w1) := by
    -- Rewrite the scaled-back difference so the norm rescales by `α`.
    calc
      u - w = α • (α⁻¹ • u) - α • w1 := by simpa [w] using congrArg (fun z : Point ↦ z - w) hu_eq
      _ = α • (α⁻¹ • u - w1) := by rw [smul_sub]
  have huw :
      ‖u - w‖ ≤ K * α := by
    -- The normalized error bound scales linearly with the positive factor `α`.
    calc
      ‖u - w‖ = ‖α • (α⁻¹ • u - w1)‖ := by rw [hsub]
      _ = α * ‖α⁻¹ • u - w1‖ := by
            rw [norm_smul, Real.norm_of_nonneg hα_nonneg]
      _ ≤ α * K := by
            gcongr
      _ = K * α := by ring
  refine ⟨hw_linearized, ?_, huw⟩
  simpa [w] using hw_weighted_zero

/-- Helper for Chapter09 Theorem 9.1.3: if an index lies in the fixed center zero face but not in
the selected threshold subset, then its pairing is strictly above the threshold. -/
lemma selectedZeroFace_threshold_lt_of_not_mem
    {pairing : Fin (me + mi) → ℝ} {zeroFace : Finset (Fin (me + mi))}
    {τ weighted : ℝ} {i : Fin (me + mi)}
    (hi_zeroFace : i ∈ zeroFace)
    (hi_not_mem : i ∉ zeroFace.filter (fun j ↦ pairing j ≤ τ * weighted)) :
    τ * weighted < pairing i := by
  have hi_not_le : ¬ pairing i ≤ τ * weighted := by
    -- Membership in the selected face is exactly the threshold inequality on the fixed zero face.
    intro hi_le
    exact hi_not_mem (Finset.mem_filter.mpr ⟨hi_zeroFace, hi_le⟩)
  exact lt_of_not_ge hi_not_le

/-- Helper for Chapter09 Theorem 9.1.3: the KKT-weighted linearized pairing stays uniformly small
near a weighted-zero reference direction. -/
lemma weightedConstraintPairing_lt_of_near_zeroSlicePoint
    (P : QuadraticProgram n me mi) (xStar v0 : Point) (lamStar : Fin (me + mi) → ℝ)
    {δ : ℝ} (hδ_pos : 0 < δ)
    (hv0_weighted :
      (∑ i : Fin (me + mi),
        lamStar i *
          P.toConstrainedOptimizationProblem.linearizedConstraintPairing
            (pointEquiv xStar) (pointEquiv v0) i) = 0) :
    ∃ ε > 0,
      ∀ u : Point,
        dist u v0 < ε →
        (∑ i : Fin (me + mi),
          lamStar i *
            P.toConstrainedOptimizationProblem.linearizedConstraintPairing
              (pointEquiv xStar) (pointEquiv u) i) < δ := by
  let problem := P.toConstrainedOptimizationProblem
  let weighted : Point → ℝ :=
    fun u ↦
      ∑ i : Fin (me + mi),
        lamStar i *
          problem.linearizedConstraintPairing (pointEquiv xStar) (pointEquiv u) i
  have hv0_weighted_zero : weighted v0 = 0 := by
    simpa [weighted, problem] using hv0_weighted
  have hweighted_cont : Continuous weighted := by
    -- The weighted pairing is a finite sum of continuous linearized pairings.
    dsimp [weighted]
    fun_prop
  rcases
      (Metric.continuousAt_iff.1 hweighted_cont.continuousAt) δ hδ_pos with
    ⟨ε, hε_pos, hε⟩
  refine ⟨ε, hε_pos, ?_⟩
  intro u hu_dist
  have habs : |weighted u| < δ := by
    -- At the weighted-zero base point, metric smallness is exactly an absolute-value estimate.
    simpa [hv0_weighted_zero, Real.dist_eq] using hε hu_dist
  exact (abs_lt.mp habs).2

/-- Helper for Chapter09 Theorem 9.1.3: scaling a finite family of continuous linear maps by a
positive scalar divides the common kernel-correction constant by the same factor. -/
lemma existsUniformKernelCorrection_of_pos_smul_finiteFamily
    {ι E F : Type*} [Fintype ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : ι → E →L[ℝ] F) {σ : ℝ} (hσ_pos : 0 < σ) :
    ∃ K ≥ 0,
      ∀ i : ι,
        ∀ x : E,
          ∃ y : E, (σ • f i) y = 0 ∧ ‖x - y‖ ≤ K * ‖(σ • f i) x‖ := by
  rcases existsUniformKernelCorrection_of_finiteFamily (f := f) with ⟨K0, hK0_nonneg, hK0⟩
  refine ⟨σ⁻¹ * K0, by positivity, ?_⟩
  intro i x
  rcases hK0 i x with ⟨y, hy_zero, hxy⟩
  refine ⟨y, ?_, ?_⟩
  · -- The same witness stays in the kernel after scaling the target map.
    simpa [smul_apply, hy_zero]
  · have hσ_nonneg : 0 ≤ σ := hσ_pos.le
    -- Rewrite the old bound in terms of the norm of the scaled residual.
    calc
      ‖x - y‖ ≤ K0 * ‖f i x‖ := hxy
      _ = (σ⁻¹ * K0) * ‖(σ • f i) x‖ := by
            rw [smul_apply, norm_smul, Real.norm_of_nonneg hσ_nonneg]
            field_simp [hσ_pos.ne']

/-- Helper for Chapter09 Theorem 9.1.3: the empty selected face already gives a uniformly
controlled base correction to a weighted-zero witness for every linearized-feasible direction. -/
lemma baseWeightedZeroCorrection_of_linearizedFeasibleDirection
    (P : QuadraticProgram n me mi) (xStar : Point) (lamStar : Fin (me + mi) → ℝ)
    (hKKT :
      P.toConstrainedOptimizationProblem.IsKKTPoint (pointEquiv xStar) lamStar) :
    ∃ Cpos ≥ 0, ∃ K ≥ 0,
      ∀ u : Point,
        pointEquiv u ∈
          P.toConstrainedOptimizationProblem.linearizedFeasibleDirectionSet (pointEquiv xStar) →
        ∃ w : Point,
          P.scaledZeroFaceCorrectionMap xStar lamStar Cpos 0 ∅ w = 0 ∧
          (∑ i : Fin (me + mi),
            lamStar i *
              P.toConstrainedOptimizationProblem.linearizedConstraintPairing
                (pointEquiv xStar) (pointEquiv w) i) = 0 ∧
          ‖u - w‖ ≤
            K *
              (∑ i : Fin (me + mi),
                lamStar i *
                  P.toConstrainedOptimizationProblem.linearizedConstraintPairing
                    (pointEquiv xStar) (pointEquiv u) i) := by
  let problem := P.toConstrainedOptimizationProblem
  let weighted : Point → ℝ :=
    fun u ↦
      ∑ i : Fin (me + mi),
        lamStar i *
          problem.linearizedConstraintPairing (pointEquiv xStar) (pointEquiv u) i
  rcases P.positiveActivePairing_le_mul_weightedPairing xStar lamStar hKKT with
    ⟨Cpos, hCpos_nonneg, hCpos⟩
  let baseMap : Point →L[ℝ] (Fin (me + mi) → ℝ) :=
    P.scaledZeroFaceCorrectionMap xStar lamStar Cpos 0 ∅
  rcases existsKernelCorrection_of_finiteDimensional (f := baseMap) with
    ⟨K, hK_nonneg, hK⟩
  refine ⟨Cpos, hCpos_nonneg, K, hK_nonneg, ?_⟩
  intro u hu_linearized
  rcases hK u with ⟨w, hw_zero, huw_map⟩
  have hmap_bound : ‖baseMap u‖ ≤ weighted u := by
    -- The empty-face correction map is already dominated by the weighted pairing on the cone.
    simpa [baseMap, weighted, problem] using
      P.selectedZeroFace_scaledMap_norm_le_weightedPairing
        (xStar := xStar) (v0 := xStar) (u := u) (lamStar := lamStar)
        (Cpos := Cpos) (τ := 0) (J := ∅) hKKT hCpos_nonneg (by norm_num) hu_linearized
        (by
          intro i hi_pos
          exact hCpos u hu_linearized i hi_pos)
        (by
          intro i hi_empty
          simpa using hi_empty)
  have hw_weighted :
      (∑ i : Fin (me + mi),
        lamStar i *
          problem.linearizedConstraintPairing (pointEquiv xStar) (pointEquiv w) i) = 0 := by
    -- Vanishing of the empty-face map already forces the full KKT-weighted pairing to vanish.
    simpa [problem] using
      P.weightedConstraintPairing_eq_zero_of_scaledZeroFaceCorrectionMap_eq_zero
        (xStar := xStar) (w := w) (lamStar := lamStar) hKKT
        (Cpos := Cpos) (τ := 0) (J := ∅) hCpos_nonneg hw_zero
  refine ⟨w, hw_zero, hw_weighted, ?_⟩
  -- Compose the kernel-correction bound with the face-map estimate.
  exact le_trans huw_map (mul_le_mul_of_nonneg_left hmap_bound hK_nonneg)

/-- Helper for Chapter09 Theorem 9.1.3: on the kernel of the fixed base face map, the selected
row map keeps only the chosen linearized constraint pairings. -/
def selectedKernelMap
    (P : QuadraticProgram n me mi) (xStar : Point) (lamStar : Fin (me + mi) → ℝ)
    (Cpos : ℝ) (J : Finset (Fin (me + mi))) :
    (P.scaledZeroFaceCorrectionMap xStar lamStar Cpos 0 ∅).ker →L[ℝ]
      (Fin (me + mi) → ℝ) :=
  let problem := P.toConstrainedOptimizationProblem
  let baseKer := (P.scaledZeroFaceCorrectionMap xStar lamStar Cpos 0 ∅).ker
  let baseKerSubtype : baseKer →L[ℝ] Point :=
    ⟨Submodule.subtype baseKer, (Submodule.subtype baseKer).continuous_of_finiteDimensional⟩
  let pointEquivL : Point →L[ℝ] (Fin n → ℝ) :=
    (EuclideanSpace.equiv (Fin n) ℝ).toContinuousLinearMap
  let pairingMap : Fin (me + mi) → baseKer →L[ℝ] ℝ :=
    fun i ↦
      ((fderiv ℝ (problem.constraint i) (pointEquiv xStar)).comp pointEquivL).comp
        baseKerSubtype
  ContinuousLinearMap.pi fun i ↦ if i ∈ J then pairingMap i else 0

/-- Helper for Chapter09 Theorem 9.1.3: evaluating the selected kernel map exposes exactly the
chosen linearized pairing and kills every unselected row. -/
lemma selectedKernelMap_apply
    (P : QuadraticProgram n me mi) (xStar : Point) (lamStar : Fin (me + mi) → ℝ)
    (Cpos : ℝ) (J : Finset (Fin (me + mi)))
    (x : (P.scaledZeroFaceCorrectionMap xStar lamStar Cpos 0 ∅).ker)
    (i : Fin (me + mi)) :
    P.selectedKernelMap xStar lamStar Cpos J x i =
      if i ∈ J then
        P.toConstrainedOptimizationProblem.linearizedConstraintPairing
          (pointEquiv xStar) (pointEquiv (x : Point)) i
      else
        0 := by
  classical
  -- Evaluate the `ContinuousLinearMap.pi` coordinate and rewrite the stored pairing once.
  by_cases hiJ : i ∈ J
  · simp [selectedKernelMap, hiJ, ConstrainedOptimizationProblem.linearizedConstraintPairing_eq]
  · simp [selectedKernelMap, hiJ, ConstrainedOptimizationProblem.linearizedConstraintPairing_eq]

/-- Helper for Chapter09 Theorem 9.1.3: vanishing of the selected kernel map kills every selected
linearized pairing on the base-kernel source. -/
lemma linearizedConstraintPairing_eq_zero_of_mem_selectedKernelMap_eq_zero
    (P : QuadraticProgram n me mi) (xStar : Point) (lamStar : Fin (me + mi) → ℝ)
    (Cpos : ℝ) (J : Finset (Fin (me + mi)))
    (x : (P.scaledZeroFaceCorrectionMap xStar lamStar Cpos 0 ∅).ker)
    (hzero : P.selectedKernelMap xStar lamStar Cpos J x = 0)
    {i : Fin (me + mi)} (hiJ : i ∈ J) :
    P.toConstrainedOptimizationProblem.linearizedConstraintPairing
        (pointEquiv xStar) (pointEquiv (x : Point)) i = 0 := by
  have hcoord : P.selectedKernelMap xStar lamStar Cpos J x i = 0 := by
    simpa using congrArg (fun z ↦ z i) hzero
  -- On a selected row, the kernel map stores the raw linearized pairing without extra scaling.
  simpa [P.selectedKernelMap_apply, hiJ] using hcoord

/-- Helper for Chapter09 Theorem 9.1.3: every finite family of selected-row maps on the fixed
base kernel has one common kernel-repair constant. -/
lemma selectedZeroFaceRepair_onBaseKernel
    (P : QuadraticProgram n me mi) (xStar : Point) (lamStar : Fin (me + mi) → ℝ)
    (Cpos : ℝ) (centerZero : Finset (Fin (me + mi))) :
    ∃ K ≥ 0,
      ∀ J : Finset (Fin (me + mi)),
        J ⊆ centerZero →
        ∀ x : (P.scaledZeroFaceCorrectionMap xStar lamStar Cpos 0 ∅).ker,
          ∃ y : (P.scaledZeroFaceCorrectionMap xStar lamStar Cpos 0 ∅).ker,
            P.selectedKernelMap xStar lamStar Cpos J y = 0 ∧
            ‖x - y‖ ≤ K * ‖P.selectedKernelMap xStar lamStar Cpos J x‖ := by
  classical
  let ι := {J : Finset (Fin (me + mi)) // J ∈ centerZero.powerset}
  rcases
      existsUniformKernelCorrection_of_finiteFamily
        (f := fun s : ι ↦ P.selectedKernelMap xStar lamStar Cpos s.1) with
    ⟨K, hK_nonneg, hK⟩
  refine ⟨K, hK_nonneg, ?_⟩
  intro J hJ x
  -- Reindex the subset by the finite powerset family and reuse the uniform kernel bound.
  simpa using hK ⟨J, Finset.mem_powerset.mpr hJ⟩ x

/-- Helper for Chapter09 Theorem 9.1.3: the fixed center-zero rows can be repaired on the base
kernel to become coordinatewise nonnegative, with displacement controlled by the norm of the
negative part of those rows. -/
lemma centerZeroNonnegativeRepair_onBaseKernel
    (P : QuadraticProgram n me mi) (xStar : Point) (lamStar : Fin (me + mi) → ℝ)
    (Cpos : ℝ) (centerZero : Finset (Fin (me + mi))) :
    ∃ K ≥ 0,
      ∀ x : (P.scaledZeroFaceCorrectionMap xStar lamStar Cpos 0 ∅).ker,
        ∃ y : (P.scaledZeroFaceCorrectionMap xStar lamStar Cpos 0 ∅).ker,
          (∀ i : Fin (me + mi),
            i ∈ centerZero →
              0 ≤
                P.toConstrainedOptimizationProblem.linearizedConstraintPairing
                  (pointEquiv xStar) (pointEquiv (y : Point)) i) ∧
          ‖x - y‖ ≤
            K *
              ‖fun i ↦
                  if i ∈ centerZero then
                    max
                      (-
                        P.toConstrainedOptimizationProblem.linearizedConstraintPairing
                          (pointEquiv xStar) (pointEquiv (x : Point)) i)
                      0
                  else
                    0‖ := by
  classical
  let problem := P.toConstrainedOptimizationProblem
  let baseKer := (P.scaledZeroFaceCorrectionMap xStar lamStar Cpos 0 ∅).ker
  let coord : baseKer →L[ℝ] (Fin (me + mi) → ℝ) :=
    P.selectedKernelMap xStar lamStar Cpos centerZero
  let coordRange : baseKer →L[ℝ] coord.range := coord.rangeRestrict
  have hcoordRange_surj : Function.Surjective coordRange := by
    intro z
    rcases z with ⟨z, hz⟩
    rcases hz with ⟨x, rfl⟩
    exact ⟨x, rfl⟩
  let hRight :=
    ContinuousLinearMap.HasRightInverse.of_surjective_of_finiteDimensional
      (f := coordRange) hcoordRange_surj
  let rightInverse : coord.range →L[ℝ] baseKer := hRight.rightInverse
  rcases subspaceNonnegativeConeRepair_of_finiteDimensional (S := coord.range) with
    ⟨K0, hK0_nonneg, hK0⟩
  let K : ℝ := ‖rightInverse‖ * K0
  refine ⟨K, mul_nonneg (show 0 ≤ ‖rightInverse‖ from norm_nonneg rightInverse) hK0_nonneg, ?_⟩
  intro x
  rcases hK0 (coordRange x) with ⟨s, hs_nonneg, hs_bound⟩
  let y : baseKer := x - rightInverse (coordRange x - s)
  refine ⟨y, ?_, ?_⟩
  · intro i hi_center
    have hy_coordRange : coordRange y = s := by
      calc
        coordRange y = coordRange x - coordRange (rightInverse (coordRange x - s)) := by
          simp [y]
        _ = coordRange x - (coordRange x - s) := by
          rw [hRight.rightInverse_rightInverse]
        _ = s := by abel
    have hy_coord :
        coord y i = (s : Fin (me + mi) → ℝ) i := by
      simpa [coordRange] using
        congrArg (fun z : coord.range ↦ (z : Fin (me + mi) → ℝ) i) hy_coordRange
    have hpair :
        coord y i =
          P.toConstrainedOptimizationProblem.linearizedConstraintPairing
            (pointEquiv xStar) (pointEquiv (y : Point)) i := by
      simpa [coord, problem, hi_center] using
        P.selectedKernelMap_apply xStar lamStar Cpos centerZero y i
    -- Transport the repaired range coordinate back to the original linearized pairing.
    linarith [hs_nonneg i, hy_coord, hpair]
  · have hneg_vec :
        (fun i ↦ max (-((coordRange x : coord.range) : Fin (me + mi) → ℝ) i) 0) =
          fun i ↦
            if i ∈ centerZero then
              max
                (-
                  P.toConstrainedOptimizationProblem.linearizedConstraintPairing
                    (pointEquiv xStar) (pointEquiv (x : Point)) i)
                0
            else
              0 := by
      ext i
      by_cases hi : i ∈ centerZero
      · have hcoord_i :
            ((coordRange x : coord.range) : Fin (me + mi) → ℝ) i =
              P.toConstrainedOptimizationProblem.linearizedConstraintPairing
                (pointEquiv xStar) (pointEquiv (x : Point)) i := by
          simpa [coordRange, coord, problem, hi] using
            P.selectedKernelMap_apply xStar lamStar Cpos centerZero x i
        simp [hi, hcoord_i]
      · have hcoord_i :
            ((coordRange x : coord.range) : Fin (me + mi) → ℝ) i = 0 := by
          simpa [coordRange, coord, problem, hi] using
            P.selectedKernelMap_apply xStar lamStar Cpos centerZero x i
        simp [hi, hcoord_i]
    -- The right inverse lifts the repaired range point back to the base kernel with the same
    -- quantitative control up to its operator norm.
    calc
      ‖x - y‖ = ‖rightInverse (coordRange x - s)‖ := by simp [y]
      _ ≤ ‖rightInverse‖ * ‖coordRange x - s‖ := rightInverse.le_opNorm _
      _ ≤ ‖rightInverse‖ * (K0 * ‖fun i ↦ max (-((coordRange x : coord.range) : Fin (me + mi) → ℝ) i) 0‖) := by
            gcongr
      _ = K * ‖fun i ↦ max (-((coordRange x : coord.range) : Fin (me + mi) → ℝ) i) 0‖ := by
            simp [K, mul_assoc]
      _ = K *
            ‖fun i ↦
                if i ∈ centerZero then
                  max
                    (-
                      P.toConstrainedOptimizationProblem.linearizedConstraintPairing
                        (pointEquiv xStar) (pointEquiv (x : Point)) i)
                    0
                else
                  0‖ := by
            rw [hneg_vec]

/-- Helper for Chapter09 Theorem 9.1.3: on the fixed base kernel, killing the selected rows also
kills the corresponding scaled face-correction map. -/
lemma scaledZeroFaceCorrectionMap_eq_zero_of_baseKernel_and_selectedKernelMap_eq_zero
    (P : QuadraticProgram n me mi) (xStar : Point) (lamStar : Fin (me + mi) → ℝ)
    (Cpos τ : ℝ) (J : Finset (Fin (me + mi))) (hCpos_nonneg : 0 ≤ Cpos)
    (x : (P.scaledZeroFaceCorrectionMap xStar lamStar Cpos 0 ∅).ker)
    (hselected : P.selectedKernelMap xStar lamStar Cpos J x = 0) :
    P.scaledZeroFaceCorrectionMap xStar lamStar Cpos τ J (x : Point) = 0 := by
  classical
  let problem := P.toConstrainedOptimizationProblem
  have hbase :
      P.scaledZeroFaceCorrectionMap xStar lamStar Cpos 0 ∅ (x : Point) = 0 := x.2
  ext i
  by_cases hi_eq : i ∈ problem.eqIndices
  · have hpair_zero :
        problem.linearizedConstraintPairing (pointEquiv xStar) (pointEquiv (x : Point)) i = 0 := by
      -- The base-kernel condition already kills every equality row.
      exact
        P.linearizedConstraintPairing_eq_zero_of_mem_eqIndices_of_scaledZeroFaceCorrectionMap_eq_zero
          (xStar := xStar) (w := (x : Point)) (lamStar := lamStar) (Cpos := Cpos) (τ := 0) (J := ∅)
          hbase hi_eq
    -- On equality rows, the scaled face map records the unscaled pairing itself.
    rw [P.scaledZeroFaceCorrectionMap_apply (xStar := xStar) (u := (x : Point)) (lamStar := lamStar)
      (Cpos := Cpos) (τ := τ) (J := J) (i := i)]
    rw [if_pos hi_eq]
    simpa [problem, ConstrainedOptimizationProblem.linearizedConstraintPairing_eq] using hpair_zero
  · by_cases hi_pos : i ∈ problem.positiveActiveIneqIndexSet (pointEquiv xStar) lamStar
    · have hpair_zero :
          problem.linearizedConstraintPairing (pointEquiv xStar) (pointEquiv (x : Point)) i = 0 := by
        -- The base-kernel condition also kills the positive-active block.
        exact
          P.linearizedConstraintPairing_eq_zero_of_mem_positiveActive_of_scaledZeroFaceCorrectionMap_eq_zero
            (xStar := xStar) (w := (x : Point)) (lamStar := lamStar) (Cpos := Cpos) (τ := 0) (J := ∅)
            hCpos_nonneg hbase hi_pos
      -- Positive-active rows still vanish after reintroducing the selected block.
      rw [P.scaledZeroFaceCorrectionMap_apply (xStar := xStar) (u := (x : Point)) (lamStar := lamStar)
        (Cpos := Cpos) (τ := τ) (J := J) (i := i)]
      rw [if_neg hi_eq, if_pos hi_pos]
      rw [hpair_zero, mul_zero]
      simp
    · by_cases hiJ : i ∈ J
      · have hpair_zero :
            problem.linearizedConstraintPairing (pointEquiv xStar) (pointEquiv (x : Point)) i = 0 := by
          -- The selected kernel map stores exactly the chosen pairings on the base kernel.
          exact
            P.linearizedConstraintPairing_eq_zero_of_mem_selectedKernelMap_eq_zero
              (xStar := xStar) (lamStar := lamStar) (Cpos := Cpos) (J := J) x hselected hiJ
        -- Selected zero-face rows vanish once the second-stage kernel repair is applied.
        rw [P.scaledZeroFaceCorrectionMap_apply (xStar := xStar) (u := (x : Point)) (lamStar := lamStar)
          (Cpos := Cpos) (τ := τ) (J := J) (i := i)]
        rw [if_neg hi_eq, if_neg hi_pos, if_pos hiJ]
        rw [hpair_zero, mul_zero]
        simp
      · -- Every remaining row lies outside all tracked blocks, so the scaled map is zero by definition.
        rw [P.scaledZeroFaceCorrectionMap_apply (xStar := xStar) (u := (x : Point)) (lamStar := lamStar)
          (Cpos := Cpos) (τ := τ) (J := J) (i := i)]
        rw [if_neg hi_eq, if_neg hi_pos, if_neg hiJ]
        simp

/-- Helper for Chapter09 Theorem 9.1.3: if a base-kernel witness stays within
`Kbase * weighted(u)` of `u`, then its selected-row residual is bounded by
`(τ + L * Kbase) * weighted(u)`. -/
lemma selectedKernelMap_norm_le_mul_weighted_of_baseWitness
    (P : QuadraticProgram n me mi) (xStar u : Point) (lamStar : Fin (me + mi) → ℝ)
    (Cpos Kbase L τ : ℝ) (J : Finset (Fin (me + mi)))
    (x : (P.scaledZeroFaceCorrectionMap xStar lamStar Cpos 0 ∅).ker)
    (hweighted_nonneg :
      0 ≤
        ∑ i : Fin (me + mi),
          lamStar i *
            P.toConstrainedOptimizationProblem.linearizedConstraintPairing
              (pointEquiv xStar) (pointEquiv u) i)
    (hKbase_nonneg : 0 ≤ Kbase) (hL_nonneg : 0 ≤ L) (hτ_nonneg : 0 ≤ τ)
    (hux :
      ‖u - (x : Point)‖ ≤
        Kbase *
          (∑ i : Fin (me + mi),
            lamStar i *
              P.toConstrainedOptimizationProblem.linearizedConstraintPairing
                (pointEquiv xStar) (pointEquiv u) i))
    (hactive :
      ∀ i : Fin (me + mi),
        i ∈ J →
          i ∈ P.toConstrainedOptimizationProblem.activeIneqIndexSet (pointEquiv xStar))
    (hpair_nonneg :
      ∀ i : Fin (me + mi),
        i ∈ J →
          0 ≤
            P.toConstrainedOptimizationProblem.linearizedConstraintPairing
              (pointEquiv xStar) (pointEquiv u) i)
    (hthreshold :
      ∀ i : Fin (me + mi),
        i ∈ J →
          P.toConstrainedOptimizationProblem.linearizedConstraintPairing
              (pointEquiv xStar) (pointEquiv u) i ≤
            τ *
              (∑ j : Fin (me + mi),
                lamStar j *
                  P.toConstrainedOptimizationProblem.linearizedConstraintPairing
                    (pointEquiv xStar) (pointEquiv u) j))
    (hlip :
      ∀ u w : Point,
        ∀ i : Fin (me + mi),
          i ∈ P.toConstrainedOptimizationProblem.activeIneqIndexSet (pointEquiv xStar) →
          |P.toConstrainedOptimizationProblem.linearizedConstraintPairing
              (pointEquiv xStar) (pointEquiv u) i -
            P.toConstrainedOptimizationProblem.linearizedConstraintPairing
              (pointEquiv xStar) (pointEquiv w) i| ≤
            L * ‖u - w‖) :
    ‖P.selectedKernelMap xStar lamStar Cpos J x‖ ≤
      (τ + L * Kbase) *
        (∑ i : Fin (me + mi),
          lamStar i *
            P.toConstrainedOptimizationProblem.linearizedConstraintPairing
              (pointEquiv xStar) (pointEquiv u) i) := by
  classical
  let problem := P.toConstrainedOptimizationProblem
  let pairing : Point → Fin (me + mi) → ℝ :=
    fun v i ↦ problem.linearizedConstraintPairing (pointEquiv xStar) (pointEquiv v) i
  let weighted : ℝ :=
    ∑ i : Fin (me + mi), lamStar i * pairing u i
  have hbound_nonneg : 0 ≤ (τ + L * Kbase) * weighted := by
    have hsum_nonneg : 0 ≤ τ + L * Kbase := by nlinarith
    have hweighted_nonneg' : 0 ≤ weighted := by simpa [weighted, pairing, problem] using hweighted_nonneg
    exact mul_nonneg hsum_nonneg hweighted_nonneg'
  rw [pi_norm_le_iff_of_nonneg hbound_nonneg]
  intro i
  by_cases hiJ : i ∈ J
  · have hi_active : i ∈ problem.activeIneqIndexSet (pointEquiv xStar) := hactive i hiJ
    have hu_pair_nonneg : 0 ≤ pairing u i := by
      simpa [pairing, problem] using hpair_nonneg i hiJ
    have hcoord :
        P.selectedKernelMap xStar lamStar Cpos J x i = pairing (x : Point) i := by
      simpa [pairing, problem, hiJ] using P.selectedKernelMap_apply xStar lamStar Cpos J x i
    have hdiff :
        |pairing (x : Point) i - pairing u i| ≤ L * ‖(x : Point) - u‖ := by
      simpa [pairing, problem, norm_sub_rev, abs_sub_comm] using hlip (x : Point) u i hi_active
    have hcoord_bound :
        |P.selectedKernelMap xStar lamStar Cpos J x i| ≤ (τ + L * Kbase) * weighted := by
      -- Split the selected residual into the threshold term at `u` and the Lipschitz loss.
      rw [hcoord]
      calc
        |pairing (x : Point) i| =
            |(pairing (x : Point) i - pairing u i) + pairing u i| := by ring_nf
        _ ≤ |pairing (x : Point) i - pairing u i| + |pairing u i| := abs_add_le _ _
        _ = |pairing (x : Point) i - pairing u i| + pairing u i := by
              rw [abs_of_nonneg hu_pair_nonneg]
        _ ≤ L * ‖(x : Point) - u‖ + τ * weighted := by
              gcongr
              exact hthreshold i hiJ
        _ = L * ‖u - (x : Point)‖ + τ * weighted := by rw [norm_sub_rev]
        _ ≤ L * (Kbase * weighted) + τ * weighted := by
              gcongr
        _ = (τ + L * Kbase) * weighted := by ring
    simpa [weighted, pairing, problem] using hcoord_bound
  · -- Unselected rows are zero in the selected kernel map by construction.
    simpa [P.selectedKernelMap_apply, hiJ] using hbound_nonneg

/-- Helper for Chapter09 Theorem 9.1.3: on the fixed base kernel, the negative part of the
center-zero coordinate vector is controlled by the distance back to any linearized-feasible
direction. -/
lemma centerZeroNegPart_norm_le_mul_dist_of_baseKernel
    (P : QuadraticProgram n me mi) (xStar u : Point) (lamStar : Fin (me + mi) → ℝ)
    (Cpos L : ℝ) (centerZero : Finset (Fin (me + mi)))
    (x : (P.scaledZeroFaceCorrectionMap xStar lamStar Cpos 0 ∅).ker)
    (hu_linearized :
      pointEquiv u ∈
        P.toConstrainedOptimizationProblem.linearizedFeasibleDirectionSet (pointEquiv xStar))
    (hL_nonneg : 0 ≤ L)
    (hactive :
      ∀ i : Fin (me + mi),
        i ∈ centerZero →
          i ∈ P.toConstrainedOptimizationProblem.activeIneqIndexSet (pointEquiv xStar))
    (hlower :
      ∀ u w : Point,
        ∀ i : Fin (me + mi),
          i ∈ P.toConstrainedOptimizationProblem.activeIneqIndexSet (pointEquiv xStar) →
          P.toConstrainedOptimizationProblem.linearizedConstraintPairing
              (pointEquiv xStar) (pointEquiv w) i ≥
            P.toConstrainedOptimizationProblem.linearizedConstraintPairing
              (pointEquiv xStar) (pointEquiv u) i -
            L * ‖u - w‖) :
    ‖fun i ↦
        if i ∈ centerZero then
          max
            (-
              P.toConstrainedOptimizationProblem.linearizedConstraintPairing
                (pointEquiv xStar) (pointEquiv (x : Point)) i)
            0
        else
          0‖ ≤
      L * ‖u - (x : Point)‖ := by
  classical
  let problem := P.toConstrainedOptimizationProblem
  let pairing : Point → Fin (me + mi) → ℝ :=
    fun v i ↦ problem.linearizedConstraintPairing (pointEquiv xStar) (pointEquiv v) i
  rcases (problem.mem_linearizedFeasibleDirectionSet_iff_explicit
      (pointEquiv xStar) (pointEquiv u)).1 hu_linearized with
    ⟨_, _, _, hu_nonneg⟩
  have hbound_nonneg : 0 ≤ L * ‖u - (x : Point)‖ := by
    exact mul_nonneg hL_nonneg (norm_nonneg _)
  rw [pi_norm_le_iff_of_nonneg hbound_nonneg]
  intro i
  by_cases hi : i ∈ centerZero
  · have hi_active : i ∈ problem.activeIneqIndexSet (pointEquiv xStar) := hactive i hi
    have hu_pair_nonneg : 0 ≤ pairing u i := by
      simpa [pairing, problem] using hu_nonneg i hi_active
    have hx_lower :
        pairing (x : Point) i ≥ pairing u i - L * ‖u - (x : Point)‖ := by
      simpa [pairing, problem] using hlower u (x : Point) i hi_active
    have hx_neg_le :
        -pairing (x : Point) i ≤ L * ‖u - (x : Point)‖ := by
      linarith
    -- Linearized feasibility keeps the reference coordinate nonnegative, so only the downward
    -- drift of the base witness contributes to the negative part.
    have hmax_nonneg : 0 ≤ max (-pairing (x : Point) i) 0 := le_max_right _ _
    simpa [hi, pairing, problem] using
      (show |max (-pairing (x : Point) i) 0| ≤ L * ‖u - (x : Point)‖ from
        calc
          |max (-pairing (x : Point) i) 0| = max (-pairing (x : Point) i) 0 := abs_of_nonneg hmax_nonneg
          _ ≤ L * ‖u - (x : Point)‖ := max_le_iff.mpr ⟨hx_neg_le, hbound_nonneg⟩)
  · -- Outside the center-zero family, the negative-part vector is identically zero.
    simp [hi, hbound_nonneg]

/-- Helper for Chapter09 Theorem 9.1.3: the base witness produced from a linearized-feasible
direction has center-zero negative part bounded by the KKT-weighted pairing. -/
lemma centerZeroNegPart_norm_le_mul_weighted_of_baseWitness
    (P : QuadraticProgram n me mi) (xStar u : Point) (lamStar : Fin (me + mi) → ℝ)
    (Cpos Kbase L : ℝ) (centerZero : Finset (Fin (me + mi)))
    (x : (P.scaledZeroFaceCorrectionMap xStar lamStar Cpos 0 ∅).ker)
    (hu_linearized :
      pointEquiv u ∈
        P.toConstrainedOptimizationProblem.linearizedFeasibleDirectionSet (pointEquiv xStar))
    (hweighted_nonneg :
      0 ≤
        ∑ i : Fin (me + mi),
          lamStar i *
            P.toConstrainedOptimizationProblem.linearizedConstraintPairing
              (pointEquiv xStar) (pointEquiv u) i)
    (hKbase_nonneg : 0 ≤ Kbase) (hL_nonneg : 0 ≤ L)
    (hux :
      ‖u - (x : Point)‖ ≤
        Kbase *
          (∑ i : Fin (me + mi),
            lamStar i *
              P.toConstrainedOptimizationProblem.linearizedConstraintPairing
                (pointEquiv xStar) (pointEquiv u) i))
    (hactive :
      ∀ i : Fin (me + mi),
        i ∈ centerZero →
          i ∈ P.toConstrainedOptimizationProblem.activeIneqIndexSet (pointEquiv xStar))
    (hlower :
      ∀ u w : Point,
        ∀ i : Fin (me + mi),
          i ∈ P.toConstrainedOptimizationProblem.activeIneqIndexSet (pointEquiv xStar) →
          P.toConstrainedOptimizationProblem.linearizedConstraintPairing
              (pointEquiv xStar) (pointEquiv w) i ≥
            P.toConstrainedOptimizationProblem.linearizedConstraintPairing
              (pointEquiv xStar) (pointEquiv u) i -
            L * ‖u - w‖) :
    ‖fun i ↦
        if i ∈ centerZero then
          max
            (-
              P.toConstrainedOptimizationProblem.linearizedConstraintPairing
                (pointEquiv xStar) (pointEquiv (x : Point)) i)
            0
        else
          0‖ ≤
      L * Kbase *
        (∑ i : Fin (me + mi),
          lamStar i *
            P.toConstrainedOptimizationProblem.linearizedConstraintPairing
              (pointEquiv xStar) (pointEquiv u) i) := by
  have hdist :=
    P.centerZeroNegPart_norm_le_mul_dist_of_baseKernel xStar u lamStar Cpos L centerZero x
      hu_linearized hL_nonneg hactive hlower
  -- Compose the negative-part estimate with the first-stage base-correction bound.
  calc
    ‖fun i ↦
        if i ∈ centerZero then
          max
            (-
              P.toConstrainedOptimizationProblem.linearizedConstraintPairing
                (pointEquiv xStar) (pointEquiv (x : Point)) i)
            0
        else
          0‖ ≤
      L * ‖u - (x : Point)‖ := hdist
    _ ≤
      L *
        (Kbase *
          (∑ i : Fin (me + mi),
            lamStar i *
              P.toConstrainedOptimizationProblem.linearizedConstraintPairing
                (pointEquiv xStar) (pointEquiv u) i)) := by
          gcongr
    _ =
      L * Kbase *
        (∑ i : Fin (me + mi),
          lamStar i *
            P.toConstrainedOptimizationProblem.linearizedConstraintPairing
              (pointEquiv xStar) (pointEquiv u) i) := by
          ring

/-- Helper for Chapter09 Theorem 9.1.3: once a base-kernel point is nonnegative on the fixed
center-zero rows and stays close to the center `z`, it is already a linearized-feasible
direction. -/
lemma linearizedFeasible_of_baseKernel_centerZero_nonneg_near_point
    (P : QuadraticProgram n me mi) (xStar z : Point) (lamStar : Fin (me + mi) → ℝ)
    (hKKT :
      P.toConstrainedOptimizationProblem.IsKKTPoint (pointEquiv xStar) lamStar)
    (hz_linearized :
      pointEquiv z ∈
        P.toConstrainedOptimizationProblem.linearizedFeasibleDirectionSet (pointEquiv xStar))
    (Cpos : ℝ) (hCpos_nonneg : 0 ≤ Cpos) :
    ∃ ε > 0,
      ∀ y : (P.scaledZeroFaceCorrectionMap xStar lamStar Cpos 0 ∅).ker,
        (∀ i : Fin (me + mi),
          i ∈
            {i : Fin (me + mi) |
              i ∈ P.toConstrainedOptimizationProblem.activeIneqIndexSet (pointEquiv xStar) ∧
                lamStar i = 0 ∧
                P.toConstrainedOptimizationProblem.linearizedConstraintPairing
                    (pointEquiv xStar) (pointEquiv z) i = 0} →
            0 ≤
              P.toConstrainedOptimizationProblem.linearizedConstraintPairing
                (pointEquiv xStar) (pointEquiv (y : Point)) i) →
        dist (y : Point) z < ε →
        pointEquiv (y : Point) ∈
          P.toConstrainedOptimizationProblem.linearizedFeasibleDirectionSet
            (pointEquiv xStar) := by
  classical
  let problem := P.toConstrainedOptimizationProblem
  let pairing : Point → Fin (me + mi) → ℝ :=
    fun v i ↦ problem.linearizedConstraintPairing (pointEquiv xStar) (pointEquiv v) i
  let zeroFace : Finset (Fin (me + mi)) :=
    Finset.univ.filter
      (fun i ↦ i ∈ problem.activeIneqIndexSet (pointEquiv xStar) ∧ lamStar i = 0)
  let centerZero : Finset (Fin (me + mi)) :=
    zeroFace.filter (fun i ↦ pairing z i = 0)
  rcases
      P.linearizedFeasible_of_memLocalMixedCone_near_zeroSlicePoint
        xStar z lamStar hKKT hz_linearized with
    ⟨ε, hε_pos, hε⟩
  refine ⟨ε, hε_pos, ?_⟩
  intro y hcenter_nonneg hy_dist
  refine hε (w := (y : Point)) hy_dist ?_ ?_ ?_
  · intro i hi_eq
    -- The fixed base-face kernel already kills every equality row.
    exact
      P.linearizedConstraintPairing_eq_zero_of_mem_eqIndices_of_scaledZeroFaceCorrectionMap_eq_zero
        (xStar := xStar) (w := (y : Point)) (lamStar := lamStar) (Cpos := Cpos) (τ := 0) (J := ∅)
        y.2 hi_eq
  · intro i hi_pos
    -- The same base-kernel condition kills the whole positive-active block.
    exact
      P.linearizedConstraintPairing_eq_zero_of_mem_positiveActive_of_scaledZeroFaceCorrectionMap_eq_zero
        (xStar := xStar) (w := (y : Point)) (lamStar := lamStar) (Cpos := Cpos) (τ := 0) (J := ∅)
        hCpos_nonneg y.2 hi_pos
  · intro i hi_active hlam_zero hz_zero
    -- The center-zero rows are exactly the rows supplied by the one-sided repair hypothesis.
    exact hcenter_nonneg i ⟨hi_active, hlam_zero, by simpa [pairing, problem] using hz_zero⟩

-- Route correction: the remaining local chart is not blocked by multiplier bookkeeping anymore.
-- TODO: the remaining blocker is now the second-stage repair on the kernel of the fixed
-- `J = ∅` face map. That repair has to kill only the center-zero rows while keeping the omitted
-- rows nonnegative and the total displacement controlled by the weighted pairing.
/-- Helper for Chapter09 Theorem 9.1.3: around a unit weighted-zero slice center `z`, every nearby
unit linearized-feasible direction has a raw weighted-zero cone correction whose distance is
controlled by the KKT-weighted linearized pairing. -/
lemma rawWeightedZeroConeCorrection_near_zeroSliceCenter
    (P : QuadraticProgram n me mi) (xStar z : Point) (lamStar : Fin (me + mi) → ℝ)
    (hKKT :
      P.toConstrainedOptimizationProblem.IsKKTPoint (pointEquiv xStar) lamStar)
    (hz_norm : ‖z‖ = 1)
    (hz_linearized :
      pointEquiv z ∈
        P.toConstrainedOptimizationProblem.linearizedFeasibleDirectionSet (pointEquiv xStar))
    (hz_weighted :
      (∑ i : Fin (me + mi),
        lamStar i *
          P.toConstrainedOptimizationProblem.linearizedConstraintPairing
            (pointEquiv xStar) (pointEquiv z) i) = 0) :
    ∃ ε > 0, ∃ K ≥ 0,
      ∀ u : Point,
        ‖u‖ = 1 →
        pointEquiv u ∈
          P.toConstrainedOptimizationProblem.linearizedFeasibleDirectionSet (pointEquiv xStar) →
        dist u z < ε →
        ∃ w : Point,
          pointEquiv w ∈
            P.toConstrainedOptimizationProblem.linearizedFeasibleDirectionSet
              (pointEquiv xStar) ∧
          (∑ i : Fin (me + mi),
            lamStar i *
              P.toConstrainedOptimizationProblem.linearizedConstraintPairing
                (pointEquiv xStar) (pointEquiv w) i) = 0 ∧
          ‖u - w‖ ≤
            K *
              (∑ i : Fin (me + mi),
                lamStar i *
                  P.toConstrainedOptimizationProblem.linearizedConstraintPairing
                    (pointEquiv xStar) (pointEquiv u) i) := by
  classical
  let problem := P.toConstrainedOptimizationProblem
  let pairing : Point → Fin (me + mi) → ℝ :=
    fun u i ↦ problem.linearizedConstraintPairing (pointEquiv xStar) (pointEquiv u) i
  let weighted : Point → ℝ :=
    fun u ↦
      ∑ i : Fin (me + mi),
        lamStar i * pairing u i
  let zeroFace : Finset (Fin (me + mi)) :=
    Finset.univ.filter
      (fun i ↦ i ∈ problem.activeIneqIndexSet (pointEquiv xStar) ∧ lamStar i = 0)
  let centerZero : Finset (Fin (me + mi)) :=
    zeroFace.filter (fun i ↦ pairing z i = 0)
  have hzeroFace_active :
      ∀ ⦃i : Fin (me + mi)⦄,
        i ∈ zeroFace →
        i ∈ problem.activeIneqIndexSet (pointEquiv xStar) := by
    intro i hi
    exact (Finset.mem_filter.mp hi).2.1
  have hcenterZero_subset : centerZero ⊆ zeroFace := by
    intro i hi
    exact (Finset.mem_filter.mp hi).1
  rcases
      P.baseWeightedZeroCorrection_of_linearizedFeasibleDirection xStar lamStar hKKT with
    ⟨Cpos, hCpos_nonneg, Kbase, hKbase_nonneg, hbase⟩
  rcases P.omittedZeroFace_pairing_lowerBound_of_lipschitz xStar with
    ⟨Lpair, hLpair_nonneg, hLpair⟩
  rcases
      P.linearizedFeasible_of_baseKernel_centerZero_nonneg_near_point
        xStar z lamStar hKKT hz_linearized Cpos hCpos_nonneg with
    ⟨εlin, hεlin_pos, hlinearized_of⟩
  rcases
      P.centerZeroNonnegativeRepair_onBaseKernel xStar lamStar Cpos centerZero with
    ⟨Krepair, hKrepair_nonneg, hrepair⟩
  let K : ℝ := Kbase + Krepair * Lpair * Kbase
  have hK_nonneg : 0 ≤ K := by
    dsimp [K]
    exact add_nonneg hKbase_nonneg (mul_nonneg (mul_nonneg hKrepair_nonneg hLpair_nonneg) hKbase_nonneg)
  have hδ_pos : 0 < (2 * (K + 1))⁻¹ * εlin := by
    positivity
  rcases
      P.weightedConstraintPairing_lt_of_near_zeroSlicePoint
        xStar z lamStar hδ_pos hz_weighted with
    ⟨εw, hεw_pos, hweighted_small⟩
  refine ⟨min (εlin / 2) εw, lt_min (by positivity) hεw_pos, K, hK_nonneg, ?_⟩
  intro u hu_norm hu_linearized hu_dist
  have hu_weighted_nonneg : 0 ≤ weighted u := by
    -- Linearized feasibility keeps the KKT-weighted pairing nonnegative.
    simpa [weighted, pairing, problem] using
      P.weightedConstraintPairing_nonneg_of_linearizedFeasibleDirection
        (xStar := xStar) (d := u) lamStar hKKT hu_linearized
  have hu_weighted_small :
      weighted u < (2 * (K + 1))⁻¹ * εlin := by
    exact hweighted_small u (lt_of_lt_of_le hu_dist (min_le_right _ _))
  rcases hbase u hu_linearized with ⟨x0, hx0_zero, hx0_weighted, hux0⟩
  let x0Ker : (P.scaledZeroFaceCorrectionMap xStar lamStar Cpos 0 ∅).ker := ⟨x0, hx0_zero⟩
  have hnegPart_bound :
      ‖fun i ↦
          if i ∈ centerZero then
            max
              (-
                P.toConstrainedOptimizationProblem.linearizedConstraintPairing
                  (pointEquiv xStar) (pointEquiv (x0Ker : Point)) i)
              0
          else
            0‖ ≤
        Lpair * Kbase * weighted u := by
    -- The first-stage base witness only creates negative center-zero rows through its distance
    -- from the original linearized-feasible direction.
    refine
      P.centerZeroNegPart_norm_le_mul_weighted_of_baseWitness
        xStar u lamStar Cpos Kbase Lpair centerZero x0Ker hu_linearized hu_weighted_nonneg
        hKbase_nonneg hLpair_nonneg hux0 ?_ hLpair
    intro i hi_center
    exact hzeroFace_active (hcenterZero_subset hi_center)
  rcases hrepair x0Ker with ⟨yKer, hcenter_nonneg, hx0y⟩
  have hx0y_weighted :
      ‖x0 - (yKer : Point)‖ ≤ Krepair * (Lpair * Kbase * weighted u) := by
    calc
      ‖x0 - (yKer : Point)‖ = ‖x0Ker - yKer‖ := by rfl
      _ ≤
        Krepair *
          ‖fun i ↦
              if i ∈ centerZero then
                max
                  (-
                    P.toConstrainedOptimizationProblem.linearizedConstraintPairing
                      (pointEquiv xStar) (pointEquiv (x0Ker : Point)) i)
                  0
              else
                0‖ := hx0y
      _ ≤ Krepair * (Lpair * Kbase * weighted u) := by
            gcongr
  have huy_bound : ‖u - (yKer : Point)‖ ≤ K * weighted u := by
    -- The total correction is the triangle sum of the base witness and the center-zero repair.
    calc
      ‖u - (yKer : Point)‖ = ‖(u - x0) + (x0 - (yKer : Point))‖ := by
        congr
        abel
      _ ≤ ‖u - x0‖ + ‖x0 - (yKer : Point)‖ := norm_add_le _ _
      _ ≤ Kbase * weighted u + Krepair * (Lpair * Kbase * weighted u) := by
            gcongr
      _ = K * weighted u := by
            dsimp [K]
            ring
  have huy_half : ‖u - (yKer : Point)‖ < εlin / 2 := by
    have hK1_nonneg : 0 ≤ K + 1 := by linarith
    have hK1_pos : 0 < K + 1 := by linarith
    have hmul_le : K * weighted u ≤ (K + 1) * weighted u := by
      exact mul_le_mul_of_nonneg_right (by linarith) hu_weighted_nonneg
    have hmul_lt :
        (K + 1) * weighted u < (K + 1) * ((2 * (K + 1))⁻¹ * εlin) := by
      exact mul_lt_mul_of_pos_left hu_weighted_small hK1_pos
    have hhalf_eq : (K + 1) * ((2 * (K + 1))⁻¹ * εlin) = εlin / 2 := by
      field_simp [hK1_pos.ne']
    exact lt_of_le_of_lt huy_bound <| by
      calc
        (K : ℝ) * weighted u ≤ (K + 1) * weighted u := hmul_le
        _ < (K + 1) * ((2 * (K + 1))⁻¹ * εlin) := hmul_lt
        _ = εlin / 2 := hhalf_eq
  have hyz_lt : dist (yKer : Point) z < εlin := by
    have huz_half : dist u z < εlin / 2 := by
      exact lt_of_lt_of_le hu_dist (min_le_left _ _)
    calc
      dist (yKer : Point) z ≤ dist (yKer : Point) u + dist u z := dist_triangle _ _ _
      _ = ‖u - (yKer : Point)‖ + dist u z := by
            rw [dist_eq_norm, norm_sub_rev]
      _ < εlin / 2 + εlin / 2 := add_lt_add huy_half huz_half
      _ = εlin := by ring
  have hy_linearized :
      pointEquiv (yKer : Point) ∈ problem.linearizedFeasibleDirectionSet (pointEquiv xStar) := by
    -- Near the center `z`, base-kernel points with nonnegative center-zero rows are already
    -- linearized feasible.
    refine hlinearized_of yKer ?_ hyz_lt
    intro i hi_set
    have hi_fin : i ∈ centerZero := by
      refine Finset.mem_filter.mpr ?_
      refine ⟨?_, ?_⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, ⟨hi_set.1, hi_set.2.1⟩⟩
      · simpa [pairing, problem] using hi_set.2.2
    exact hcenter_nonneg i hi_fin
  have hy_weighted :
      weighted (yKer : Point) = 0 := by
    -- The repaired witness stays inside the base kernel, so its weighted pairing still vanishes.
    simpa [weighted, pairing, problem] using
      P.weightedConstraintPairing_eq_zero_of_scaledZeroFaceCorrectionMap_eq_zero
        (xStar := xStar) (w := (yKer : Point)) (lamStar := lamStar) hKKT
        (Cpos := Cpos) (τ := 0) (J := ∅) hCpos_nonneg yKer.2
  exact ⟨(yKer : Point), hy_linearized, hy_weighted, huy_bound⟩

/-- Helper for Chapter09 Theorem 9.1.3: after shrinking the center neighborhood, the raw
weighted-zero cone correction can be chosen within distance `< 1 / 2` of the original unit
direction. -/
lemma rawWeightedZeroConeCorrection_small_near_zeroSliceCenter
    (P : QuadraticProgram n me mi) (xStar z : Point) (lamStar : Fin (me + mi) → ℝ)
    (hKKT :
      P.toConstrainedOptimizationProblem.IsKKTPoint (pointEquiv xStar) lamStar)
    (hz_norm : ‖z‖ = 1)
    (hz_linearized :
      pointEquiv z ∈
        P.toConstrainedOptimizationProblem.linearizedFeasibleDirectionSet (pointEquiv xStar))
    (hz_weighted :
      (∑ i : Fin (me + mi),
        lamStar i *
          P.toConstrainedOptimizationProblem.linearizedConstraintPairing
            (pointEquiv xStar) (pointEquiv z) i) = 0) :
    ∃ ε > 0, ∃ K ≥ 0,
      ∀ u : Point,
        ‖u‖ = 1 →
        pointEquiv u ∈
          P.toConstrainedOptimizationProblem.linearizedFeasibleDirectionSet (pointEquiv xStar) →
        dist u z < ε →
        ∃ w : Point,
          pointEquiv w ∈
            P.toConstrainedOptimizationProblem.linearizedFeasibleDirectionSet
              (pointEquiv xStar) ∧
          (∑ i : Fin (me + mi),
            lamStar i *
              P.toConstrainedOptimizationProblem.linearizedConstraintPairing
                (pointEquiv xStar) (pointEquiv w) i) = 0 ∧
          ‖u - w‖ < 1 / 2 ∧
          ‖u - w‖ ≤
            K *
              (∑ i : Fin (me + mi),
                lamStar i *
                  P.toConstrainedOptimizationProblem.linearizedConstraintPairing
                    (pointEquiv xStar) (pointEquiv u) i) := by
  let problem := P.toConstrainedOptimizationProblem
  let weighted : Point → ℝ :=
    fun u ↦
      ∑ i : Fin (me + mi),
        lamStar i *
          problem.linearizedConstraintPairing (pointEquiv xStar) (pointEquiv u) i
  rcases
      P.rawWeightedZeroConeCorrection_near_zeroSliceCenter
        xStar z lamStar hKKT hz_norm hz_linearized hz_weighted with
    ⟨ε0, hε0_pos, K0, hK0_nonneg, hraw⟩
  have hδ_pos : 0 < (2 * (K0 + 1))⁻¹ := by positivity
  rcases
      P.weightedConstraintPairing_lt_of_near_zeroSlicePoint
        xStar z lamStar hδ_pos hz_weighted with
    ⟨ε1, hε1_pos, hsmall⟩
  refine ⟨min ε0 ε1, lt_min hε0_pos hε1_pos, K0, hK0_nonneg, ?_⟩
  intro u hu_norm hu_linearized hu_dist
  rcases hraw u hu_norm hu_linearized (lt_of_lt_of_le hu_dist (min_le_left _ _)) with
    ⟨w, hw_linearized, hw_weighted, huw_bound⟩
  have hu_weighted_nonneg : 0 ≤ weighted u := by
    -- Linearized feasibility keeps the KKT-weighted pairing nonnegative.
    simpa [weighted, problem] using
      P.weightedConstraintPairing_nonneg_of_linearizedFeasibleDirection
        (xStar := xStar) (d := u) lamStar hKKT hu_linearized
  have hu_weighted_small :
      weighted u < (2 * (K0 + 1))⁻¹ := by
    exact hsmall u (lt_of_lt_of_le hu_dist (min_le_right _ _))
  have huw_half : ‖u - w‖ < 1 / 2 := by
    have hbound_half : K0 * weighted u < 1 / 2 := by
      have hk01_nonneg : 0 ≤ K0 + 1 := by linarith
      have hk01_pos : 0 < K0 + 1 := by linarith
      have hmul_le : K0 * weighted u ≤ (K0 + 1) * weighted u := by
        exact mul_le_mul_of_nonneg_right (by linarith) hu_weighted_nonneg
      have hmul_lt :
          (K0 + 1) * weighted u < (K0 + 1) * (2 * (K0 + 1))⁻¹ := by
        exact mul_lt_mul_of_pos_left hu_weighted_small hk01_pos
      have hhalf_eq : (K0 + 1) * (2 * (K0 + 1))⁻¹ = (1 / 2 : ℝ) := by
        field_simp [hk01_pos.ne']
      have hmul_lt_half : (K0 + 1) * weighted u < (1 / 2 : ℝ) := by
        calc
          (K0 + 1) * weighted u < (K0 + 1) * (2 * (K0 + 1))⁻¹ := hmul_lt
          _ = (1 / 2 : ℝ) := hhalf_eq
      exact lt_of_le_of_lt hmul_le hmul_lt_half
    exact lt_of_le_of_lt huw_bound hbound_half
  exact ⟨w, hw_linearized, hw_weighted, huw_half, huw_bound⟩

/-- Helper for Chapter09 Theorem 9.1.3: a raw weighted-zero cone witness within distance `< 1/2`
from a unit direction can be normalized back to the unit weighted-zero slice with only a factor
`2` loss. -/
lemma normalizedUnitWeightedZeroWitness_of_rawConeWitness
    (P : QuadraticProgram n me mi) (xStar u w : Point) (lamStar : Fin (me + mi) → ℝ)
    (hu_norm : ‖u‖ = 1)
    (hw_linearized :
      pointEquiv w ∈
        P.toConstrainedOptimizationProblem.linearizedFeasibleDirectionSet (pointEquiv xStar))
    (hw_weighted :
      (∑ i : Fin (me + mi),
        lamStar i *
          P.toConstrainedOptimizationProblem.linearizedConstraintPairing
            (pointEquiv xStar) (pointEquiv w) i) = 0)
    (huw_lt : ‖u - w‖ < 1 / 2) :
    ∃ v : Point,
      ‖v‖ = 1 ∧
        pointEquiv v ∈
          P.toConstrainedOptimizationProblem.linearizedFeasibleDirectionSet
            (pointEquiv xStar) ∧
        (∑ i : Fin (me + mi),
          lamStar i *
            P.toConstrainedOptimizationProblem.linearizedConstraintPairing
              (pointEquiv xStar) (pointEquiv v) i) = 0 ∧
        ‖u - v‖ ≤ 2 * ‖u - w‖ := by
  let problem := P.toConstrainedOptimizationProblem
  let weighted : Point → ℝ :=
    fun z ↦
      ∑ i : Fin (me + mi),
        lamStar i *
          problem.linearizedConstraintPairing (pointEquiv xStar) (pointEquiv z) i
  have hw_ne : w ≠ 0 := by
    intro hw_zero
    have : (1 : ℝ) < 1 / 2 := by
      calc
        (1 : ℝ) = dist u 0 := by simpa [dist_eq_norm, hu_norm]
        _ = dist u w := by simpa [hw_zero]
        _ = ‖u - w‖ := by simp [dist_eq_norm]
        _ < 1 / 2 := huw_lt
    linarith
  let v : Point := ‖w‖⁻¹ • w
  have hv_norm : ‖v‖ = 1 := by
    -- Normalizing a nonzero witness puts it back on the unit sphere.
    calc
      ‖v‖ = ‖‖w‖⁻¹ • w‖ := by rfl
      _ = |‖w‖⁻¹| * ‖w‖ := norm_smul _ _
      _ = 1 := by
            rw [abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
            field_simp [norm_ne_zero_iff.2 hw_ne]
  have hv_linearized :
      pointEquiv v ∈ problem.linearizedFeasibleDirectionSet (pointEquiv xStar) := by
    -- Linearized-feasibility is homogeneous on the cone.
    simpa [v] using
      P.smul_mem_linearizedFeasibleDirectionSet (xStar := xStar) (d := w) hw_linearized
        (t := ‖w‖⁻¹) (inv_nonneg.mpr (norm_nonneg _))
  have hw_weighted_zero : weighted w = 0 := by
    simpa [weighted, problem] using hw_weighted
  have hv_weighted : weighted v = 0 := by
    -- Weighted-zero is homogeneous under scaling.
    calc
      weighted v = ‖w‖⁻¹ * weighted w := by
        simpa [v, weighted, problem] using
          P.weightedConstraintPairing_smul (xStar := xStar) (d := w) lamStar ‖w‖⁻¹
      _ = 0 := by simp [hw_weighted_zero]
  have hnormalize : ‖u - v‖ ≤ 2 * ‖u - w‖ := by
    -- The established normalization estimate only costs a factor of `2`.
    simpa [v] using dist_normalize_le_two_mul_dist_of_unit (u := u) (w := w) hu_norm hw_ne
  exact ⟨v, hv_norm, hv_linearized, by simpa [weighted, problem] using hv_weighted, hnormalize⟩

/-- Helper for Chapter09 Theorem 9.1.3: the center-local raw cone correction normalizes to a
unit weighted-zero slice witness with the same weighted control up to a factor `2`. -/
lemma localFaceChartCorrection_near_zeroSliceCenter
    (P : QuadraticProgram n me mi) (xStar z : Point) (lamStar : Fin (me + mi) → ℝ)
    (hKKT :
      P.toConstrainedOptimizationProblem.IsKKTPoint (pointEquiv xStar) lamStar)
    (hz_norm : ‖z‖ = 1)
    (hz_linearized :
      pointEquiv z ∈
        P.toConstrainedOptimizationProblem.linearizedFeasibleDirectionSet (pointEquiv xStar))
    (hz_weighted :
      (∑ i : Fin (me + mi),
        lamStar i *
          P.toConstrainedOptimizationProblem.linearizedConstraintPairing
            (pointEquiv xStar) (pointEquiv z) i) = 0) :
    ∃ ε > 0, ∃ K ≥ 0,
      ∀ u : Point,
        ‖u‖ = 1 →
        pointEquiv u ∈
          P.toConstrainedOptimizationProblem.linearizedFeasibleDirectionSet (pointEquiv xStar) →
        dist u z < ε →
        ∃ v : Point,
          ‖v‖ = 1 ∧
            pointEquiv v ∈
              P.toConstrainedOptimizationProblem.linearizedFeasibleDirectionSet
                (pointEquiv xStar) ∧
            (∑ i : Fin (me + mi),
              lamStar i *
                P.toConstrainedOptimizationProblem.linearizedConstraintPairing
                  (pointEquiv xStar) (pointEquiv v) i) = 0 ∧
            ‖u - v‖ ≤
              K *
                (∑ i : Fin (me + mi),
                  lamStar i *
                    P.toConstrainedOptimizationProblem.linearizedConstraintPairing
                      (pointEquiv xStar) (pointEquiv u) i) := by
  let problem := P.toConstrainedOptimizationProblem
  let weighted : Point → ℝ :=
    fun u ↦
      ∑ i : Fin (me + mi),
        lamStar i *
          problem.linearizedConstraintPairing (pointEquiv xStar) (pointEquiv u) i
  rcases
      P.rawWeightedZeroConeCorrection_small_near_zeroSliceCenter
        xStar z lamStar hKKT hz_norm hz_linearized hz_weighted with
    ⟨ε0, hε0_pos, K0, hK0_nonneg, hraw⟩
  refine ⟨ε0, hε0_pos, 2 * K0, by positivity, ?_⟩
  intro u hu_norm hu_linearized hu_dist
  rcases hraw u hu_norm hu_linearized hu_dist with
    ⟨w, hw_linearized, hw_weighted, huw_lt, huw_bound⟩
  rcases
      normalizedUnitWeightedZeroWitness_of_rawConeWitness
        P xStar u w lamStar hu_norm hw_linearized hw_weighted huw_lt with
    ⟨v, hv_norm, hv_linearized, hv_weighted, huv_le⟩
  exact
    ⟨v, hv_norm, hv_linearized, hv_weighted, by
      -- The normalization step only doubles the raw correction constant.
      calc
        ‖u - v‖ ≤ 2 * ‖u - w‖ := huv_le
        _ ≤ 2 * (K0 * weighted u) := by gcongr
        _ = (2 * K0) * weighted u := by ring⟩

/-- Helper for Chapter09 Theorem 9.1.3: near a unit weighted-zero slice point, the remaining
geometric blocker is the local metric error bound from the unit linearized-feasible slice to the
unit weighted-zero slice. -/
lemma localInfDist_unitWeightedZeroSlice_near_zeroSlicePoint_le_mul_weightedPairing
    (P : QuadraticProgram n me mi) (xStar v0 : Point) (lamStar : Fin (me + mi) → ℝ)
    (hKKT :
      P.toConstrainedOptimizationProblem.IsKKTPoint (pointEquiv xStar) lamStar)
    (hv0_norm : ‖v0‖ = 1)
    (hv0_linearized :
      pointEquiv v0 ∈
        P.toConstrainedOptimizationProblem.linearizedFeasibleDirectionSet (pointEquiv xStar))
    (hv0_weighted :
      (∑ i : Fin (me + mi),
        lamStar i *
          P.toConstrainedOptimizationProblem.linearizedConstraintPairing
            (pointEquiv xStar) (pointEquiv v0) i) = 0) :
    ∃ ε > 0, ∃ K ≥ 0,
      ∀ u : Point,
        ‖u‖ = 1 →
        pointEquiv u ∈
          P.toConstrainedOptimizationProblem.linearizedFeasibleDirectionSet (pointEquiv xStar) →
        dist u v0 < ε →
        Metric.infDist u
            {w : Point |
              ‖w‖ = 1 ∧
                pointEquiv w ∈
                  P.toConstrainedOptimizationProblem.linearizedFeasibleDirectionSet
                    (pointEquiv xStar) ∧
                (∑ i : Fin (me + mi),
                  lamStar i *
                    P.toConstrainedOptimizationProblem.linearizedConstraintPairing
                      (pointEquiv xStar) (pointEquiv w) i) = 0} ≤
          K *
            (∑ i : Fin (me + mi),
              lamStar i *
                P.toConstrainedOptimizationProblem.linearizedConstraintPairing
                  (pointEquiv xStar) (pointEquiv u) i) := by
  classical
  let problem := P.toConstrainedOptimizationProblem
  let weighted : Point → ℝ :=
    fun u ↦
      ∑ i : Fin (me + mi),
        lamStar i *
          problem.linearizedConstraintPairing (pointEquiv xStar) (pointEquiv u) i
  let zeroSlice : Set Point :=
    {w : Point |
      ‖w‖ = 1 ∧
        pointEquiv w ∈ problem.linearizedFeasibleDirectionSet (pointEquiv xStar) ∧
        weighted w = 0}
  let localZeroSlice : Set Point :=
    {z : Point |
      ‖z‖ = 1 ∧
        pointEquiv z ∈ problem.linearizedFeasibleDirectionSet (pointEquiv xStar) ∧
        weighted z = 0 ∧
        dist z v0 ≤ 1}
  have hweighted_cont : Continuous weighted := by
    -- The weighted pairing is a finite sum of continuous linearized pairings.
    dsimp [weighted]
    fun_prop
  have hv0_mem : v0 ∈ zeroSlice := by
    exact ⟨hv0_norm, hv0_linearized, by simpa [weighted, problem] using hv0_weighted⟩
  have hv0_mem_local : v0 ∈ localZeroSlice := by
    exact ⟨hv0_norm, hv0_linearized, by simpa [weighted, problem] using hv0_weighted, by simp⟩
  have hlocalZeroCompact : IsCompact localZeroSlice := by
    -- The local weighted-zero slice is the compact global slice intersected with a closed ball.
    simpa [localZeroSlice, weighted, problem] using
      P.isCompact_localUnitWeightedZeroSlice xStar v0 lamStar hKKT 1
  have hlocal :
      ∀ z : localZeroSlice,
        ∃ ε > 0, ∃ K ≥ 0,
          ∀ u : Point,
            ‖u‖ = 1 →
            pointEquiv u ∈ problem.linearizedFeasibleDirectionSet (pointEquiv xStar) →
            dist u z < ε →
            ∃ w : Point, w ∈ zeroSlice ∧ ‖u - w‖ ≤ K * weighted u := by
    intro z
    rcases z.2 with ⟨hz_norm, hz_linearized, hz_weighted, hz_local⟩
    -- Route correction: the real local object is a center-based chart around each weighted-zero
    -- point `z` in the localized slice, not the old global `τ/K` threshold theorem.
    rcases
        P.localFaceChartCorrection_near_zeroSliceCenter
          xStar z lamStar hKKT hz_norm hz_linearized (by simpa [weighted, problem] using hz_weighted) with
      ⟨ε, hε_pos, K, hK_nonneg, hcorr⟩
    refine ⟨ε, hε_pos, K, hK_nonneg, ?_⟩
    intro u hu_norm hu_linearized hu_dist
    rcases hcorr u hu_norm hu_linearized hu_dist with
      ⟨w, hw_norm, hw_linearized, hw_weighted, huw_bound⟩
    exact ⟨w, ⟨hw_norm, hw_linearized, by simpa [weighted, problem] using hw_weighted⟩, huw_bound⟩
  choose ε hε_pos Kloc hKloc_nonneg hcorr using hlocal
  obtain ⟨t, htcover⟩ :=
    hlocalZeroCompact.elim_finite_subcover
      (fun z : localZeroSlice ↦ Metric.ball (z : Point) (ε z))
      (fun _ ↦ Metric.isOpen_ball) <| by
        intro x hx
        refine Set.mem_iUnion.2 ?_
        refine ⟨⟨x, hx⟩, ?_⟩
        simpa [Metric.mem_ball] using hε_pos ⟨x, hx⟩
  let Ufin : Set Point := ⋃ z : localZeroSlice, ⋃ _ : z ∈ t, Metric.ball (z : Point) (ε z)
  have hUfin_open : IsOpen Ufin := by
    -- The finite local chart balls still form an open neighborhood of the localized zero slice.
    dsimp [Ufin]
    exact isOpen_iUnion fun _ ↦ isOpen_iUnion fun _ ↦ Metric.isOpen_ball
  have hzero_subset_Ufin : localZeroSlice ⊆ Ufin := by
    simpa [Ufin] using htcover
  rcases
      P.weightedPositiveInf_on_localUnitSliceComplement
        xStar v0 lamStar hKKT 1 Ufin hUfin_open hzero_subset_Ufin with
    ⟨m, hm_pos, hm_lower⟩
  have hsum_nonneg : 0 ≤ Finset.sum t Kloc := by
    exact Finset.sum_nonneg fun z _ ↦ hKloc_nonneg z
  refine ⟨1 / 2, by norm_num, Finset.sum t Kloc + (1 / 2) * m⁻¹, ?_, ?_⟩
  · have htail_nonneg : 0 ≤ (1 / 2 : ℝ) * m⁻¹ := by positivity
    exact add_nonneg hsum_nonneg htail_nonneg
  · intro u hu_norm hu_linearized hu_dist
    have hu_local_dist : dist u v0 ≤ 1 := by
      linarith
    have hu_weighted_nonneg : 0 ≤ weighted u := by
      -- Linearized feasibility keeps the KKT-weighted pairing nonnegative.
      simpa [weighted, problem] using
        P.weightedConstraintPairing_nonneg_of_linearizedFeasibleDirection
          (xStar := xStar) (d := u) lamStar hKKT hu_linearized
    by_cases hu_Ufin : u ∈ Ufin
    · -- Inside the local finite cover, one center chart gives the required weighted-zero witness.
      rcases Set.mem_iUnion.1 hu_Ufin with ⟨z, hu_Ufin⟩
      rcases Set.mem_iUnion.1 hu_Ufin with ⟨hz_t, hu_ball⟩
      rcases hcorr z u hu_norm hu_linearized hu_ball with ⟨w, hw_mem, huw_bound⟩
      have hKloc_le : Kloc z ≤ Finset.sum t Kloc := by
        exact Finset.single_le_sum (fun y _ ↦ hKloc_nonneg y) hz_t
      calc
        Metric.infDist u zeroSlice ≤ dist u w := Metric.infDist_le_dist_of_mem hw_mem
        _ = ‖u - w‖ := by simp [dist_eq_norm]
        _ ≤ Kloc z * weighted u := huw_bound
        _ ≤ (Finset.sum t Kloc) * weighted u := by
              gcongr
        _ ≤ (Finset.sum t Kloc + (1 / 2) * m⁻¹) * weighted u := by
              have hcoeff_le :
                  Finset.sum t Kloc ≤ Finset.sum t Kloc + (1 / 2) * m⁻¹ := by
                have htail_nonneg : 0 ≤ (1 / 2 : ℝ) * m⁻¹ := by positivity
                linarith
              exact mul_le_mul_of_nonneg_right hcoeff_le hu_weighted_nonneg
    · -- Outside the chart union, the complement positivity lemma controls the denominator.
      have hm_u : m ≤ weighted u := hm_lower u hu_norm hu_linearized hu_local_dist hu_Ufin
      have hinf_v0 :
          Metric.infDist u zeroSlice ≤ dist u v0 := Metric.infDist_le_dist_of_mem hv0_mem
      have hhalf_le :
          (1 / 2 : ℝ) ≤ ((1 / 2 : ℝ) * m⁻¹) * weighted u := by
        have hmul :
            ((1 / 2 : ℝ) * m⁻¹) * m ≤ ((1 / 2 : ℝ) * m⁻¹) * weighted u := by
          gcongr
        have hm_ne : m ≠ 0 := ne_of_gt hm_pos
        calc
          (1 / 2 : ℝ) = ((1 / 2 : ℝ) * m⁻¹) * m := by
            field_simp [hm_ne]
          _ ≤ ((1 / 2 : ℝ) * m⁻¹) * weighted u := hmul
      calc
        Metric.infDist u zeroSlice ≤ dist u v0 := hinf_v0
        _ ≤ 1 / 2 := by
              exact le_of_lt hu_dist
        _ ≤ ((1 / 2 : ℝ) * m⁻¹) * weighted u := hhalf_le
        _ ≤ (Finset.sum t Kloc + (1 / 2) * m⁻¹) * weighted u := by
              nlinarith
/-- Helper for Chapter09 Theorem 9.1.3: near a unit weighted-zero slice point, the raw
correction theorem can now return a unit weighted-zero witness directly by extracting a point from
the local unit slice. -/
lemma existsRawLocalWeightedZeroCorrection_near_zeroSlicePoint
    (P : QuadraticProgram n me mi) (xStar v0 : Point) (lamStar : Fin (me + mi) → ℝ)
    (hKKT :
      P.toConstrainedOptimizationProblem.IsKKTPoint (pointEquiv xStar) lamStar)
    (hv0_norm : ‖v0‖ = 1)
    (hv0_linearized :
      pointEquiv v0 ∈
        P.toConstrainedOptimizationProblem.linearizedFeasibleDirectionSet (pointEquiv xStar))
    (hv0_weighted :
      (∑ i : Fin (me + mi),
        lamStar i *
          P.toConstrainedOptimizationProblem.linearizedConstraintPairing
            (pointEquiv xStar) (pointEquiv v0) i) = 0) :
    ∃ ε > 0, ∃ K ≥ 0,
      ∀ u : Point,
        ‖u‖ = 1 →
        pointEquiv u ∈
          P.toConstrainedOptimizationProblem.linearizedFeasibleDirectionSet (pointEquiv xStar) →
        dist u v0 < ε →
        ∃ w : Point,
          ‖w‖ = 1 ∧
            pointEquiv w ∈
              P.toConstrainedOptimizationProblem.linearizedFeasibleDirectionSet
                (pointEquiv xStar) ∧
            (∑ i : Fin (me + mi),
              lamStar i *
                P.toConstrainedOptimizationProblem.linearizedConstraintPairing
                  (pointEquiv xStar) (pointEquiv w) i) = 0 ∧
            ‖u - w‖ ≤
              K *
                (∑ i : Fin (me + mi),
                  lamStar i *
                    P.toConstrainedOptimizationProblem.linearizedConstraintPairing
                      (pointEquiv xStar) (pointEquiv u) i) := by
  classical
  let problem := P.toConstrainedOptimizationProblem
  let weighted : Point → ℝ :=
    fun u ↦
      ∑ i : Fin (me + mi),
        lamStar i *
          problem.linearizedConstraintPairing (pointEquiv xStar) (pointEquiv u) i
  let zeroSlice : Set Point :=
    {w : Point |
      ‖w‖ = 1 ∧
        pointEquiv w ∈ problem.linearizedFeasibleDirectionSet (pointEquiv xStar) ∧
        weighted w = 0}
  have hv0_mem : v0 ∈ zeroSlice := by
    exact ⟨hv0_norm, hv0_linearized, by simpa [weighted, problem] using hv0_weighted⟩
  have hzero_nonempty : zeroSlice.Nonempty := ⟨v0, hv0_mem⟩
  rcases
      P.localInfDist_unitWeightedZeroSlice_near_zeroSlicePoint_le_mul_weightedPairing
        xStar v0 lamStar hKKT hv0_norm hv0_linearized hv0_weighted with
    ⟨ε0, hε0_pos, K0, hK0_nonneg, hInfDist⟩
  refine ⟨ε0, hε0_pos, K0 + 1, by positivity, ?_⟩
  intro u hu_norm hu_linearized hu_dist
  have hu_weighted_nonneg : 0 ≤ weighted u := by
    -- Linearized feasibility keeps the KKT-weighted pairing nonnegative.
    simpa [weighted, problem] using
      P.weightedConstraintPairing_nonneg_of_linearizedFeasibleDirection
        (xStar := xStar) (d := u) lamStar hKKT hu_linearized
  by_cases hu_weighted_zero : weighted u = 0
  · -- If the current point already lies on the unit weighted-zero slice, it is its own witness.
    refine ⟨u, hu_norm, hu_linearized, ?_, ?_⟩
    · simpa [weighted, problem] using hu_weighted_zero
    · have hu_weighted_zero' :
          (∑ i : Fin (me + mi),
            lamStar i *
              problem.linearizedConstraintPairing (pointEquiv xStar) (pointEquiv u) i) = 0 := by
        simpa [weighted] using hu_weighted_zero
      rw [hu_weighted_zero']
      simp
  · have hu_weighted_pos : 0 < weighted u := by
      exact lt_of_le_of_ne hu_weighted_nonneg (Ne.symm hu_weighted_zero)
    have hdist_le :
        Metric.infDist u zeroSlice ≤ K0 * weighted u := by
      simpa [zeroSlice, weighted, problem] using hInfDist u hu_norm hu_linearized hu_dist
    have hdist_lt :
        Metric.infDist u zeroSlice < (K0 + 1) * weighted u := by
      nlinarith
    rcases (Metric.infDist_lt_iff hzero_nonempty).mp hdist_lt with ⟨w, hw_mem, huw_lt⟩
    rcases hw_mem with ⟨hw_norm, hw_linearized, hw_weighted⟩
    refine ⟨w, hw_norm, hw_linearized, ?_, ?_⟩
    · simpa [weighted, problem] using hw_weighted
    · have huw_lt' :
          ‖u - w‖ <
            (K0 + 1) *
              (∑ i : Fin (me + mi),
                lamStar i *
                  problem.linearizedConstraintPairing (pointEquiv xStar) (pointEquiv u) i) := by
        simpa [weighted, dist_eq_norm] using huw_lt
      exact le_of_lt huw_lt'

/-- Helper for Chapter09 Theorem 9.1.3: every point of the unit weighted-zero slice should have
a local quantitative correction neighborhood inside the same unit slice. -/
lemma existsLocalUnitWeightedZeroCorrection_near_zeroSlicePoint
    (P : QuadraticProgram n me mi) (xStar v0 : Point) (lamStar : Fin (me + mi) → ℝ)
    (hKKT :
      P.toConstrainedOptimizationProblem.IsKKTPoint (pointEquiv xStar) lamStar)
    (hv0_norm : ‖v0‖ = 1)
    (hv0_linearized :
      pointEquiv v0 ∈
        P.toConstrainedOptimizationProblem.linearizedFeasibleDirectionSet (pointEquiv xStar))
    (hv0_weighted :
      (∑ i : Fin (me + mi),
        lamStar i *
          P.toConstrainedOptimizationProblem.linearizedConstraintPairing
            (pointEquiv xStar) (pointEquiv v0) i) = 0) :
    ∃ ε > 0, ∃ K ≥ 0,
      ∀ u : Point,
        ‖u‖ = 1 →
        pointEquiv u ∈
          P.toConstrainedOptimizationProblem.linearizedFeasibleDirectionSet (pointEquiv xStar) →
        dist u v0 < ε →
        ∃ v : Point,
          ‖v‖ = 1 ∧
            pointEquiv v ∈
              P.toConstrainedOptimizationProblem.linearizedFeasibleDirectionSet
                (pointEquiv xStar) ∧
            (∑ i : Fin (me + mi),
              lamStar i *
                P.toConstrainedOptimizationProblem.linearizedConstraintPairing
                  (pointEquiv xStar) (pointEquiv v) i) = 0 ∧
            ‖u - v‖ ≤
              K *
                (∑ i : Fin (me + mi),
                  lamStar i *
                    P.toConstrainedOptimizationProblem.linearizedConstraintPairing
                      (pointEquiv xStar) (pointEquiv u) i) := by
  classical
  let problem := P.toConstrainedOptimizationProblem
  let weighted : Point → ℝ :=
    fun u ↦
      ∑ i : Fin (me + mi),
        lamStar i *
          problem.linearizedConstraintPairing (pointEquiv xStar) (pointEquiv u) i
  rcases
      P.existsRawLocalWeightedZeroCorrection_near_zeroSlicePoint
        xStar v0 lamStar hKKT hv0_norm hv0_linearized hv0_weighted with
    ⟨ε0, hε0_pos, K0, hK0_nonneg, hraw⟩
  refine ⟨ε0, hε0_pos, K0, hK0_nonneg, ?_⟩
  intro u hu_norm hu_linearized hu_dist
  rcases hraw u hu_norm hu_linearized hu_dist with
    ⟨v, hv_norm, hv_linearized, hv_weighted, huv_bound⟩
  -- The raw theorem already returns a unit weighted-zero witness, so no normalization is needed.
  exact ⟨v, hv_norm, hv_linearized, hv_weighted, huv_bound⟩

/-- Helper for Chapter09 Theorem 9.1.3: a nonempty unit weighted-zero slice should provide the
uniform direct correction witness used by the sufficiency proof. -/
lemma existsUnitWeightedZeroCorrection_on_nonemptyZeroSlice
    (P : QuadraticProgram n me mi) (xStar : Point) (lamStar : Fin (me + mi) → ℝ)
    (hKKT :
      P.toConstrainedOptimizationProblem.IsKKTPoint (pointEquiv xStar) lamStar)
    (hzeroSlice :
      {u : Point |
          ‖u‖ = 1 ∧
            pointEquiv u ∈
              P.toConstrainedOptimizationProblem.linearizedFeasibleDirectionSet
                (pointEquiv xStar) ∧
            (∑ i : Fin (me + mi),
              lamStar i *
                P.toConstrainedOptimizationProblem.linearizedConstraintPairing
                  (pointEquiv xStar) (pointEquiv u) i) = 0}.Nonempty) :
    ∃ K ≥ 0,
      ∀ u : Point,
        ‖u‖ = 1 →
        pointEquiv u ∈
          P.toConstrainedOptimizationProblem.linearizedFeasibleDirectionSet (pointEquiv xStar) →
        ∃ v : Point,
          ‖v‖ = 1 ∧
            pointEquiv v ∈
              P.toConstrainedOptimizationProblem.linearizedFeasibleDirectionSet
                (pointEquiv xStar) ∧
            (∑ i : Fin (me + mi),
              lamStar i *
                P.toConstrainedOptimizationProblem.linearizedConstraintPairing
                  (pointEquiv xStar) (pointEquiv v) i) = 0 ∧
            ‖u - v‖ ≤
              K *
                (∑ i : Fin (me + mi),
                  lamStar i *
                    P.toConstrainedOptimizationProblem.linearizedConstraintPairing
                      (pointEquiv xStar) (pointEquiv u) i) := by
  classical
  let problem := P.toConstrainedOptimizationProblem
  let weighted : Point → ℝ :=
    fun u ↦
      ∑ i : Fin (me + mi),
        lamStar i *
          problem.linearizedConstraintPairing (pointEquiv xStar) (pointEquiv u) i
  let unitSlice : Set Point :=
    {u : Point |
      ‖u‖ = 1 ∧
        pointEquiv u ∈ problem.linearizedFeasibleDirectionSet (pointEquiv xStar)}
  let zeroSlice : Set Point :=
    {u : Point |
      ‖u‖ = 1 ∧
        pointEquiv u ∈ problem.linearizedFeasibleDirectionSet (pointEquiv xStar) ∧
        weighted u = 0}
  rcases hzeroSlice with ⟨vRef, hvRef_norm, hvRef_linearized, hvRef_weighted⟩
  have hunitCompact : IsCompact unitSlice := by
    -- The unit linearized-feasible slice is the compact sphere cut out by finitely many closed
    -- affine-sign conditions.
    simpa [unitSlice, problem] using P.isCompact_unitLinearizedFeasibleSlice xStar lamStar hKKT
  have hzeroCompact : IsCompact zeroSlice := by
    -- The weighted-zero slice is the corresponding closed level set inside the unit slice.
    simpa [zeroSlice, weighted, problem] using P.isCompact_unitWeightedZeroSlice xStar lamStar hKKT
  have hweighted_cont : Continuous weighted := by
    -- The weighted pairing is a finite sum of continuous linearized pairings.
    dsimp [weighted]
    fun_prop
  have hlocal :
      ∀ z : zeroSlice,
        ∃ ε > 0, ∃ K ≥ 0,
          ∀ u : Point,
            u ∈ unitSlice →
            dist u z < ε →
            ∃ v : Point, v ∈ zeroSlice ∧ ‖u - v‖ ≤ K * weighted u := by
    intro z
    rcases z.2 with ⟨hz_norm, hz_linearized, hz_weighted⟩
    -- Around each weighted-zero unit direction, invoke the local correction theorem-local API.
    rcases
        P.existsLocalUnitWeightedZeroCorrection_near_zeroSlicePoint
          xStar z lamStar hKKT hz_norm hz_linearized hz_weighted with
      ⟨ε, hε_pos, K, hK_nonneg, hcorr⟩
    refine ⟨ε, hε_pos, K, hK_nonneg, ?_⟩
    intro u hu_slice hu_dist
    rcases hu_slice with ⟨hu_norm, hu_linearized⟩
    rcases hcorr u hu_norm hu_linearized hu_dist with
      ⟨v, hv_norm, hv_linearized, hv_weighted, huv_bound⟩
    exact ⟨v, ⟨hv_norm, hv_linearized, hv_weighted⟩, huv_bound⟩
  choose ε hε_pos Kloc hKloc_nonneg hcorr using hlocal
  obtain ⟨t, htcover⟩ :=
    hzeroCompact.elim_finite_subcover
      (fun z : zeroSlice ↦ Metric.ball (z : Point) (ε z))
      (fun _ ↦ Metric.isOpen_ball) <| by
        intro x hx
        refine Set.mem_iUnion.2 ?_
        refine ⟨⟨x, hx⟩, ?_⟩
        simpa [Metric.mem_ball] using hε_pos ⟨x, hx⟩
  let Ufin : Set Point := ⋃ z : zeroSlice, ⋃ _ : z ∈ t, Metric.ball (z : Point) (ε z)
  have hUfin_open : IsOpen Ufin := by
    -- The finitely many local correction neighborhoods form an open set.
    dsimp [Ufin]
    exact isOpen_iUnion fun _ ↦ isOpen_iUnion fun _ ↦ Metric.isOpen_ball
  have hzero_subset_Ufin : zeroSlice ⊆ Ufin := by
    simpa [Ufin] using htcover
  have hcompCompact : IsCompact (unitSlice \ Ufin) := hunitCompact.diff hUfin_open
  obtain ⟨m, hm_pos, hm_lower⟩ :=
    hcompCompact.exists_forall_le' hweighted_cont.continuousOn (a := (0 : ℝ)) <| by
      intro u hu
      have hu_slice : u ∈ unitSlice := hu.1
      have hu_notU : u ∉ Ufin := hu.2
      rcases hu_slice with ⟨hu_norm, hu_linearized⟩
      have hnonneg : 0 ≤ weighted u := by
        simpa [weighted, problem] using
          P.weightedConstraintPairing_nonneg_of_linearizedFeasibleDirection
            (xStar := xStar) (d := u) lamStar hKKT hu_linearized
      have hne : weighted u ≠ 0 := by
        intro hzero
        exact hu_notU (hzero_subset_Ufin ⟨hu_norm, hu_linearized, hzero⟩)
      exact lt_of_le_of_ne hnonneg (Ne.symm hne)
  have hsum_nonneg : 0 ≤ (Finset.sum t Kloc) := by
    exact Finset.sum_nonneg fun z _ ↦ hKloc_nonneg z
  refine ⟨(Finset.sum t Kloc) + 2 * m⁻¹, ?_, ?_⟩
  · -- The global constant is the sum of the local constants and the complement constant.
    exact add_nonneg hsum_nonneg (mul_nonneg (by norm_num) (by positivity))
  · intro u hu_norm hu_linearized
    have hu_slice : u ∈ unitSlice := ⟨hu_norm, hu_linearized⟩
    have hweighted_nonneg : 0 ≤ weighted u := by
      simpa [weighted, problem] using
        P.weightedConstraintPairing_nonneg_of_linearizedFeasibleDirection
          (xStar := xStar) (d := u) lamStar hKKT hu_linearized
    by_cases hu_Ufin : u ∈ Ufin
    · -- Inside the finite union of local balls, one local chart already gives the correction.
      rcases Set.mem_iUnion.1 hu_Ufin with ⟨z, hu_Ufin⟩
      rcases Set.mem_iUnion.1 hu_Ufin with ⟨hz_t, hu_ball⟩
      rcases hcorr z u hu_slice hu_ball with ⟨v, hv_zeroSlice, huv_bound⟩
      rcases hv_zeroSlice with ⟨hv_norm, hv_linearized, hv_weighted⟩
      have hKloc_le : Kloc z ≤ (Finset.sum t Kloc) := by
        exact Finset.single_le_sum (fun y _ ↦ hKloc_nonneg y) hz_t
      refine ⟨v, hv_norm, hv_linearized, hv_weighted, ?_⟩
      calc
        ‖u - v‖ ≤ Kloc z * weighted u := huv_bound
        _ ≤ (Finset.sum t Kloc) * weighted u := by
              gcongr
        _ ≤ ((Finset.sum t Kloc) + 2 * m⁻¹) * weighted u := by
              have hcoeff_le :
                  Finset.sum t Kloc ≤ (Finset.sum t Kloc) + 2 * m⁻¹ := by
                have htail_nonneg : 0 ≤ 2 * m⁻¹ := by positivity
                linarith
              exact mul_le_mul_of_nonneg_right hcoeff_le hweighted_nonneg
    · -- Away from the local neighborhoods, the weighted pairing has a uniform positive lower bound.
      refine ⟨vRef, hvRef_norm, hvRef_linearized, hvRef_weighted, ?_⟩
      have hm_u : m ≤ weighted u := hm_lower u ⟨hu_slice, hu_Ufin⟩
      have huvRef_le_two : ‖u - vRef‖ ≤ 2 := by
        calc
          ‖u - vRef‖ ≤ ‖u‖ + ‖vRef‖ := norm_sub_le _ _
          _ = 2 := by norm_num [hu_norm, hvRef_norm]
      have htwo_le :
          (2 : ℝ) ≤ (2 * m⁻¹) * weighted u := by
        have hmul :
            (2 * m⁻¹) * m ≤ (2 * m⁻¹) * weighted u := by
          gcongr
        have hm_ne : m ≠ 0 := ne_of_gt hm_pos
        calc
          (2 : ℝ) = (2 * m⁻¹) * m := by
            field_simp [hm_ne]
          _ ≤ (2 * m⁻¹) * weighted u := hmul
      calc
        ‖u - vRef‖ ≤ 2 := huvRef_le_two
        _ ≤ (2 * m⁻¹) * weighted u := htwo_le
        _ ≤ ((Finset.sum t Kloc) + 2 * m⁻¹) * weighted u := by
              nlinarith

/-- Helper for Chapter09 Theorem 9.1.3: the real missing geometric input is the cone-level error
bound from the linearized-feasible cone to the exposed face `weighted = 0`. -/
lemma infDist_weightedZeroCone_le_mul_weightedPairing
    (P : QuadraticProgram n me mi) (xStar : Point) (lamStar : Fin (me + mi) → ℝ)
    (hKKT :
      P.toConstrainedOptimizationProblem.IsKKTPoint (pointEquiv xStar) lamStar) :
    ∃ K ≥ 0,
      ∀ u : Point,
        pointEquiv u ∈
          P.toConstrainedOptimizationProblem.linearizedFeasibleDirectionSet (pointEquiv xStar) →
        Metric.infDist u
            {w : Point |
              pointEquiv w ∈
                P.toConstrainedOptimizationProblem.linearizedFeasibleDirectionSet
                  (pointEquiv xStar) ∧
              (∑ i : Fin (me + mi),
                lamStar i *
                  P.toConstrainedOptimizationProblem.linearizedConstraintPairing
                    (pointEquiv xStar) (pointEquiv w) i) = 0} ≤
          K *
            (∑ i : Fin (me + mi),
              lamStar i *
                P.toConstrainedOptimizationProblem.linearizedConstraintPairing
                  (pointEquiv xStar) (pointEquiv u) i) := by
  classical
  let problem := P.toConstrainedOptimizationProblem
  let weighted : Point → ℝ :=
    fun u ↦
      ∑ i : Fin (me + mi),
        lamStar i *
          problem.linearizedConstraintPairing (pointEquiv xStar) (pointEquiv u) i
  let cone0 : Set Point :=
    {w : Point |
      pointEquiv w ∈ problem.linearizedFeasibleDirectionSet (pointEquiv xStar) ∧
        weighted w = 0}
  have hgrad :
      problem.HasActiveConstraintGradientsAt (pointEquiv xStar) := by
    have hfull : problem.HasConstraintGradientsAt (pointEquiv xStar) :=
      P.toConstrainedOptimizationProblem_hasConstraintGradientsAt xStar
    exact hfull.hasActiveConstraintGradientsAt
  have hzero_linearized :
      pointEquiv (0 : Point) ∈ problem.linearizedFeasibleDirectionSet (pointEquiv xStar) := by
    -- The zero direction satisfies every linearized-feasibility equation and inequality.
    rw [problem.mem_linearizedFeasibleDirectionSet_iff_explicit]
    refine ⟨hKKT.feasible, hgrad, ?_, ?_⟩
    · intro i hi
      simp [ConstrainedOptimizationProblem.linearizedConstraintPairing_eq]
    · intro i hi
      simp [ConstrainedOptimizationProblem.linearizedConstraintPairing_eq]
  have hzero_weighted : weighted (0 : Point) = 0 := by
    -- The KKT-weighted linearized pairing vanishes at the zero direction.
    simp [weighted]
  have hzero_mem : (0 : Point) ∈ cone0 := ⟨hzero_linearized, hzero_weighted⟩
  -- Route correction: the empty unit weighted-zero slice already gives a global cone estimate by
  -- comparing every direction to `0`; only the nonempty slice still needs the local face chart.
  by_cases hzeroSlice :
      {u : Point |
          ‖u‖ = 1 ∧
            pointEquiv u ∈ problem.linearizedFeasibleDirectionSet (pointEquiv xStar) ∧
            weighted u = 0} =
        ∅
  · have hnozero :
        ∀ u : Point,
          ‖u‖ = 1 →
          pointEquiv u ∈ problem.linearizedFeasibleDirectionSet (pointEquiv xStar) →
          weighted u ≠ 0 := by
      intro u hu_norm hu_linearized hweighted_zero
      have hu_mem :
          u ∈ {u : Point |
            ‖u‖ = 1 ∧
              pointEquiv u ∈ problem.linearizedFeasibleDirectionSet (pointEquiv xStar) ∧
              weighted u = 0} := ⟨hu_norm, hu_linearized, hweighted_zero⟩
      rw [hzeroSlice] at hu_mem
      exact hu_mem.elim
    rcases
        P.positiveActivePairing_pos_inf_of_unitSlice_no_zero xStar lamStar hKKT
          (by
            intro u hu_norm hu_linearized
            simpa [weighted] using hnozero u hu_norm hu_linearized) with
      ⟨m, hm_pos, hm_lower⟩
    refine ⟨m⁻¹, by positivity, ?_⟩
    intro u hu_linearized
    by_cases hu_zero : u = 0
    · -- The cone estimate is exact at the origin.
      calc
        Metric.infDist u cone0 = 0 := by
          rw [hu_zero]
          exact Metric.infDist_zero_of_mem hzero_mem
        _ ≤ m⁻¹ * weighted u := by simp [hu_zero, weighted]
    · let uHat : Point := ‖u‖⁻¹ • u
      have hu_norm_ne : ‖u‖ ≠ 0 := norm_ne_zero_iff.2 hu_zero
      have huHat_norm : ‖uHat‖ = 1 := by
        calc
          ‖uHat‖ = ‖‖u‖⁻¹ • u‖ := by rfl
          _ = |‖u‖⁻¹| * ‖u‖ := norm_smul _ _
          _ = 1 := by
                rw [abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
                field_simp [hu_norm_ne]
      have huHat_linearized :
          pointEquiv uHat ∈ problem.linearizedFeasibleDirectionSet (pointEquiv xStar) := by
        -- Scaling by the inverse norm keeps the direction in the linearized-feasible cone.
        simpa [uHat] using
          P.smul_mem_linearizedFeasibleDirectionSet (xStar := xStar) (d := u) hu_linearized
            (t := ‖u‖⁻¹) (inv_nonneg.mpr (norm_nonneg _))
      have hweighted_lower : m ≤ weighted uHat := by
        -- On the empty-slice branch, every unit linearized-feasible direction has uniformly
        -- positive weighted pairing.
        simpa [weighted] using hm_lower uHat huHat_norm huHat_linearized
      have hu_eq : ‖u‖ • uHat = u := by
        -- Reassemble the original direction from its normalized representative.
        dsimp [uHat]
        rw [smul_smul, show ‖u‖ * ‖u‖⁻¹ = 1 by field_simp [hu_norm_ne], one_smul]
      have hweighted_scale : weighted u = ‖u‖ * weighted uHat := by
        -- The weighted pairing is homogeneous of degree one on the cone.
        calc
          weighted u = weighted (‖u‖ • uHat) := by rw [hu_eq]
          _ = ‖u‖ * weighted uHat := by
                simpa [weighted, problem] using
                  P.weightedConstraintPairing_smul (xStar := xStar) (d := uHat) lamStar ‖u‖
      have hnorm_le : ‖u‖ ≤ m⁻¹ * weighted u := by
        have hm_inv_nonneg : 0 ≤ m⁻¹ := by positivity
        have hone_le : (1 : ℝ) ≤ m⁻¹ * weighted uHat := by
          have hm_ne : m ≠ 0 := ne_of_gt hm_pos
          calc
            (1 : ℝ) = m⁻¹ * m := by field_simp [hm_ne]
            _ ≤ m⁻¹ * weighted uHat := by
                  exact mul_le_mul_of_nonneg_left hweighted_lower hm_inv_nonneg
        calc
          ‖u‖ = ‖u‖ * 1 := by ring
          _ ≤ ‖u‖ * (m⁻¹ * weighted uHat) := by
                exact mul_le_mul_of_nonneg_left hone_le (norm_nonneg _)
          _ = m⁻¹ * weighted u := by rw [hweighted_scale]; ring
      -- The empty-slice branch only needs the cone point `0`.
      calc
        Metric.infDist u cone0 ≤ dist u 0 := Metric.infDist_le_dist_of_mem hzero_mem
        _ = ‖u‖ := by simp [dist_eq_norm]
        _ ≤ m⁻¹ * weighted u := hnorm_le
  · have hzeroNonempty :
        {u : Point |
            ‖u‖ = 1 ∧
              pointEquiv u ∈ problem.linearizedFeasibleDirectionSet (pointEquiv xStar) ∧
              weighted u = 0}.Nonempty := by
        exact Set.nonempty_iff_ne_empty.mpr hzeroSlice
    rcases P.existsUnitWeightedZeroCorrection_on_nonemptyZeroSlice xStar lamStar hKKT
        (by simpa [weighted, problem] using hzeroNonempty) with
      ⟨K, hK_nonneg, hcorr⟩
    refine ⟨K, hK_nonneg, ?_⟩
    intro u hu_linearized
    by_cases hu_zero : u = 0
    · -- The cone estimate is exact at the origin.
      calc
        Metric.infDist u cone0 = 0 := by
          rw [hu_zero]
          exact Metric.infDist_zero_of_mem hzero_mem
        _ ≤ K * weighted u := by simp [hu_zero, weighted]
    · let uHat : Point := ‖u‖⁻¹ • u
      have hu_norm_ne : ‖u‖ ≠ 0 := norm_ne_zero_iff.2 hu_zero
      have huHat_norm : ‖uHat‖ = 1 := by
        calc
          ‖uHat‖ = ‖‖u‖⁻¹ • u‖ := by rfl
          _ = |‖u‖⁻¹| * ‖u‖ := norm_smul _ _
          _ = 1 := by
                rw [abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
                field_simp [hu_norm_ne]
      have huHat_linearized :
          pointEquiv uHat ∈ problem.linearizedFeasibleDirectionSet (pointEquiv xStar) := by
        -- Scaling by the inverse norm keeps the direction in the linearized-feasible cone.
        simpa [uHat] using
          P.smul_mem_linearizedFeasibleDirectionSet (xStar := xStar) (d := u) hu_linearized
            (t := ‖u‖⁻¹) (inv_nonneg.mpr (norm_nonneg _))
      rcases hcorr uHat huHat_norm huHat_linearized with
        ⟨vHat, hvHat_norm, hvHat_linearized, hvHat_weighted, huvHat_dist⟩
      let w : Point := ‖u‖ • vHat
      have hw_linearized :
          pointEquiv w ∈ problem.linearizedFeasibleDirectionSet (pointEquiv xStar) := by
        -- Rescaling the corrected unit witness returns to the original cone.
        simpa [w] using
          P.smul_mem_linearizedFeasibleDirectionSet (xStar := xStar) (d := vHat) hvHat_linearized
            (t := ‖u‖) (norm_nonneg _)
      have hvHat_weighted_zero : weighted vHat = 0 := by
        simpa [weighted, problem] using hvHat_weighted
      have hw_weighted : weighted w = 0 := by
        -- Weighted-zero is homogeneous on the cone.
        calc
          weighted w = ‖u‖ * weighted vHat := by
            simpa [w, weighted, problem] using
              P.weightedConstraintPairing_smul (xStar := xStar) (d := vHat) lamStar ‖u‖
          _ = 0 := by rw [hvHat_weighted_zero]; ring
      have hw_mem : w ∈ cone0 := ⟨hw_linearized, hw_weighted⟩
      have hu_eq : ‖u‖ • uHat = u := by
        -- Reassemble the original direction from its normalized representative.
        dsimp [uHat]
        rw [smul_smul, show ‖u‖ * ‖u‖⁻¹ = 1 by field_simp [hu_norm_ne], one_smul]
      have hweighted_scale : weighted u = ‖u‖ * weighted uHat := by
        -- The weighted pairing is homogeneous of degree one on the cone.
        calc
          weighted u = weighted (‖u‖ • uHat) := by rw [hu_eq]
          _ = ‖u‖ * weighted uHat := by
                simpa [weighted, problem] using
                  P.weightedConstraintPairing_smul (xStar := xStar) (d := uHat) lamStar ‖u‖
      have hsub : u - w = ‖u‖ • (uHat - vHat) := by
        -- Expand the scaled difference before taking norms.
        have hu_sub : u - w = (‖u‖ • uHat) - w := by
          exact congrArg (fun z : Point ↦ z - w) hu_eq.symm
        calc
          u - w = (‖u‖ • uHat) - w := hu_sub
          _ = (‖u‖ • uHat) - (‖u‖ • vHat) := by rfl
          _ = ‖u‖ • (uHat - vHat) := by rw [smul_sub]
      have huvw_dist :
          dist u w ≤ K * weighted u := by
        -- Scale the unit-slice witness back to the original cone direction.
        calc
          dist u w = ‖u - w‖ := by simp [dist_eq_norm]
          _ = ‖‖u‖ • (uHat - vHat)‖ := by rw [hsub]
          _ = ‖u‖ * ‖uHat - vHat‖ := by
                rw [norm_smul, Real.norm_of_nonneg (norm_nonneg _)]
          _ ≤ ‖u‖ * (K * weighted uHat) := by
                gcongr
          _ = K * weighted u := by
                rw [hweighted_scale]
                ring
      exact le_trans (Metric.infDist_le_dist_of_mem hw_mem) huvw_dist

/-- Helper for Chapter09 Theorem 9.1.3: the nonempty weighted-zero branch reduces to a global
distance estimate from the unit linearized-feasible slice to the unit weighted-zero slice. -/
lemma infDist_unitWeightedZeroSlice_le_mul_weightedPairing
    (P : QuadraticProgram n me mi) (xStar : Point) (lamStar : Fin (me + mi) → ℝ)
    (hKKT :
      P.toConstrainedOptimizationProblem.IsKKTPoint (pointEquiv xStar) lamStar)
    (hzeroSlice :
      {u : Point |
          ‖u‖ = 1 ∧
            pointEquiv u ∈
              P.toConstrainedOptimizationProblem.linearizedFeasibleDirectionSet
                (pointEquiv xStar) ∧
            (∑ i : Fin (me + mi),
              lamStar i *
                P.toConstrainedOptimizationProblem.linearizedConstraintPairing
                  (pointEquiv xStar) (pointEquiv u) i) = 0}.Nonempty) :
    ∃ K ≥ 0,
      ∀ u : Point,
        ‖u‖ = 1 →
        pointEquiv u ∈
          P.toConstrainedOptimizationProblem.linearizedFeasibleDirectionSet (pointEquiv xStar) →
        Metric.infDist u
            {v : Point |
              ‖v‖ = 1 ∧
                pointEquiv v ∈
                  P.toConstrainedOptimizationProblem.linearizedFeasibleDirectionSet
                    (pointEquiv xStar) ∧
                (∑ i : Fin (me + mi),
                  lamStar i *
                    P.toConstrainedOptimizationProblem.linearizedConstraintPairing
                      (pointEquiv xStar) (pointEquiv v) i) = 0} ≤
          K *
            (∑ i : Fin (me + mi),
              lamStar i *
                P.toConstrainedOptimizationProblem.linearizedConstraintPairing
                  (pointEquiv xStar) (pointEquiv u) i) := by
  classical
  let problem := P.toConstrainedOptimizationProblem
  let weighted : Point → ℝ :=
    fun u ↦
      ∑ i : Fin (me + mi),
        lamStar i *
          problem.linearizedConstraintPairing (pointEquiv xStar) (pointEquiv u) i
  let cone0 : Set Point :=
    {w : Point |
      pointEquiv w ∈ problem.linearizedFeasibleDirectionSet (pointEquiv xStar) ∧
        weighted w = 0}
  let slice : Set Point :=
    {v : Point |
      ‖v‖ = 1 ∧
        pointEquiv v ∈ problem.linearizedFeasibleDirectionSet (pointEquiv xStar) ∧
        weighted v = 0}
  rcases P.infDist_weightedZeroCone_le_mul_weightedPairing xStar lamStar hKKT with
    ⟨K0, hK0_nonneg, hCone⟩
  rcases hzeroSlice with ⟨v0, hv0_norm, hv0_linearized, hv0_weighted⟩
  have hcone_nonempty : cone0.Nonempty := by
    have hzero_linearized :
        pointEquiv (0 : Point) ∈ problem.linearizedFeasibleDirectionSet (pointEquiv xStar) := by
      simpa using
        P.smul_mem_linearizedFeasibleDirectionSet (xStar := xStar) (d := v0) hv0_linearized
          (t := 0) le_rfl
    have hzero_weighted : weighted (0 : Point) = 0 := by
      calc
        weighted (0 : Point) = weighted (0 • v0) := by simp
        _ = 0 * weighted v0 := by
              simpa [weighted, problem] using
                P.weightedConstraintPairing_smul (xStar := xStar) (d := v0) lamStar 0
        _ = 0 := by simp [hv0_weighted]
    exact ⟨0, hzero_linearized, hzero_weighted⟩
  refine ⟨4 * (K0 + 1), by positivity, ?_⟩
  intro u hu_norm hu_linearized
  have hweighted_nonneg : 0 ≤ weighted u := by
    simpa [weighted, problem] using
      P.weightedConstraintPairing_nonneg_of_linearizedFeasibleDirection
        (xStar := xStar) (d := u) lamStar hKKT hu_linearized
  by_cases hWeightedZero : weighted u = 0
  · have hu_mem : u ∈ slice := ⟨hu_norm, hu_linearized, hWeightedZero⟩
    calc
      Metric.infDist u slice = 0 := Metric.infDist_zero_of_mem hu_mem
      _ ≤ (4 * (K0 + 1)) * weighted u := by
            rw [hWeightedZero]
            positivity
  · have hWeightedPos : 0 < weighted u := by
        have hWeightedNe : 0 ≠ weighted u := by
          simpa [ne_comm] using hWeightedZero
        exact lt_of_le_of_ne hweighted_nonneg hWeightedNe
    by_cases hSmall : weighted u < (2 * (K0 + 1))⁻¹
    · have hdist_lt :
          Metric.infDist u cone0 < (K0 + 1) * weighted u := by
        refine lt_of_le_of_lt (hCone u hu_linearized) ?_
        nlinarith
      rcases (Metric.infDist_lt_iff hcone_nonempty).mp hdist_lt with ⟨w, hw_mem, huw_lt⟩
      rcases hw_mem with ⟨hw_linearized, hw_weighted⟩
      have huw_half : dist u w < 1 / 2 := by
        have hK01_pos : 0 < K0 + 1 := by linarith
        have hthreshold : (K0 + 1) * weighted u < 1 / 2 := by
          have hsmall_mul : weighted u * (2 * (K0 + 1)) < 1 := by
            have h2K_pos : 0 < 2 * (K0 + 1) := by positivity
            have h2K_ne : 2 * (K0 + 1) ≠ 0 := ne_of_gt h2K_pos
            have hmul :
                weighted u * (2 * (K0 + 1)) <
                  (2 * (K0 + 1))⁻¹ * (2 * (K0 + 1)) := by
              exact mul_lt_mul_of_pos_right hSmall h2K_pos
            calc
              weighted u * (2 * (K0 + 1)) <
                  (2 * (K0 + 1))⁻¹ * (2 * (K0 + 1)) := hmul
              _ = 1 := by field_simp [h2K_ne]
          nlinarith
        exact lt_trans huw_lt hthreshold
      have hw_ne : w ≠ 0 := by
        intro hw_zero
        have : (1 : ℝ) < 1 / 2 := by
          calc
            (1 : ℝ) = dist u 0 := by simpa [dist_eq_norm, hu_norm]
            _ = dist u w := by simpa [hw_zero]
            _ < 1 / 2 := huw_half
        linarith
      let v : Point := ‖w‖⁻¹ • w
      have hv_norm : ‖v‖ = 1 := by
        calc
          ‖v‖ = ‖‖w‖⁻¹ • w‖ := by rfl
          _ = |‖w‖⁻¹| * ‖w‖ := norm_smul _ _
          _ = 1 := by
                rw [abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
                field_simp [norm_ne_zero_iff.2 hw_ne]
      have hv_linearized :
          pointEquiv v ∈ problem.linearizedFeasibleDirectionSet (pointEquiv xStar) := by
        simpa [v] using
          P.smul_mem_linearizedFeasibleDirectionSet (xStar := xStar) (d := w) hw_linearized
            (t := ‖w‖⁻¹) (inv_nonneg.mpr (norm_nonneg _))
      have hv_weighted : weighted v = 0 := by
        calc
          weighted v = ‖w‖⁻¹ * weighted w := by
            simpa [v, weighted, problem] using
              P.weightedConstraintPairing_smul (xStar := xStar) (d := w) lamStar ‖w‖⁻¹
          _ = 0 := by simp [hw_weighted]
      have hnormalize :
          ‖u - v‖ ≤ 2 * ‖u - w‖ := by
        simpa [v] using dist_normalize_le_two_mul_dist_of_unit (u := u) (w := w) hu_norm hw_ne
      calc
        Metric.infDist u slice ≤ dist u v := Metric.infDist_le_dist_of_mem ⟨hv_norm, hv_linearized, hv_weighted⟩
        _ = ‖u - v‖ := by simp [dist_eq_norm]
        _ ≤ 2 * ‖u - w‖ := hnormalize
        _ = 2 * dist u w := by simp [dist_eq_norm]
        _ ≤ 2 * ((K0 + 1) * weighted u) := by
              nlinarith [le_of_lt huw_lt]
        _ ≤ (4 * (K0 + 1)) * weighted u := by
          nlinarith
    · have hlarge : (2 * (K0 + 1))⁻¹ ≤ weighted u := le_of_not_gt hSmall
      have hinf_two : Metric.infDist u slice ≤ 2 := by
        have huv0 : dist u v0 ≤ 2 := by
          calc
            dist u v0 = ‖u - v0‖ := by simp [dist_eq_norm]
            _ ≤ ‖u‖ + ‖v0‖ := norm_sub_le _ _
            _ = 2 := by
                  norm_num [hu_norm, hv0_norm]
        exact le_trans (Metric.infDist_le_dist_of_mem ⟨hv0_norm, hv0_linearized, hv0_weighted⟩) huv0
      have hbound_two : (2 : ℝ) ≤ (4 * (K0 + 1)) * weighted u := by
        have hmul :
            (4 * (K0 + 1)) * (2 * (K0 + 1))⁻¹ ≤ (4 * (K0 + 1)) * weighted u := by
          gcongr
        have hK01_pos : 0 < K0 + 1 := by linarith
        have hK01_ne : K0 + 1 ≠ 0 := ne_of_gt hK01_pos
        have hscale_eq : (4 * (K0 + 1)) * (2 * (K0 + 1))⁻¹ = (2 : ℝ) := by
          field_simp [hK01_ne]
          ring
        calc
          (2 : ℝ) = (4 * (K0 + 1)) * (2 * (K0 + 1))⁻¹ := by
            exact hscale_eq.symm
          _ ≤ (4 * (K0 + 1)) * weighted u := hmul
      exact le_trans hinf_two hbound_two

/-- Helper for Chapter09 Theorem 9.1.3: in the nonempty weighted-zero-slice branch, every unit
linearized-feasible direction should have a nearby unit weighted-zero correction inside the same
cone. -/
lemma existsUnitWeightedZeroCorrection_of_unitLinearizedFeasibleDirection
    (P : QuadraticProgram n me mi) (xStar : Point) (lamStar : Fin (me + mi) → ℝ)
    (hKKT :
      P.toConstrainedOptimizationProblem.IsKKTPoint (pointEquiv xStar) lamStar)
    (hzeroSlice :
      {u : Point |
          ‖u‖ = 1 ∧
            pointEquiv u ∈
              P.toConstrainedOptimizationProblem.linearizedFeasibleDirectionSet
                (pointEquiv xStar) ∧
            (∑ i : Fin (me + mi),
              lamStar i *
                P.toConstrainedOptimizationProblem.linearizedConstraintPairing
                  (pointEquiv xStar) (pointEquiv u) i) = 0}.Nonempty) :
    ∃ K ≥ 0,
      ∀ u : Point,
        ‖u‖ = 1 →
        pointEquiv u ∈
          P.toConstrainedOptimizationProblem.linearizedFeasibleDirectionSet (pointEquiv xStar) →
        ∃ v : Point,
          ‖v‖ = 1 ∧
            pointEquiv v ∈
              P.toConstrainedOptimizationProblem.linearizedFeasibleDirectionSet
                (pointEquiv xStar) ∧
            (∑ i : Fin (me + mi),
              lamStar i *
                P.toConstrainedOptimizationProblem.linearizedConstraintPairing
                  (pointEquiv xStar) (pointEquiv v) i) = 0 ∧
            ‖u - v‖ ≤
              K *
                (∑ i : Fin (me + mi),
                  lamStar i *
                    P.toConstrainedOptimizationProblem.linearizedConstraintPairing
                      (pointEquiv xStar) (pointEquiv u) i) := by
  -- Route correction: the main proof route should consume the direct unit-slice correction
  -- witness, not rebuild it from the cone-distance wrappers.
  exact P.existsUnitWeightedZeroCorrection_on_nonemptyZeroSlice xStar lamStar hKKT hzeroSlice

/-- Helper for Chapter09 Theorem 9.1.3: the only remaining missing quantitative step is a
uniform unit-slice bound controlling the negative quadratic term by the nonnegative KKT-weighted
linearized-constraint pairing. -/
lemma quadraticLowerBound_of_unitLinearizedFeasibleDirection
    (P : QuadraticProgram n me mi) (xStar : Point) (lamStar : Fin (me + mi) → ℝ)
    (hKKT :
      P.toConstrainedOptimizationProblem.IsKKTPoint (pointEquiv xStar) lamStar)
    (hSONC : P.HasSecondOrderNecessaryCondition xStar lamStar) :
    ∃ C ≥ 0,
      ∀ u : Point,
        ‖u‖ = 1 →
        pointEquiv u ∈
          P.toConstrainedOptimizationProblem.linearizedFeasibleDirectionSet (pointEquiv xStar) →
          - inner ℝ u (Matrix.toEuclideanLin P.G u) ≤
            C *
              (∑ i : Fin (me + mi),
                lamStar i *
                  P.toConstrainedOptimizationProblem.linearizedConstraintPairing
                    (pointEquiv xStar) (pointEquiv u) i) := by
  classical
  let problem := P.toConstrainedOptimizationProblem
  -- Route correction: the old active-null-cone projection target was stronger than needed.
  -- The remaining support lemma only has to correct a unit linearized-feasible direction to the
  -- weighted-zero slice inside the same cone, then transfer quadratic nonnegativity back by a
  -- bounded continuity estimate.
  by_cases hposEmpty : problem.positiveActiveIneqIndexSet (pointEquiv xStar) lamStar = ∅
  · refine ⟨0, le_rfl, ?_⟩
    intro u hu_norm hu_linearized
    have hu_ne : u ≠ 0 := by
      intro hu_zero
      simp [hu_zero] at hu_norm
    rcases (problem.mem_linearizedFeasibleDirectionSet_iff_explicit
        (pointEquiv xStar) (pointEquiv u)).1 hu_linearized with
      ⟨_, _, hEqPairing, _⟩
    have hWeightedZero :
        ∑ i : Fin (me + mi),
          lamStar i * problem.linearizedConstraintPairing
            (pointEquiv xStar) (pointEquiv u) i = 0 := by
      -- With no positive-active inequality, equality pairings vanish and every remaining
      -- inequality multiplier is zero, so the weighted sum is identically zero.
      refine Finset.sum_eq_zero ?_
      intro i _
      have hi_union : i ∈ problem.eqIndices ∪ problem.ineqIndices := by
        change
          i ∈ P.toStandardConstrainedOptimizationProblem.eqIndices ∪
            P.toStandardConstrainedOptimizationProblem.ineqIndices
        rw [P.toStandardConstrainedOptimizationProblem.eqIndices_union_ineqIndices]
        simp
      rcases hi_union with hi_eq | hi_ineq
      · rw [hEqPairing i hi_eq, mul_zero]
      · have hi_not_pos : i ∉ problem.positiveActiveIneqIndexSet (pointEquiv xStar) lamStar := by
          simpa [hposEmpty]
        rw [hKKT.multiplier_eq_zero_of_not_mem_positiveActiveIneqIndexSet hi_ineq hi_not_pos,
          zero_mul]
    have hQuadraticNonneg :
        0 ≤ inner ℝ u (Matrix.toEuclideanLin P.G u) := by
      -- The empty positive-active block means the unit linearized-feasible direction is already
      -- a null-constraint direction once the weighted pairing vanishes.
      exact
        P.quadraticNonneg_of_linearizedFeasibleDirection_of_weightedPairing_eq_zero
          (xStar := xStar) (d := u) lamStar hKKT hSONC hu_linearized hu_ne hWeightedZero
    -- The desired lower bound is then immediate with constant `C = 0`.
    simpa [hWeightedZero] using neg_nonpos.mpr hQuadraticNonneg
  · let weighted : Point → ℝ :=
      fun u ↦
        ∑ i : Fin (me + mi),
          lamStar i *
            problem.linearizedConstraintPairing (pointEquiv xStar) (pointEquiv u) i
    let q : Point → ℝ := fun u ↦ inner ℝ u (Matrix.toEuclideanLin P.G u)
    by_cases hzeroSlice :
        {u : Point |
            ‖u‖ = 1 ∧
              pointEquiv u ∈ problem.linearizedFeasibleDirectionSet (pointEquiv xStar) ∧
              weighted u = 0} =
          ∅
    · have hnozero :
          ∀ u : Point,
            ‖u‖ = 1 →
            pointEquiv u ∈ problem.linearizedFeasibleDirectionSet (pointEquiv xStar) →
            weighted u ≠ 0 := by
        intro u hu_norm hu_linearized hwu
        have hu_mem :
            u ∈ {u : Point |
              ‖u‖ = 1 ∧
                pointEquiv u ∈ problem.linearizedFeasibleDirectionSet (pointEquiv xStar) ∧
                weighted u = 0} := by
          exact ⟨hu_norm, hu_linearized, hwu⟩
        rw [hzeroSlice] at hu_mem
        exact hu_mem.elim
      rcases
          P.positiveActivePairing_pos_inf_of_unitSlice_no_zero xStar lamStar hKKT
            (by
              intro u hu_norm hu_linearized
              simpa [weighted] using hnozero u hu_norm hu_linearized) with
        ⟨m, hm_pos, hm_lower⟩
      let N : ℝ := ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin P.G)‖
      refine ⟨m⁻¹ * N, by positivity, ?_⟩
      intro u hu_norm hu_linearized
      have hu_le : ‖u‖ ≤ 1 := by simpa [hu_norm]
      have hweighted_lower : m ≤ weighted u := by
        simpa [weighted] using hm_lower u hu_norm hu_linearized
      have hquadratic_bound : - q u ≤ N := by
        have habs : |q u| ≤ N := by
          simpa [q, N] using P.abs_quadraticForm_le_opNorm_of_norm_le_one (u := u) hu_le
        exact le_trans (neg_le_abs _) habs
      have hm_inv_nonneg : 0 ≤ m⁻¹ := by positivity
      have hone_le : 1 ≤ m⁻¹ * weighted u := by
        have hmul := mul_le_mul_of_nonneg_left hweighted_lower hm_inv_nonneg
        have hm_ne : m ≠ 0 := ne_of_gt hm_pos
        simpa [hm_ne, mul_assoc, mul_left_comm, mul_comm] using hmul
      have hbound_weighted : N ≤ (m⁻¹ * N) * weighted u := by
        calc
          N = N * 1 := by ring
          _ ≤ N * (m⁻¹ * weighted u) := by
                exact mul_le_mul_of_nonneg_left hone_le (by positivity)
          _ = (m⁻¹ * N) * weighted u := by ring
      exact le_trans hquadratic_bound hbound_weighted
    · have hzeroNonempty :
          {u : Point |
              ‖u‖ = 1 ∧
                pointEquiv u ∈ problem.linearizedFeasibleDirectionSet (pointEquiv xStar) ∧
                weighted u = 0}.Nonempty := by
        exact Set.nonempty_iff_ne_empty.mpr hzeroSlice
      rcases P.existsUnitWeightedZeroCorrection_of_unitLinearizedFeasibleDirection
          xStar lamStar hKKT (by simpa [weighted] using hzeroNonempty) with
        ⟨K, hK_nonneg, hcorr⟩
      rcases P.quadraticFormNeg_le_mul_dist_of_unit_nonneg_reference with
        ⟨L, hL_nonneg, htransport⟩
      refine ⟨L * K, mul_nonneg hL_nonneg hK_nonneg, ?_⟩
      intro u hu_norm hu_linearized
      rcases hcorr u hu_norm hu_linearized with
        ⟨v, hv_norm, hv_linearized, hv_weighted_zero, huv_dist⟩
      have hv_ne : v ≠ 0 := by
        intro hv_zero
        simp [hv_zero] at hv_norm
      have hv_quadratic_nonneg :
          0 ≤ q v := by
        simpa [q, weighted] using
          P.quadraticNonneg_of_linearizedFeasibleDirection_of_weightedPairing_eq_zero
            (xStar := xStar) (d := v) lamStar hKKT hSONC hv_linearized hv_ne
            (by simpa [weighted] using hv_weighted_zero)
      have htransport_uv : - q u ≤ L * ‖u - v‖ := htransport u v hu_norm hv_norm hv_quadratic_nonneg
      calc
        - q u ≤ L * ‖u - v‖ := htransport_uv
        _ ≤ L * (K * weighted u) := by
              gcongr
        _ = (L * K) * weighted u := by
              ring

/-- Helper for Chapter09 Theorem 9.1.3: a uniform closed-ball lower bound for the quadratic
objective near `xStar` would finish the reverse implication once the exact gap formula and the
positive-active first-order sign are in place. -/
lemma objective_le_on_small_feasible_closedBall_of_isKKTPoint_of_secondOrderNecessaryCondition
    (P : QuadraticProgram n me mi) (xStar : Point) (lamStar : Fin (me + mi) → ℝ)
    (hxStar : xStar ∈ P.feasibleSet)
    (hKKT :
      P.toConstrainedOptimizationProblem.IsKKTPoint (pointEquiv xStar) lamStar)
    (hSONC : P.HasSecondOrderNecessaryCondition xStar lamStar) :
    ∃ δ > 0,
      ∀ x : Point, x ∈ P.feasibleSet ∩ Metric.closedBall xStar δ → P.objective xStar ≤ P.objective x := by
  let problem := P.toConstrainedOptimizationProblem
  let weighted : Point → ℝ :=
    fun d ↦
      ∑ i : Fin (me + mi),
        lamStar i * problem.linearizedConstraintPairing
          (pointEquiv xStar) (pointEquiv d) i
  let quadratic : Point → ℝ := fun d ↦ inner ℝ d (Matrix.toEuclideanLin P.G d)
  rcases P.quadraticLowerBound_of_unitLinearizedFeasibleDirection xStar lamStar hKKT hSONC with
    ⟨C, hC_nonneg, hunitLower⟩
  refine ⟨(C + 1)⁻¹, by positivity, ?_⟩
  intro x hx
  rcases hx with ⟨hxFeasible, hxBall⟩
  by_cases hxx : x = xStar
  · -- The base point already satisfies the desired objective comparison.
    simpa [hxx]
  let d : Point := x - xStar
  let r : ℝ := ‖d‖
  let u : Point := r⁻¹ • d
  have hd_ne : d ≠ 0 := sub_ne_zero.mpr hxx
  have hr_pos : 0 < r := by
    dsimp [r, d]
    exact norm_pos_iff.2 hd_ne
  have hd_linearized :
      pointEquiv d ∈ problem.linearizedFeasibleDirectionSet (pointEquiv xStar) :=
    P.sub_mem_linearizedFeasibleDirectionSet_of_feasible hxStar hxFeasible
  have hu_linearized :
      pointEquiv u ∈ problem.linearizedFeasibleDirectionSet (pointEquiv xStar) := by
    -- Normalize the feasible displacement into the unit slice of the same linearized cone.
    exact
      P.smul_mem_linearizedFeasibleDirectionSet (xStar := xStar) (d := d) hd_linearized
        (t := r⁻¹) (inv_nonneg.mpr (le_of_lt hr_pos))
  have hr_ne : r ≠ 0 := ne_of_gt hr_pos
  have hu_norm : ‖u‖ = 1 := by
    -- The normalized displacement has unit norm by construction.
    dsimp [u]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      show ‖d‖ = r by rfl,
      inv_mul_cancel₀ hr_ne]
  have hunitBound :
      - quadratic u ≤ C * weighted u := by
    -- Apply the theorem-local unit-slice bound on the normalized feasible direction.
    simpa [weighted, quadratic, problem] using hunitLower u hu_norm hu_linearized
  have hr_smul_u : r • u = d := by
    -- Re-expand the original displacement from the normalized direction.
    dsimp [u]
    rw [smul_smul, show r * r⁻¹ = 1 by field_simp [hr_ne], one_smul]
  have hd_eq : d = r • u := hr_smul_u.symm
  have hweighted_scale : weighted d = r * weighted u := by
    -- The weighted linearized pairing is homogeneous of degree one.
    calc
      weighted d = weighted (r • u) := by rw [hd_eq]
      _ = r * weighted u := by
            simpa [weighted, problem] using
              P.weightedConstraintPairing_smul (xStar := xStar) (d := u) lamStar r
  have hquadratic_scale : quadratic d = r ^ (2 : ℕ) * quadratic u := by
    -- The quadratic term is homogeneous of degree two.
    calc
      quadratic d = quadratic (r • u) := by rw [hd_eq]
      _ = r ^ (2 : ℕ) * quadratic u := by
            simpa [quadratic] using P.quadraticForm_smul u r
  have hweighted_nonneg : 0 ≤ weighted d := by
    -- Feasible displacements already have nonnegative KKT-weighted pairing.
    simpa [weighted, problem, d] using
      P.weightedConstraintPairing_nonneg_of_feasibleDisplacement
        (xStar := xStar) (x := x) lamStar hxStar hxFeasible hKKT
  have hr_le : r ≤ (C + 1)⁻¹ := by
    -- The closed-ball hypothesis is exactly the radius control needed for the quadratic tail.
    dsimp [r, d]
    simpa [Metric.mem_closedBall, dist_eq_norm] using hxBall
  have hCr_le_one : C * r ≤ 1 := by
    have hmul :
        r * (C + 1) ≤ ((C + 1)⁻¹ : ℝ) * (C + 1) := by
      exact mul_le_mul_of_nonneg_right hr_le (by positivity)
    have hballMul : r * (C + 1) ≤ 1 := by
      have hC1_ne : C + 1 ≠ 0 := by linarith
      simpa [inv_mul_cancel₀ hC1_ne] using hmul
    nlinarith
  have hquadratic_lower : - quadratic d ≤ C * r * weighted d := by
    -- Rescale the unit-slice estimate back to the original feasible displacement.
    rw [hquadratic_scale, hweighted_scale]
    nlinarith [hunitBound, hC_nonneg, le_of_lt hr_pos]
  have hgap :
      P.objective x - P.objective xStar =
        weighted d + (1 / 2 : ℝ) * quadratic d := by
    -- Rewrite the exact objective gap through the local names `weighted` and `quadratic`.
    simpa [weighted, quadratic, problem, d] using
      P.objectiveSub_eq_stationaryPairing_add_halfQuadratic
        (xStar := xStar) (x := x) lamStar hKKT
  have hgap_nonneg : 0 ≤ P.objective x - P.objective xStar := by
    -- The exact gap identity and the chosen radius force the first-order term to dominate any
    -- negative quadratic contribution.
    rw [hgap]
    nlinarith [hquadratic_lower, hweighted_nonneg, hCr_le_one]
  linarith

/-- Helper for Chapter09 Theorem 9.1.3: the reverse implication reduces to a uniform local
estimate on feasible directions near the critical cone. -/
lemma isLocalMinOn_of_isKKTPoint_with_secondOrderNecessaryCondition
    (P : QuadraticProgram n me mi) (xStar : Point) (lamStar : Fin (me + mi) → ℝ)
    (hxStar : xStar ∈ P.feasibleSet)
    (hKKT :
      P.toConstrainedOptimizationProblem.IsKKTPoint (pointEquiv xStar) lamStar)
    (hSONC : P.HasSecondOrderNecessaryCondition xStar lamStar) :
    IsLocalMinOn P.objective P.feasibleSet xStar := by
  -- Route correction: replace the unstable bad-sequence contradiction with the intended
  -- closed-ball lower bound once it has been packaged as a theorem-local helper.
  rcases
      P.objective_le_on_small_feasible_closedBall_of_isKKTPoint_of_secondOrderNecessaryCondition
        xStar lamStar hxStar hKKT hSONC with
    ⟨δ, hδ, hball⟩
  have hConstrained :
      IsConstrainedLocalMinOn P.objective P.feasibleSet xStar :=
    (isConstrainedLocalMinOn_iff_exists_forall_mem_closedBall
      P.objective P.feasibleSet xStar).2 ⟨hxStar, ⟨δ, hδ, hball⟩⟩
  exact hConstrained.2

/-- Theorem 9 1 3: for a feasible point `xStar` of the quadratic program `P`,
`xStar` is a local minimizer if and only if there exists a multiplier vector `λ*` such that
`(xStar, λ*)` is a Chapter 8 KKT pair for the constrained-problem bridge of `P` and the
Chapter 9 second-order necessary condition holds on the corresponding null-constraint
directions. -/
theorem isLocalMinOn_iff_exists_isKKTPoint_with_secondOrderNecessaryCondition
    (P : QuadraticProgram n me mi) (xStar : Point)
    (hxStar : xStar ∈ P.feasibleSet) :
    IsLocalMinOn P.objective P.feasibleSet xStar ↔
      ∃ lamStar : Fin (me + mi) → ℝ,
        P.toConstrainedOptimizationProblem.IsKKTPoint (pointEquiv xStar) lamStar ∧
          P.HasSecondOrderNecessaryCondition xStar lamStar := by
  constructor
  · -- The forward implication is exactly the established Chapter 9 second-order necessity theorem.
    intro hLocalMin
    exact P.exists_isKKTPoint_with_secondOrderNecessaryCondition xStar hxStar hLocalMin
  · -- The backward implication is delegated to the theorem-local sufficiency helper above.
    rintro ⟨lamStar, hKKT, hSONC⟩
    exact
      P.isLocalMinOn_of_isKKTPoint_with_secondOrderNecessaryCondition
        xStar lamStar hxStar hKKT hSONC

end QuadraticProgram

end Chapter09Theorem913
