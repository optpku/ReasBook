/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import ReasLib.Optimization.Optimality.SmoothFritzJohn
import SunYuanOptimizationTheoryMethods.Chapter08.Theorem_8_2_11

noncomputable section

section Chapter08Theorem8216

variable {n m : ℕ} {E I : Set (Fin m)}

local notation "Point" => Fin n → ℝ
local notation "EPoint" => EuclideanSpace ℝ (Fin n)

open scoped BigOperators Gradient

namespace ConstrainedOptimizationProblem

-- Domain sampling:
-- * primary domain: first-order necessary conditions for constrained optimization
-- * sampled owners:
--   `ConstrainedOptimizationProblem.mem_iff` from Chapter 1
--   `ConstrainedOptimizationProblem.mem_feasibleSet_iff` from `Definition_8_1_1`
--   `ConstrainedOptimizationProblem.HasConstraintGradientsAt` from `Definition_8_2_2`
--   `ConstrainedOptimizationProblem.IsKKTPoint` from `Theorem_8_2_7`
--   mathlib's `DifferentiableAt.hasGradientAt`
-- * owner abstraction chosen here:
--   `source-facing`: `problem.IsFritzJohnPoint xStar lambdaZero lambda`
--   `core/canonical`: chapter feasibility `xStar ∈ problem` together with the chapter's
--   pointwise differentiability owners at `xStar`
--   `bridge/view`: derived equality- and inequality-constraint lemmas recovered from feasibility
-- * primitive data vs derived API:
--   feasibility is primitive through the existing constrained-problem owner; the pointwise
--   equality and inequality constraint formulas are derived API and should not be stored as
--   separate fields; likewise the local smoothness input belongs to the existing pointwise
--   differentiability owners rather than to a new neighborhood-level wrapper

/-- `problem.IsFritzJohnPoint xStar lambdaZero lambda` records the Fritz John multiplier
conditions at `xStar`: feasibility via the existing constrained-problem owner, differentiability
of the objective and every constraint at `xStar`, stationarity, dual feasibility on inequality
constraints, complementary slackness on inequality constraints, and nontriviality of the
multiplier pair `(lambdaZero, lambda)`. The equality and inequality constraint formulas are
recovered from `feasible`. -/
@[mk_iff]
class IsFritzJohnPoint
    (problem : ConstrainedOptimizationProblem n m E I)
    (xStar : Point) (lambdaZero : ℝ) (lambda : Fin m → ℝ) : Prop where
  feasible : xStar ∈ problem
  objectiveDifferentiableAt : DifferentiableAt ℝ problem.objective xStar
  hasConstraintGradientsAt : problem.HasConstraintGradientsAt xStar
  objectiveMultiplier_nonneg : 0 ≤ lambdaZero
  stationarity :
    lambdaZero • gradient problem.euclideanObjective (WithLp.toLp 2 xStar) -
        ∑ i : Fin m, lambda i • gradient (problem.euclideanConstraint i) (WithLp.toLp 2 xStar) =
      0
  dualFeasible :
    ∀ i ∈ problem.ineqIndices, 0 ≤ lambda i
  complementarySlackness :
    ∀ i ∈ problem.ineqIndices, lambda i * problem.constraint i xStar = 0
  multipliers_not_all_zero :
    0 < lambdaZero ^ 2 + ∑ i : Fin m, (lambda i) ^ 2

/-- `problem.IsFritzJohnPoint xStar lambdaZero lambda` is a proposition. -/
instance instSubsingletonIsFritzJohnPoint
    (problem : ConstrainedOptimizationProblem n m E I)
    (xStar : Point) (lambdaZero : ℝ) (lambda : Fin m → ℝ) :
    Subsingleton (problem.IsFritzJohnPoint xStar lambdaZero lambda) :=
  inferInstance

/-- A Fritz John point satisfies all equality constraints. -/
theorem IsFritzJohnPoint.eq_constraints
    {problem : ConstrainedOptimizationProblem n m E I}
    {xStar : Point} {lambdaZero : ℝ} {lambda : Fin m → ℝ}
    (h : problem.IsFritzJohnPoint xStar lambdaZero lambda) :
    ∀ i ∈ problem.eqIndices, problem.constraint i xStar = 0 := by
  intro i hi
  exact (problem.mem_iff xStar).1 h.feasible |>.1 i hi

/-- A Fritz John point satisfies all inequality constraints. -/
theorem IsFritzJohnPoint.ineq_constraints
    {problem : ConstrainedOptimizationProblem n m E I}
    {xStar : Point} {lambdaZero : ℝ} {lambda : Fin m → ℝ}
    (h : problem.IsFritzJohnPoint xStar lambdaZero lambda) :
    ∀ i ∈ problem.ineqIndices, 0 ≤ problem.constraint i xStar := by
  exact (problem.mem_iff xStar).1 h.feasible |>.2

/-- A Fritz John multiplier family with strictly positive objective multiplier normalizes to the
canonical Chapter 8 KKT owner. -/
theorem IsFritzJohnPoint.toIsKKTPoint
    {problem : ConstrainedOptimizationProblem n m E I}
    {xStar : Point} {lambdaZero : ℝ} {lambda : Fin m → ℝ}
    (h : problem.IsFritzJohnPoint xStar lambdaZero lambda)
    (hlambdaZero : 0 < lambdaZero) :
    problem.IsKKTPoint xStar (fun i ↦ lambda i / lambdaZero) := by
  have hlambdaZero_ne : lambdaZero ≠ 0 := ne_of_gt hlambdaZero
  refine
    { feasible := h.feasible
      dualFeasible := ?_
      stationarity := ?_
      complementarySlackness := ?_ }
  · intro i hi
    exact div_nonneg (h.dualFeasible i hi) hlambdaZero.le
  · -- Scale the Fritz John stationarity identity by `lambdaZero⁻¹` to recover KKT stationarity.
    rw [problem.gradient_euclideanLagrangian_eq_objective_sub_sum xStar
      (fun i ↦ lambda i / lambdaZero) h.objectiveDifferentiableAt h.hasConstraintGradientsAt]
    have hscaled :
        lambdaZero⁻¹ •
            (lambdaZero • gradient problem.euclideanObjective (WithLp.toLp 2 xStar) -
              ∑ i : Fin m, lambda i • gradient (problem.euclideanConstraint i)
                (WithLp.toLp 2 xStar)) =
          0 := by
      simpa using congrArg (fun z : EPoint ↦ lambdaZero⁻¹ • z) h.stationarity
    simpa [div_eq_mul_inv, smul_sub, Finset.smul_sum, smul_smul, hlambdaZero_ne,
      mul_assoc, mul_left_comm, mul_comm] using hscaled
  · intro i hi
    calc
      (lambda i / lambdaZero) * problem.constraint i xStar
          = (lambda i * problem.constraint i xStar) * lambdaZero⁻¹ := by
              rw [div_eq_mul_inv, mul_assoc, mul_comm lambdaZero⁻¹, ← mul_assoc]
      _ = 0 := by rw [h.complementarySlackness i hi, zero_mul]

/-- A normalized KKT multiplier family is already a Fritz John multiplier family with objective
multiplier `1`. -/
theorem IsKKTPoint.toIsFritzJohnPoint
    {problem : ConstrainedOptimizationProblem n m E I}
    {xStar : Point} {lamStar : Fin m → ℝ}
    (h : problem.IsKKTPoint xStar lamStar)
    (h_objective : DifferentiableAt ℝ problem.objective xStar)
    (h_constraints : problem.HasConstraintGradientsAt xStar) :
    problem.IsFritzJohnPoint xStar 1 lamStar := by
  refine
    { feasible := h.feasible
      objectiveDifferentiableAt := h_objective
      hasConstraintGradientsAt := h_constraints
      objectiveMultiplier_nonneg := zero_le_one
      stationarity := ?_
      dualFeasible := h.dualFeasible
      complementarySlackness := h.complementarySlackness
      multipliers_not_all_zero := ?_ }
  · -- Route correction: reuse the imported Lagrangian-gradient bridge instead of rebuilding it.
    calc
      (1 : ℝ) • gradient problem.euclideanObjective (WithLp.toLp 2 xStar) -
          ∑ i : Fin m, lamStar i • gradient (problem.euclideanConstraint i)
            (WithLp.toLp 2 xStar)
          = gradient problem.euclideanObjective (WithLp.toLp 2 xStar) -
              ∑ i : Fin m, lamStar i • gradient (problem.euclideanConstraint i)
                (WithLp.toLp 2 xStar) := by simp
      _ = ∇ (problem.euclideanLagrangian lamStar) (WithLp.toLp 2 xStar) := by
            symm
            exact problem.gradient_euclideanLagrangian_eq_objective_sub_sum
              xStar lamStar h_objective h_constraints
      _ = 0 := h.stationarity
  · -- The objective multiplier `1` already makes the Fritz John family nontrivial.
    have hsum_nonneg : 0 ≤ ∑ i : Fin m, (lamStar i) ^ 2 := by
      exact Finset.sum_nonneg fun i _ ↦ sq_nonneg (lamStar i)
    nlinarith

/-- If the objective multiplier is already normalized to `1`, the Fritz John conditions are the
canonical Chapter 8 KKT conditions with the same constraint multiplier vector. -/
theorem IsFritzJohnPoint.toIsKKTPoint_of_objectiveMultiplier_eq_one
    {problem : ConstrainedOptimizationProblem n m E I}
    {xStar : Point} {lambdaZero : ℝ} {lambda : Fin m → ℝ}
    (h : problem.IsFritzJohnPoint xStar lambdaZero lambda)
    (hlambdaZero : lambdaZero = 1) :
    problem.IsKKTPoint xStar lambda := by
  simpa [hlambdaZero] using h.toIsKKTPoint (hlambdaZero ▸ zero_lt_one)

end ConstrainedOptimizationProblem

/-- sun_yuan_otm_ch08_theorem_8_2_16_0399

Chapter08 Theorem 8.2.16: if `xStar` is a feasible local minimizer of the constrained
problem `problem`, and the objective and every constraint are `C¹` on an open set `D`
containing `problem.feasibleSet`, then there exist a scalar multiplier `lambdaZero` and a
vector multiplier `lambda` such that `problem.IsFritzJohnPoint xStar lambdaZero lambda`. -/
theorem exists_fritzJohnMultipliers_of_isLocalMinOn
    (problem : ConstrainedOptimizationProblem n m E I) (xStar : Point) (D : Set Point)
    (hxStar : xStar ∈ problem)
    (h_localMin : IsLocalMinOn problem.objective problem.feasibleSet xStar)
    (hD_open : IsOpen D)
    (hD_feasible : problem.feasibleSet ⊆ D)
    (h_objectiveContDiffOn : ContDiffOn ℝ 1 problem.objective D)
    (h_constraintContDiffOn : ∀ i, ContDiffOn ℝ 1 (problem.constraint i) D) :
    ∃ lambdaZero : ℝ, ∃ lambda : Fin m → ℝ,
      problem.IsFritzJohnPoint xStar lambdaZero lambda := by
  have hxStar_mem_D : xStar ∈ D := hD_feasible ((problem.mem_feasibleSet_iff xStar).1 hxStar)
  have h_objectiveContDiff : ContDiffAt ℝ 1 problem.objective xStar :=
    h_objectiveContDiffOn.contDiffAt (hD_open.mem_nhds hxStar_mem_D)
  have h_constraintContDiff : problem.HasConstraintContDiffAt xStar := by
    intro i
    exact (h_constraintContDiffOn i).contDiffAt (hD_open.mem_nhds hxStar_mem_D)
  have h_objective : DifferentiableAt ℝ problem.objective xStar :=
    h_objectiveContDiff.differentiableAt (by norm_num)
  have h_constraints : problem.HasConstraintGradientsAt xStar :=
    h_constraintContDiff.hasConstraintGradientsAt
  let a : EPoint := WithLp.toLp 2 xStar
  let e := EuclideanSpace.equiv (Fin n) ℝ
  have hf : ContDiffAt ℝ 1 problem.euclideanObjective a :=
    h_objectiveContDiff.comp a e.contDiff.contDiffAt
  have hc (i : Fin m) : ContDiffAt ℝ 1 (problem.euclideanConstraint i) a :=
    (h_constraintContDiff i).comp a e.contDiff.contDiffAt
  have hfeas (y : EPoint) :
      e y ∈ problem ↔ ∀ i, (i ∈ I → 0 ≤ problem.euclideanConstraint i y) ∧
        (i ∉ I → problem.euclideanConstraint i y = 0) := by
    rw [problem.mem_iff]
    constructor
    · rintro ⟨hE, hI⟩ i
      refine ⟨hI i, fun h => hE i ?_⟩
      have hi : i ∈ E ∪ I := by rw [problem.eqIndices_union_ineqIndices]; trivial
      exact hi.resolve_right h
    · intro h
      exact ⟨fun i hi => (h i).2 (Set.disjoint_left.mp problem.eqIndices_disjoint_ineqIndices hi),
        fun i => (h i).1⟩
  have hm : IsLocalMinOn problem.euclideanObjective
      {y | ∀ i, (i ∈ I → 0 ≤ problem.euclideanConstraint i y) ∧
        (i ∉ I → problem.euclideanConstraint i y = 0)} a := by
    apply eventually_nhdsWithin_iff.mpr
    have he : Filter.Tendsto e (nhds a) (nhds xStar) := e.continuous.continuousAt
    filter_upwards [he.eventually (eventually_nhdsWithin_iff.mp h_localMin)] with y hy hyfeas
    exact hy ((hfeas y).mpr hyfeas)
  obtain ⟨s, u, hn, hs, hu, hcomp, hstat⟩ :=
    SmoothFritzJohn.exists_multipliers I problem.euclideanConstraint hf hc
      ((hfeas a).mp hxStar) hm
  refine ⟨s, u, hxStar, h_objective, h_constraints, hs, sub_eq_zero.mpr hstat, hu, hcomp, ?_⟩
  by_contra! h
  have hns : 0 ≤ ∑ i, u i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hs0 : s = 0 := by nlinarith
  have hus : ∑ i, u i ^ 2 = 0 := by nlinarith
  have hu0 : u = 0 := by
    funext i
    have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (u j))).mp hus i
      (Finset.mem_univ _)
    simpa using hi
  rw [hs0, hu0, show ((0 : ℝ), (0 : Fin m → ℝ)) = 0 from rfl, norm_zero] at hn
  exact zero_ne_one hn

end Chapter08Theorem8216
