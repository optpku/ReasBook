/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter10.Lemma_10_6_6
import SunYuanOptimizationTheoryMethods.Chapter10.Theorem_10_6_1

noncomputable section

open Filter

section

variable {n m : ℕ}

local notation "Point" => EuclideanSpace ℝ (Fin n)
local notation "ConstraintPoint" => EuclideanSpace ℝ (Fin m)

-- Domain sampling:
-- * `StandardPenaltyProblem.nonsmoothExactPenalty` and `IsStrongDistanceFunction` in
--   `Definition_10_6_extra_1` are the canonical Chapter 10 exact-penalty owners.
-- * `StandardPenaltyProblem.activeConstraintSet`, `StandardPenaltyProblem.LicqAt`, and
--   `StandardPenaltyProblem.toConstrainedOptimizationProblem` in
--   `StandardPenaltyProblemBridge` are the chapter's canonical active-set, LICQ, and bridge
--   owners.
-- * `StandardPenaltyProblem.IsLagrangeMultiplier` in `Theorem_10_6_1` is the chapter's
--   mixed-constraint KKT owner.
-- * `IsLocalMin` in Chapter 1 is the canonical unconstrained local-minimum owner, while
--   `IsLocalMinOn` remains the constrained owner for the source hypothesis on
--   `problem.feasibleSet`.
-- This file therefore uses the consolidated Chapter 10 source-facing bridge surface and states
-- Theorem 10.6.7 with the canonical Chapter 1 local-minimum owners and the canonical Chapter 10
-- LICQ owner.

/-- Helper for Chapter10 Theorem 10.6.7: negating unconstrained local minimality produces a
sequence of nearby points whose objective values are strictly below the base value. -/
lemma existsCounterexampleSequenceOfNotIsLocalMin
    {F : Point → ℝ} {xStar : Point}
    (h_not : ¬ IsLocalMin F xStar) :
    ∃ xSeq : ℕ → Point,
      ∀ k,
        ‖xSeq k - xStar‖ ≤ 1 / ((k : ℝ) + 1) ∧
          F (xSeq k) < F xStar := by
  have h_no_ball :
      ¬ ∃ δ > 0, ∀ x : Point, ‖x - xStar‖ < δ → F xStar ≤ F x := by
    intro h_ball
    exact h_not ((isLocalMin_iff_exists_forall_norm_sub_lt F xStar).2 h_ball)
  push Not at h_no_ball
  have h_choose :
      ∀ k : ℕ,
        ∃ x : Point,
          ‖x - xStar‖ < 1 / ((k : ℝ) + 1) ∧
            F x < F xStar := by
    intro k
    have hk_pos : 0 < 1 / ((k : ℝ) + 1) := by
      positivity
    simpa using h_no_ball (1 / ((k : ℝ) + 1)) hk_pos
  choose xSeq hxSeq using h_choose
  refine ⟨xSeq, ?_⟩
  intro k
  rcases hxSeq k with ⟨hx_dist, hx_lt⟩
  exact ⟨le_of_lt hx_dist, hx_lt⟩

/-- Helper for Chapter10 Theorem 10.6.7: once a bad subsequence lies in the closed feasible
minimizing ball around `xStar`, the strict penalty improvement forces eventual infeasibility. -/
lemma eventually_not_feasible_of_closedBallLocalMin_and_penalty_lt
    (problem : StandardPenaltyProblem n m) (xStar : Point)
    (h : ConstraintPoint → ℝ) [IsStrongDistanceFunction h] (σ r : ℝ)
    (hxStar_feasible : xStar ∈ problem.feasibleSet)
    (h_closedBallLocalMin :
      ∀ x : Point, x ∈ problem.feasibleSet ∩ Metric.closedBall xStar r →
        problem.objective xStar ≤ problem.objective x)
    {z : ℕ → Point}
    (hz_mem_closedBall : ∀ᶠ k in atTop, z k ∈ Metric.closedBall xStar r)
    (hz_penalty_lt :
      ∀ k,
        problem.nonsmoothExactPenalty h σ (z k) <
          problem.nonsmoothExactPenalty h σ xStar) :
    ∀ᶠ k in atTop, z k ∉ problem.feasibleSet := by
  -- Any feasible point in the saved closed ball has objective at least `problem.objective xStar`,
  -- while feasibility also rewrites the penalty value back to the objective. This contradicts the
  -- strict penalty decrease on the bad subsequence.
  filter_upwards [hz_mem_closedBall] with k hkBall hk_feasible
  have hobjective_ge :
      problem.objective xStar ≤ problem.objective (z k) :=
    h_closedBallLocalMin (z k) ⟨hk_feasible, hkBall⟩
  have hpenalty_eq :
      problem.nonsmoothExactPenalty h σ (z k) = problem.objective (z k) :=
    problem.nonsmoothExactPenalty_eq_objective_of_mem_feasibleSet h σ
      (show z k ∈ problem from hk_feasible)
  have hpenaltyStar_eq :
      problem.nonsmoothExactPenalty h σ xStar = problem.objective xStar :=
    problem.nonsmoothExactPenalty_eq_objective_of_mem_feasibleSet h σ
      (show xStar ∈ problem from hxStar_feasible)
  have hobjective_lt :
      problem.objective (z k) < problem.objective xStar := by
    -- Rewrite the strict penalty decrease through feasibility on both endpoints.
    have hraw := hz_penalty_lt k
    rw [hpenalty_eq, hpenaltyStar_eq] at hraw
    exact hraw
  exact (not_lt_of_ge hobjective_ge) hobjective_lt

/-- Helper for Chapter10 Theorem 10.6.7: a feasible local minimizer on `problem.feasibleSet`
admits a concrete closed ball on which the objective is minimized over feasible points. -/
lemma closedBallLocalMinData_of_isLocalMinOn
    (problem : StandardPenaltyProblem n m) (xStar : Point)
    (h_localMin : IsLocalMinOn problem.objective problem.feasibleSet xStar)
    (hxStar_feasible : xStar ∈ problem.feasibleSet) :
    ∃ r > 0,
      ∀ x : Point, x ∈ problem.feasibleSet ∩ Metric.closedBall xStar r →
        problem.objective xStar ≤ problem.objective x := by
  -- Package the local minimum into the chapter's closed-ball bridge for later contradiction.
  rcases
      (isConstrainedLocalMinOn_iff_exists_forall_mem_closedBall
        problem.objective problem.feasibleSet xStar).1
        ⟨hxStar_feasible, h_localMin⟩ with
    ⟨_, r, hr_pos, h_closedBallLocalMin⟩
  exact ⟨r, hr_pos, h_closedBallLocalMin⟩

/-- Helper for Chapter10 Theorem 10.6.7: negating local minimality of the nonsmooth exact
penalty produces a nearby bad sequence whose penalty values stay strictly below the base value,
which is eventually infeasible inside a closed minimizing ball and satisfies the source
Lagrangian-plus-violation upper bound at every index. -/
lemma existsBadPenaltySequence_of_notIsLocalMin
    (problem : StandardPenaltyProblem n m) (xStar : Point) (lamStar : ConstraintPoint)
    (σ δ : ℝ) (h : ConstraintPoint → ℝ) [IsStrongDistanceFunction h]
    (h_localMin : IsLocalMinOn problem.objective problem.feasibleSet xStar)
    (h_multiplier : problem.IsLagrangeMultiplier xStar lamStar)
    (hδ : 0 < δ)
    (h_lower_l1 : ∀ c : ConstraintPoint, δ * ‖c‖₁ ≤ h c)
    (h_sigma : σ * δ > ‖lamStar‖∞)
    (h_not : ¬ IsLocalMin (problem.nonsmoothExactPenalty h σ) xStar) :
    ∃ xSeq : ℕ → Point,
      Tendsto xSeq atTop (nhds xStar) ∧
        (∀ k,
          problem.nonsmoothExactPenalty h σ (xSeq k) <
            problem.nonsmoothExactPenalty h σ xStar) ∧
        (∀ᶠ k in atTop, xSeq k ∉ problem.feasibleSet) ∧
        (∀ k,
          problem.lagrangian (xSeq k) lamStar - problem.lagrangian xStar lamStar +
            (σ * δ - ‖lamStar‖∞) * ‖c⁽-⁾[problem] (xSeq k)‖₁ ≤ 0) := by
  have hxStar_feasible : xStar ∈ problem.feasibleSet := h_multiplier.feasible
  have hσ_nonneg : 0 ≤ σ := by
    have hlinfty_nonneg : 0 ≤ ‖lamStar‖∞ := norm_nonneg _
    nlinarith
  rcases existsCounterexampleSequenceOfNotIsLocalMin h_not with ⟨xSeq, hxSeq⟩
  have hxSeq_bound :
      ∀ k, ‖xSeq k - xStar‖ ≤ 1 / ((k : ℝ) + 1) :=
    fun k ↦ (hxSeq k).1
  have hxSeq_penalty_lt :
      ∀ k,
        problem.nonsmoothExactPenalty h σ (xSeq k) <
          problem.nonsmoothExactPenalty h σ xStar :=
    fun k ↦ (hxSeq k).2
  have hxSeq_norm_tendsto :
      Tendsto (fun k ↦ ‖xSeq k - xStar‖) atTop (nhds (0 : ℝ)) := by
    -- The explicit radius bound forces the bad sequence back to the base point.
    refine squeeze_zero (fun k ↦ norm_nonneg _) hxSeq_bound tendsto_one_div_add_atTop_nhds_zero_nat
  have hxSeq_tendsto : Tendsto xSeq atTop (nhds xStar) := by
    -- Convert norm convergence into pointwise convergence to `xStar`.
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simpa using hxSeq_norm_tendsto
  rcases closedBallLocalMinData_of_isLocalMinOn problem xStar h_localMin hxStar_feasible with
    ⟨r, hr_pos, h_closedBallLocalMin⟩
  have hxSeq_mem_closedBall :
      ∀ᶠ k in atTop, xSeq k ∈ Metric.closedBall xStar r :=
    hxSeq_tendsto (Metric.closedBall_mem_nhds xStar hr_pos)
  have hxSeq_eventually_infeasible :
      ∀ᶠ k in atTop, xSeq k ∉ problem.feasibleSet := by
    -- Once the bad sequence lies in the saved closed minimizing ball, strict penalty decrease
    -- excludes feasibility.
    exact
      eventually_not_feasible_of_closedBallLocalMin_and_penalty_lt
        problem xStar h σ r hxStar_feasible h_closedBallLocalMin
        hxSeq_mem_closedBall hxSeq_penalty_lt
  have hxSeq_upper :
      ∀ k,
        problem.lagrangian (xSeq k) lamStar - problem.lagrangian xStar lamStar +
          (σ * δ - ‖lamStar‖∞) * ‖c⁽-⁾[problem] (xSeq k)‖₁ ≤ 0 := by
    intro k
    -- Rewrite each strict penalty improvement into the Chapter 10 Lagrangian upper bound.
    exact
      penalty_le_at_base_implies_lagrangian_gap_plus_violation_le_zero
        problem xStar lamStar σ δ h h_multiplier hσ_nonneg h_lower_l1
        (le_of_lt (hxSeq_penalty_lt k))
  exact ⟨xSeq, hxSeq_tendsto, hxSeq_penalty_lt, hxSeq_eventually_infeasible, hxSeq_upper⟩

/-- Helper for Chapter10 Theorem 10.6.7: an inequality constraint with positive slack at `xStar`
stays strictly positive along any sequence converging to `xStar`, provided that constraint is
continuous at `xStar`. -/
lemma eventually_pos_of_inactiveConstraint_tendsto
    (problem : StandardPenaltyProblem n m) (xStar : Point) {i : Fin m}
    {z : ℕ → Point}
    (hz_tendsto : Tendsto z atTop (nhds xStar))
    (hi_ineq : problem.eqCount ≤ i.1)
    (hpos : 0 < problem.constraint i xStar)
    (hcont : ContinuousAt (problem.constraint i) xStar) :
    ∀ᶠ k in atTop, 0 < problem.constraint i (z k) := by
  -- Compose continuity with the convergent sequence and keep the positive-slack neighborhood.
  let _ := hi_ineq
  have hcomp :
      Tendsto (fun k ↦ problem.constraint i (z k)) atTop
        (nhds (problem.constraint i xStar)) :=
    hcont.tendsto.comp hz_tendsto
  have hpos_event : ∀ᶠ y in nhds (problem.constraint i xStar), 0 < y :=
    Ioi_mem_nhds hpos
  have := hcomp hpos_event
  simpa using this

/-- Helper for Chapter10 Theorem 10.6.7: every inequality constraint that is inactive at
`xStar` stays strictly positive along a sequence converging to `xStar`, once the finite family of
coordinatewise eventual-positivity statements is packaged into one eventual quantifier. -/
lemma eventuallyInactiveConstraintsStayPositive
    (problem : StandardPenaltyProblem n m) (xStar : Point) (lamStar : ConstraintPoint)
    (h_multiplier : problem.IsLagrangeMultiplier xStar lamStar)
    (h_constraint_contDiff : ∀ i, ContDiffAt ℝ 1 (problem.constraint i) xStar)
    {xSeq : ℕ → Point}
    (hxSeq_tendsto : Tendsto xSeq atTop (nhds xStar)) :
    ∀ᶠ k in atTop, ∀ i : Fin m, i ∉ problem.activeConstraintSet xStar →
      0 < problem.constraint i (xSeq k) := by
  have hxStar_feasible : xStar ∈ problem.feasibleSet := h_multiplier.feasible
  refine Filter.eventually_all.2 ?_
  intro i
  by_cases hi_active : i ∈ problem.activeConstraintSet xStar
  · -- Active indices are irrelevant for this helper, so the implication is vacuous there.
    exact Filter.Eventually.of_forall fun _ hi_not ↦ False.elim (hi_not hi_active)
  · have hi_ineq : problem.eqCount ≤ i.1 := by
      by_contra hi_ineq
      have hi_eq : i.1 < problem.eqCount := Nat.lt_of_not_ge hi_ineq
      exact hi_active ((problem.mem_activeConstraintSet_iff xStar i).2 (Or.inl hi_eq))
    have hconstraint_nonneg : 0 ≤ problem.constraint i xStar :=
      (problem.mem_feasibleSet_iff xStar).1 hxStar_feasible |>.2 i hi_ineq
    have hconstraint_ne_zero : problem.constraint i xStar ≠ 0 := by
      intro hzero
      exact hi_active ((problem.mem_activeConstraintSet_iff xStar i).2 (Or.inr ⟨hi_ineq, hzero⟩))
    have hconstraint_pos : 0 < problem.constraint i xStar := by
      exact lt_of_le_of_ne hconstraint_nonneg (Ne.symm hconstraint_ne_zero)
    have h_event :
        ∀ᶠ k in atTop, 0 < problem.constraint i (xSeq k) :=
      eventually_pos_of_inactiveConstraint_tendsto
        problem xStar hxSeq_tendsto hi_ineq hconstraint_pos
        (h_constraint_contDiff i).continuousAt
    -- Reinsert the inactive-index premise so the final statement matches the restoration API.
    exact h_event.mono fun _ hk _ ↦ hk

/-- Helper for Chapter10 Theorem 10.6.7: at a Chapter 10 Lagrange multiplier point, the
Lagrangian value at `xStar` collapses to the objective value because every equality constraint
vanishes and every inequality contribution is killed by complementary slackness. -/
lemma lagrangian_eq_objective_at_multiplier_point
    (problem : StandardPenaltyProblem n m) (xStar : Point) (lamStar : ConstraintPoint)
    (h_multiplier : problem.IsLagrangeMultiplier xStar lamStar) :
    problem.lagrangian xStar lamStar = problem.objective xStar := by
  -- Expand the finite-sum Lagrangian and show each constraint term vanishes at the KKT point.
  rw [problem.lagrangian_eq]
  have hxStar_feasible :
      (∀ i : Fin m, i.1 < problem.eqCount → problem.constraint i xStar = 0) ∧
        ∀ i : Fin m, problem.eqCount ≤ i.1 → 0 ≤ problem.constraint i xStar :=
    (problem.mem_feasibleSet_iff xStar).1 h_multiplier.feasible
  have hsum_zero : ∑ i : Fin m, lamStar i * problem.constraint i xStar = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    by_cases hi : i.1 < problem.eqCount
    · simp [hxStar_feasible.1 i hi]
    · have hige : problem.eqCount ≤ i.1 := Nat.le_of_not_lt hi
      simpa using h_multiplier.complementarySlackness i hige
  linarith

/-- Helper for Chapter10 Theorem 10.6.7: the source clipped active target keeps equality
coordinates at `0` and clips active inequality coordinates to `max (cᵢ(x)) 0`. -/
def activeConstraintTarget
    (problem : StandardPenaltyProblem n m) (xStar x : Point) :
    {i // i ∈ problem.activeConstraintSet xStar} → ℝ :=
  fun j ↦ if j.1.1 < problem.eqCount then 0 else max (problem.constraint j.1 x) 0

/-- Helper for Chapter10 Theorem 10.6.7: the multiplier data already makes the source objective
differentiable at `xStar`, because the Lagrangian is differentiable there and the finite
constraint correction is `C¹`. -/
lemma objectiveDifferentiableAt_of_isLagrangeMultiplier
    (problem : StandardPenaltyProblem n m) (xStar : Point) (lamStar : ConstraintPoint)
    (h_multiplier : problem.IsLagrangeMultiplier xStar lamStar)
    (h_constraint_contDiff : ∀ i, ContDiffAt ℝ 1 (problem.constraint i) xStar) :
    DifferentiableAt ℝ problem.objective xStar := by
  have hconstraint_sum :
      DifferentiableAt ℝ
        (fun x : Point ↦ ∑ i : Fin m, lamStar i * problem.constraint i x) xStar := by
    -- The finite multiplier-weighted constraint sum is differentiable coordinatewise.
    simpa using
      (DifferentiableAt.fun_sum fun i (_ : i ∈ (Finset.univ : Finset (Fin m))) ↦
        ((h_constraint_contDiff i).differentiableAt (by norm_num)).const_mul (lamStar i))
  have hobjective_eq :
      problem.objective =
        (fun x : Point ↦
          problem.lagrangian x lamStar + ∑ i : Fin m, lamStar i * problem.constraint i x) := by
    funext x
    -- Expand the Lagrangian once and cancel the finite constraint correction.
    rw [problem.lagrangian_eq]
    ring
  -- Rewrite the objective through the differentiable Lagrangian plus the differentiable
  -- constraint correction.
  rw [hobjective_eq]
  exact h_multiplier.lagrangianDifferentiableAt.add (by simpa using hconstraint_sum)

/-- Helper for Chapter10 Theorem 10.6.7: every inactive inequality stays strictly positive on a
small closed ball around the feasible multiplier point `xStar`. -/
lemma inactiveConstraints_pos_on_smallBall
    (problem : StandardPenaltyProblem n m) (xStar : Point) (lamStar : ConstraintPoint)
    (h_multiplier : problem.IsLagrangeMultiplier xStar lamStar)
    (h_constraint_contDiff : ∀ i, ContDiffAt ℝ 1 (problem.constraint i) xStar) :
    ∃ ρ > 0, ∀ ⦃x : Point⦄, x ∈ Metric.closedBall xStar ρ →
      ∀ ⦃i : Fin m⦄, i ∉ problem.activeConstraintSet xStar →
        0 < problem.constraint i x := by
  classical
  have hxStar_feasible : xStar ∈ problem.feasibleSet := h_multiplier.feasible
  have h_radius :
      ∀ i : Fin m, i ∉ problem.activeConstraintSet xStar →
        ∃ ρi > 0, ∀ ⦃x : Point⦄, x ∈ Metric.closedBall xStar ρi →
          0 < problem.constraint i x := by
    intro i hi_not_active
    have hi_ineq : problem.eqCount ≤ i.1 := by
      by_contra hi_ineq
      have hi_eq : i.1 < problem.eqCount := Nat.lt_of_not_ge hi_ineq
      exact hi_not_active ((problem.mem_activeConstraintSet_iff xStar i).2 (Or.inl hi_eq))
    have hconstraint_nonneg : 0 ≤ problem.constraint i xStar :=
      (problem.mem_feasibleSet_iff xStar).1 hxStar_feasible |>.2 i hi_ineq
    have hconstraint_ne_zero : problem.constraint i xStar ≠ 0 := by
      intro hzero
      exact
        hi_not_active ((problem.mem_activeConstraintSet_iff xStar i).2 (Or.inr ⟨hi_ineq, hzero⟩))
    have hconstraint_pos : 0 < problem.constraint i xStar := by
      exact lt_of_le_of_ne hconstraint_nonneg (Ne.symm hconstraint_ne_zero)
    have hcont : ContinuousAt (problem.constraint i) xStar := (h_constraint_contDiff i).continuousAt
    have hpos_event :
        ∀ᶠ x in nhds xStar, 0 < problem.constraint i x :=
      hcont (Ioi_mem_nhds hconstraint_pos)
    rcases Metric.mem_nhds_iff.mp hpos_event with ⟨ρi, hρi_pos, hρi_ball⟩
    refine ⟨ρi / 2, by positivity, ?_⟩
    intro x hx
    have hxdist : dist x xStar ≤ ρi / 2 := Metric.mem_closedBall.1 hx
    have hxball : x ∈ Metric.ball xStar ρi := by
      refine Metric.mem_ball.2 ?_
      linarith
    exact hρi_ball hxball
  let radius : Fin m → ℝ := fun i ↦
    if h : i ∉ problem.activeConstraintSet xStar then
      Classical.choose (h_radius i h)
    else
      1
  have hradius_pos : ∀ i : Fin m, 0 < radius i := by
    intro i
    by_cases hi : i ∉ problem.activeConstraintSet xStar
    · simpa [radius, hi] using (Classical.choose_spec (h_radius i hi)).1
    · have hradius_eq : radius i = 1 := by
        simp [radius, hi]
      rw [hradius_eq]
      norm_num
  have hradius_mem :
      ∀ {i : Fin m}, i ∉ problem.activeConstraintSet xStar →
        ∀ {x : Point}, x ∈ Metric.closedBall xStar (radius i) →
          0 < problem.constraint i x := by
    intro i hi_not_active x hx
    have hx' : x ∈ Metric.closedBall xStar (Classical.choose (h_radius i hi_not_active)) := by
      simpa [radius, hi_not_active] using hx
    exact (Classical.choose_spec (h_radius i hi_not_active)).2 hx'
  let inactive : Finset (Fin m) :=
    Finset.univ.filter fun i ↦ i ∉ problem.activeConstraintSet xStar
  let radii : Finset ℝ := insert 1 (inactive.image radius)
  let ρ : ℝ := radii.min' (by simp [radii])
  have hρ_pos : 0 < ρ := by
    rw [show ρ = radii.min' (by simp [radii]) by rfl, Finset.lt_min'_iff]
    intro y hy
    rcases Finset.mem_insert.1 hy with rfl | hy
    · norm_num
    · rcases Finset.mem_image.1 hy with ⟨i, hi_mem, rfl⟩
      exact hradius_pos i
  refine ⟨ρ, hρ_pos, ?_⟩
  intro x hx i hi_not_active
  have hi_mem : i ∈ inactive := by
    exact Finset.mem_filter.2 ⟨Finset.mem_univ i, hi_not_active⟩
  have hρ_le : ρ ≤ radius i := by
    exact Finset.min'_le radii (radius i) <|
      Finset.mem_insert.2 <| Or.inr <| Finset.mem_image.2 ⟨i, hi_mem, rfl⟩
  exact hradius_mem hi_not_active (Metric.mem_closedBall.2 (le_trans hx hρ_le))

/-- Helper for Chapter10 Theorem 10.6.7: the active-constraint coordinate map is strictly
differentiable at `xStar` once each source constraint is `C¹` there. -/
lemma activeConstraintMap_hasStrictFDerivAt
    (problem : StandardPenaltyProblem n m) (xStar : Point)
    (h_constraint_contDiff : ∀ i, ContDiffAt ℝ 1 (problem.constraint i) xStar) :
    HasStrictFDerivAt
      (fun x : Point ↦
        fun j : {i // i ∈ problem.activeConstraintSet xStar} ↦ problem.constraint j.1 x)
      (ContinuousLinearMap.pi fun j ↦ fderiv ℝ (problem.constraint j.1) xStar)
      xStar := by
  -- The active map is a finite coordinate family, so strict differentiability is coordinatewise.
  refine (hasStrictFDerivAt_pi.2 ?_)
  intro j
  simpa using (h_constraint_contDiff j.1).hasStrictFDerivAt

/-- Helper for Theorem 10 6 7: the active-constraint subtype is finite because it sits inside
`Fin m`. -/
noncomputable instance activeConstraintSetFintype
    (problem : StandardPenaltyProblem n m) (xStar : Point) :
    Fintype {i // i ∈ problem.activeConstraintSet xStar} :=
  Fintype.ofFinite _

/-- Helper for Theorem 10 6 7: the active-set predicate is classically decidable on `Fin m`. -/
noncomputable instance activeConstraintSetDecidablePred
    (problem : StandardPenaltyProblem n m) (xStar : Point) :
    DecidablePred (fun i : Fin m ↦ i ∈ problem.activeConstraintSet xStar) :=
  Classical.decPred _

/-- Helper for Chapter10 Theorem 10.6.7: every active constraint vanishes at the multiplier
point `xStar`. -/
lemma activeConstraintMap_eq_zero_at_multiplier_point
    (problem : StandardPenaltyProblem n m) (xStar : Point) (lamStar : ConstraintPoint)
    (h_multiplier : problem.IsLagrangeMultiplier xStar lamStar) :
    ∀ j : {i // i ∈ problem.activeConstraintSet xStar}, problem.constraint j.1 xStar = 0 := by
  intro j
  rcases (problem.mem_activeConstraintSet_iff xStar j.1).1 j.2 with hj_eq | ⟨_, hj_zero⟩
  · -- Equality constraints are feasible equalities at the KKT point.
    exact (problem.mem_feasibleSet_iff xStar).1 h_multiplier.feasible |>.1 j.1 hj_eq
  · -- Active inequalities vanish by definition of the active set.
    exact hj_zero

/-- Helper for Chapter10 Theorem 10.6.7: an inequality multiplier outside the active set must
vanish, because the corresponding constraint is strictly positive at `xStar`. -/
lemma inactiveMultiplier_eq_zero_of_not_active
    (problem : StandardPenaltyProblem n m) (xStar : Point) (lamStar : ConstraintPoint)
    (h_multiplier : problem.IsLagrangeMultiplier xStar lamStar)
    {i : Fin m} (hi_inactive : i ∉ problem.activeConstraintSet xStar) :
    lamStar i = 0 := by
  have hi_ineq : problem.eqCount ≤ i.1 := by
    by_contra hi_ineq
    have hi_eq : i.1 < problem.eqCount := Nat.lt_of_not_ge hi_ineq
    exact hi_inactive ((problem.mem_activeConstraintSet_iff xStar i).2 (Or.inl hi_eq))
  have hconstraint_nonneg : 0 ≤ problem.constraint i xStar :=
    (problem.mem_feasibleSet_iff xStar).1 h_multiplier.feasible |>.2 i hi_ineq
  have hconstraint_ne_zero : problem.constraint i xStar ≠ 0 := by
    intro hzero
    exact hi_inactive ((problem.mem_activeConstraintSet_iff xStar i).2 (Or.inr ⟨hi_ineq, hzero⟩))
  have hconstraint_pos : 0 < problem.constraint i xStar := by
    exact lt_of_le_of_ne hconstraint_nonneg (Ne.symm hconstraint_ne_zero)
  -- Complementary slackness plus positive slack forces the multiplier to vanish.
  exact
    (mul_eq_zero.mp (h_multiplier.complementarySlackness i hi_ineq)).resolve_right
      hconstraint_pos.ne'

/-- Helper for Chapter10 Theorem 10.6.7: clipping one source constraint coordinate to the
nearest feasible value changes it by exactly the negative source violation coordinate. -/
lemma clippedConstraintTarget_sub_eq_neg_constraintViolation
    (problem : StandardPenaltyProblem n m) (x : Point) (i : Fin m) :
    (if i.1 < problem.eqCount then 0 else max (problem.constraint i x) 0) -
        problem.constraint i x =
      -((c⁽-⁾[problem] x) i) := by
  by_cases hi : i.1 < problem.eqCount
  · -- Equality coordinates are clipped to `0`, matching the equality-block violation formula.
    simp [StandardPenaltyProblem.constraintViolation, PiLp.toLp_apply, hi]
  · by_cases hci : problem.constraint i x ≤ 0
    · -- Negative inequality coordinates are lifted to `0`, which subtracts `min cᵢ(x) 0`.
      simp [StandardPenaltyProblem.constraintViolation, PiLp.toLp_apply, hi, hci]
    · have hci_nonneg : 0 ≤ problem.constraint i x := le_of_not_ge hci
      -- Nonnegative inequality coordinates are unchanged, so both sides are `0`.
      simp [StandardPenaltyProblem.constraintViolation, PiLp.toLp_apply, hi, hci_nonneg]

/-- Helper for Chapter10 Theorem 10.6.7: the active clipped-target correction is bounded by the
full `ℓ₁` norm of the source violation vector. -/
lemma activeConstraintTarget_sum_abs_sub_le_constraintViolation_l1
    (problem : StandardPenaltyProblem n m) (xStar x : Point) :
    let activeSet : Finset (Fin m) := by
      classical
      exact Finset.univ.filter (fun i : Fin m ↦ i ∈ problem.activeConstraintSet xStar)
    Finset.sum activeSet
        (fun i ↦
          |(if i.1 < problem.eqCount then 0 else max (problem.constraint i x) 0) -
              problem.constraint i x|) ≤
      ‖c⁽-⁾[problem] x‖₁ := by
  classical
  change
    Finset.sum (Finset.univ.filter (fun i : Fin m ↦ i ∈ problem.activeConstraintSet xStar))
        (fun i ↦
          |(if i.1 < problem.eqCount then 0 else max (problem.constraint i x) 0) -
              problem.constraint i x|) ≤
      ‖c⁽-⁾[problem] x‖₁
  have hrewrite :
      Finset.sum (Finset.univ.filter (fun i : Fin m ↦ i ∈ problem.activeConstraintSet xStar))
          (fun i ↦
            |(if i.1 < problem.eqCount then 0 else max (problem.constraint i x) 0) -
                problem.constraint i x|) =
        Finset.sum (Finset.univ.filter (fun i : Fin m ↦ i ∈ problem.activeConstraintSet xStar))
          (fun i ↦ |(c⁽-⁾[problem] x) i|) := by
    refine Finset.sum_congr rfl ?_
    intro i hi
    rw [clippedConstraintTarget_sub_eq_neg_constraintViolation problem x i, abs_neg]
  rw [hrewrite]
  have hsubset :
      Finset.univ.filter (fun i : Fin m ↦ i ∈ problem.activeConstraintSet xStar) ⊆
        (Finset.univ : Finset (Fin m)) :=
    by
      intro i hi
      simp
  calc
    Finset.sum (Finset.univ.filter (fun i : Fin m ↦ i ∈ problem.activeConstraintSet xStar))
        (fun i ↦ |(c⁽-⁾[problem] x) i|) ≤
      Finset.sum Finset.univ (fun i : Fin m ↦ |(c⁽-⁾[problem] x) i|) := by
        exact
          Finset.sum_le_sum_of_subset_of_nonneg hsubset
            (fun i _ _ ↦ abs_nonneg ((c⁽-⁾[problem] x) i))
    _ = ‖c⁽-⁾[problem] x‖₁ := by
      rw [← EuclideanSpace.l1Norm_eq, EuclideanSpace.l1Norm_eq_sum_abs]

/-- Helper for Chapter10 Theorem 10.6.7: the gradient of an active source constraint on the
Chapter 10 carrier is definitionally the transported Chapter 8 Euclidean gradient used in LICQ. -/
lemma activeConstraintGradient_eq_euclideanGradient
    (problem : StandardPenaltyProblem n m) (xStar : Point)
    (j : {i // i ∈ problem.activeConstraintSet xStar}) :
    gradient (fun x : Point ↦ problem.constraint j.1 x) xStar =
      gradient (problem.toConstrainedOptimizationProblem.euclideanConstraint j.1)
        (WithLp.toLp 2 xStar) := by
  rfl

/-- Helper for Chapter10 Theorem 10.6.7: after rewriting the Chapter 8 gradient surface back to
the Chapter 10 carrier, LICQ gives a linearly independent family of active source gradients. -/
lemma activeConstraintGradient_linearIndependent_of_licq
    (problem : StandardPenaltyProblem n m) (xStar : Point)
    (h_licq : problem.LicqAt xStar) :
    LinearIndependent ℝ
      (fun j : {i // i ∈ problem.activeConstraintSet xStar} ↦
        gradient (fun x : Point ↦ problem.constraint j.1 x) xStar) := by
  -- LICQ already packages linear independence on the active subtype; only the transported
  -- gradient spelling needs normalization.
  simpa [LinearIndepOn, activeConstraintGradient_eq_euclideanGradient] using h_licq.linearIndepOn

/-- Helper for Chapter10 Theorem 10.6.7: LICQ makes the raw active derivative onto, so the active
coordinate map admits a continuous linear right inverse on the Chapter 10 carrier. -/
lemma activeConstraintDerivative_hasRightInverse_of_licq
    (problem : StandardPenaltyProblem n m) (xStar : Point)
    (h_licq : problem.LicqAt xStar) :
    ∃ rightInverse :
        ({i // i ∈ problem.activeConstraintSet xStar} → ℝ) →L[ℝ] Point,
      (ContinuousLinearMap.pi fun j ↦ fderiv ℝ (problem.constraint j.1) xStar).comp
          rightInverse =
        ContinuousLinearMap.id ℝ ({i // i ∈ problem.activeConstraintSet xStar} → ℝ) := by
  classical
  let activeGrad :
      {i // i ∈ problem.activeConstraintSet xStar} → Point :=
    fun j ↦ gradient (fun x : Point ↦ problem.constraint j.1 x) xStar
  have hactive_grad_linearIndependent :
      LinearIndependent ℝ activeGrad := by
    -- Reuse the normalized Chapter 10 LICQ gradient family as the basis data for the active span.
    simpa [activeGrad] using
      activeConstraintGradient_linearIndependent_of_licq problem xStar h_licq
  let activeSpan : Submodule ℝ Point := Submodule.span ℝ (Set.range activeGrad)
  let activeBasis :
      Module.Basis {i // i ∈ problem.activeConstraintSet xStar} ℝ activeSpan :=
    Module.Basis.span hactive_grad_linearIndependent
  let dualActiveBasis :
      {i // i ∈ problem.activeConstraintSet xStar} → activeSpan :=
    fun i ↦
      (InnerProductSpace.toDual ℝ activeSpan).symm
        ((activeBasis.dualBasis i).toContinuousLinearMap)
  let rightInverseLin :
      ({i // i ∈ problem.activeConstraintSet xStar} → ℝ) →ₗ[ℝ] Point :=
    (Submodule.subtype activeSpan).comp (Fintype.linearCombination ℝ dualActiveBasis)
  let rightInverse :
      ({i // i ∈ problem.activeConstraintSet xStar} → ℝ) →L[ℝ] Point :=
    ⟨rightInverseLin, rightInverseLin.continuous_of_finiteDimensional⟩
  have hdual_coordinate :
      ∀ i j : {i // i ∈ problem.activeConstraintSet xStar},
        fderiv ℝ (problem.constraint j.1) xStar (dualActiveBasis i : Point) =
          if j = i then 1 else 0 := by
    intro i j
    -- Route correction: express the derivative through the active gradient, then use the
    -- Fréchet-Riesz representative of the dual basis on the active span.
    calc
      fderiv ℝ (problem.constraint j.1) xStar (dualActiveBasis i : Point) =
          inner ℝ (activeGrad j) (dualActiveBasis i : Point) := by
            symm
            change
              inner ℝ (gradient (fun x : Point ↦ problem.constraint j.1 x) xStar)
                  (dualActiveBasis i : Point) =
                fderiv ℝ (fun x : Point ↦ problem.constraint j.1 x) xStar
                  (dualActiveBasis i : Point)
            exact
              (inner_gradient_left :
                inner ℝ (gradient (fun x : Point ↦ problem.constraint j.1 x) xStar)
                  (dualActiveBasis i : Point) =
                  fderiv ℝ (fun x : Point ↦ problem.constraint j.1 x) xStar
                    (dualActiveBasis i : Point))
      _ = inner ℝ (dualActiveBasis i : Point) (activeGrad j) := by
            rw [real_inner_comm]
      _ = inner ℝ (dualActiveBasis i) (activeBasis j) := by
            change
              inner ℝ (dualActiveBasis i : Point) (activeGrad j) =
                inner ℝ (dualActiveBasis i : Point) ((activeBasis j : activeSpan) : Point)
            rw [show ((activeBasis j : activeSpan) : Point) = activeGrad j by
              change (((Module.Basis.span hactive_grad_linearIndependent) j : activeSpan) : Point) =
                  activeGrad j
              simp]
      _ = ((activeBasis.dualBasis i).toContinuousLinearMap) (activeBasis j) := by
            change
              inner ℝ
                  ((InnerProductSpace.toDual ℝ activeSpan).symm
                    ((activeBasis.dualBasis i).toContinuousLinearMap))
                  (activeBasis j) =
                ((activeBasis.dualBasis i).toContinuousLinearMap) (activeBasis j)
            exact
              (InnerProductSpace.toDual_symm_apply :
                inner ℝ
                    ((InnerProductSpace.toDual ℝ activeSpan).symm
                      ((activeBasis.dualBasis i).toContinuousLinearMap))
                    (activeBasis j) =
                  ((activeBasis.dualBasis i).toContinuousLinearMap) (activeBasis j))
      _ = if j = i then 1 else 0 := by
            simpa using activeBasis.dualBasis_apply_self i j
  refine ⟨rightInverse, ?_⟩
  ext delta j
  -- Evaluate the composition coordinatewise and collapse the dual-basis expansion to the `j`th
  -- active coordinate.
  change
    fderiv ℝ (problem.constraint j.1) xStar (rightInverseLin delta) = delta j
  rw [show rightInverseLin delta = ∑ i, delta i • (dualActiveBasis i : Point) by
    simp [rightInverseLin, Fintype.linearCombination_apply]]
  rw [map_sum]
  simp_rw [map_smul, hdual_coordinate, smul_eq_mul, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    simp [hij.symm]
  · intro hj
    exact False.elim (hj (Finset.mem_univ j))

/-- Helper for Chapter10 Theorem 10.6.7: applying the LICQ right inverse to an active target
recovers each active derivative coordinate exactly. -/
lemma activeConstraintDerivative_rightInverse_apply
    (problem : StandardPenaltyProblem n m) (xStar : Point)
    (rightInverse :
      ({i // i ∈ problem.activeConstraintSet xStar} → ℝ) →L[ℝ] Point)
    (hRightInverse :
      (ContinuousLinearMap.pi fun j ↦ fderiv ℝ (problem.constraint j.1) xStar).comp
          rightInverse =
        ContinuousLinearMap.id ℝ ({i // i ∈ problem.activeConstraintSet xStar} → ℝ)) :
    ∀ u : ({i // i ∈ problem.activeConstraintSet xStar} → ℝ),
      ∀ j : {i // i ∈ problem.activeConstraintSet xStar},
        fderiv ℝ (problem.constraint j.1) xStar (rightInverse u) = u j := by
  intro u j
  -- Evaluate the saved right-inverse identity at `u` and then read off the `j`th coordinate.
  have hApply :
      ((ContinuousLinearMap.pi fun j ↦ fderiv ℝ (problem.constraint j.1) xStar).comp
          rightInverse) u j =
        (ContinuousLinearMap.id ℝ ({i // i ∈ problem.activeConstraintSet xStar} → ℝ)) u j := by
    exact congrArg (fun T : ({i // i ∈ problem.activeConstraintSet xStar} → ℝ) →L[ℝ]
        ({i // i ∈ problem.activeConstraintSet xStar} → ℝ) ↦ T u j) hRightInverse
  simpa [ContinuousLinearMap.pi_apply] using hApply

/-- Helper for Chapter10 Theorem 10.6.7: LICQ makes the active derivative surjective, so the
local-onto theorem can use a nonlinear right inverse for the raw active map derivative. -/
lemma activeConstraintDerivative_range_eq_top_of_licq
    (problem : StandardPenaltyProblem n m) (xStar : Point)
    (h_licq : problem.LicqAt xStar) :
    (ContinuousLinearMap.pi
      fun j : {i // i ∈ problem.activeConstraintSet xStar} ↦
        fderiv ℝ (problem.constraint j.1) xStar).range = ⊤ := by
  rcases
      activeConstraintDerivative_hasRightInverse_of_licq problem xStar h_licq with
    ⟨rightInverse, hRightInverse⟩
  refine LinearMap.range_eq_top.2 ?_
  intro u
  refine ⟨rightInverse u, ?_⟩
  -- Compare the active derivative image with `u` coordinatewise through the saved right inverse.
  ext j
  exact
    activeConstraintDerivative_rightInverse_apply
      problem xStar rightInverse hRightInverse u j

/-- Helper for Chapter10 Theorem 10.6.7: the active derivative composed with the LICQ right
inverse is an invertible map, so the eventual prod-domain IFT step only needs to build the
correction residual around this already-normalized linear algebra package. -/
lemma activeConstraintDerivative_isInvertible_of_rightInverse
    (problem : StandardPenaltyProblem n m) (xStar : Point)
    (rightInverse :
      ({i // i ∈ problem.activeConstraintSet xStar} → ℝ) →L[ℝ] Point)
    (hRightInverse :
      (ContinuousLinearMap.pi fun j : {i // i ∈ problem.activeConstraintSet xStar} ↦
          fderiv ℝ (problem.constraint j.1) xStar).comp
          rightInverse =
        ContinuousLinearMap.id ℝ ({i // i ∈ problem.activeConstraintSet xStar} → ℝ)) :
    ((ContinuousLinearMap.pi fun j : {i // i ∈ problem.activeConstraintSet xStar} ↦
        fderiv ℝ (problem.constraint j.1) xStar).comp
        rightInverse).IsInvertible := by
  -- Rewrite the composed derivative to the identity and use the canonical equivalence witness.
  rw [hRightInverse]
  simpa using
    (ContinuousLinearMap.isInvertible_equiv :
      ((ContinuousLinearEquiv.refl ℝ ({i // i ∈ problem.activeConstraintSet xStar} → ℝ)) :
        ({i // i ∈ problem.activeConstraintSet xStar} → ℝ) →L[ℝ]
          ({i // i ∈ problem.activeConstraintSet xStar} → ℝ)).IsInvertible)

/-- Helper for Chapter10 Theorem 10.6.7: the LICQ split chart that records the active
constraint coordinates together with the kernel projection of the active derivative. -/
def restorationCoordMap
    (problem : StandardPenaltyProblem n m) (xStar : Point)
    (rightInverse :
      ({i // i ∈ problem.activeConstraintSet xStar} → ℝ) →L[ℝ] Point)
    (hRightInverse :
      (ContinuousLinearMap.pi fun j : {i // i ∈ problem.activeConstraintSet xStar} ↦
          fderiv ℝ (problem.constraint j.1) xStar).comp
          rightInverse =
        ContinuousLinearMap.id ℝ ({i // i ∈ problem.activeConstraintSet xStar} → ℝ)) :
    Point →
      ({i // i ∈ problem.activeConstraintSet xStar} → ℝ) ×
        (ContinuousLinearMap.pi
          fun j : {i // i ∈ problem.activeConstraintSet xStar} ↦
            fderiv ℝ (problem.constraint j.1) xStar).ker :=
  fun x ↦
    (fun j : {i // i ∈ problem.activeConstraintSet xStar} ↦ problem.constraint j.1 x,
      (ContinuousLinearMap.pi
        fun j : {i // i ∈ problem.activeConstraintSet xStar} ↦
          fderiv ℝ (problem.constraint j.1) xStar).projKerOfRightInverse
          rightInverse
          (by
            intro u
            ext j
            exact
              activeConstraintDerivative_rightInverse_apply
                problem xStar rightInverse hRightInverse u j)
          x)

/-- Helper for Chapter10 Theorem 10.6.7: the saved linear right-inverse identity can be used in
the form expected by `ContinuousLinearEquiv.equivOfRightInverse`. -/
lemma activeConstraintDerivative_rightInverse
    (problem : StandardPenaltyProblem n m) (xStar : Point)
    (rightInverse :
      ({i // i ∈ problem.activeConstraintSet xStar} → ℝ) →L[ℝ] Point)
    (hRightInverse :
      (ContinuousLinearMap.pi fun j : {i // i ∈ problem.activeConstraintSet xStar} ↦
          fderiv ℝ (problem.constraint j.1) xStar).comp
          rightInverse =
        ContinuousLinearMap.id ℝ ({i // i ∈ problem.activeConstraintSet xStar} → ℝ)) :
    Function.RightInverse rightInverse
      (ContinuousLinearMap.pi fun j : {i // i ∈ problem.activeConstraintSet xStar} ↦
        fderiv ℝ (problem.constraint j.1) xStar) := by
  intro u
  -- Read the saved coordinatewise identity as an equality of active-coordinate vectors.
  ext j
  exact
    activeConstraintDerivative_rightInverse_apply
      problem xStar rightInverse hRightInverse u j

/-- Helper for Chapter10 Theorem 10.6.7: the LICQ restoration chart is strictly differentiable at
`xStar`, with derivative given by the canonical splitting equivalence built from the active
derivative and its right inverse. -/
lemma restorationCoordMap_hasStrictFDerivAt
    (problem : StandardPenaltyProblem n m) (xStar : Point)
    (h_constraint_contDiff : ∀ i, ContDiffAt ℝ 1 (problem.constraint i) xStar)
    (rightInverse :
      ({i // i ∈ problem.activeConstraintSet xStar} → ℝ) →L[ℝ] Point)
    (hRightInverse :
      (ContinuousLinearMap.pi fun j : {i // i ∈ problem.activeConstraintSet xStar} ↦
          fderiv ℝ (problem.constraint j.1) xStar).comp
          rightInverse =
        ContinuousLinearMap.id ℝ ({i // i ∈ problem.activeConstraintSet xStar} → ℝ)) :
    let activeDeriv :
        Point →L[ℝ] ({i // i ∈ problem.activeConstraintSet xStar} → ℝ) :=
      ContinuousLinearMap.pi fun j : {i // i ∈ problem.activeConstraintSet xStar} ↦
        fderiv ℝ (problem.constraint j.1) xStar
    let splitEquiv :
        Point ≃L[ℝ]
          (({i // i ∈ problem.activeConstraintSet xStar} → ℝ) × activeDeriv.ker) :=
      ContinuousLinearEquiv.equivOfRightInverse activeDeriv rightInverse
        (activeConstraintDerivative_rightInverse problem xStar rightInverse hRightInverse)
    HasStrictFDerivAt
      (restorationCoordMap problem xStar rightInverse hRightInverse)
      (splitEquiv : Point →L[ℝ]
        (({i // i ∈ problem.activeConstraintSet xStar} → ℝ) × activeDeriv.ker))
      xStar := by
  let activeDeriv :
      Point →L[ℝ] ({i // i ∈ problem.activeConstraintSet xStar} → ℝ) :=
    ContinuousLinearMap.pi fun j : {i // i ∈ problem.activeConstraintSet xStar} ↦
      fderiv ℝ (problem.constraint j.1) xStar
  let activeMap : Point → ({i // i ∈ problem.activeConstraintSet xStar} → ℝ) :=
    fun x j ↦ problem.constraint j.1 x
  let coordMap :
      Point → (({i // i ∈ problem.activeConstraintSet xStar} → ℝ) × activeDeriv.ker) :=
    restorationCoordMap problem xStar rightInverse hRightInverse
  have hactiveMap :
      HasStrictFDerivAt
        activeMap
        activeDeriv
        xStar := by
    -- The active-coordinate block is strictly differentiable coordinatewise.
    simpa [activeMap, activeDeriv] using
      activeConstraintMap_hasStrictFDerivAt problem xStar h_constraint_contDiff
  have hkernelProj :
      HasStrictFDerivAt
        (fun x : Point ↦
          activeDeriv.projKerOfRightInverse
            rightInverse
            (activeConstraintDerivative_rightInverse
              problem xStar rightInverse hRightInverse) x)
        (activeDeriv.projKerOfRightInverse
          rightInverse
          (activeConstraintDerivative_rightInverse
            problem xStar rightInverse hRightInverse))
        xStar := by
    -- The kernel-projection block is linear, so its strict derivative is itself.
    exact
      (activeDeriv.projKerOfRightInverse
        rightInverse
        (activeConstraintDerivative_rightInverse
          problem xStar rightInverse hRightInverse)).hasStrictFDerivAt
  have hprod :
      HasStrictFDerivAt
        (fun x : Point ↦
          (activeMap x,
            activeDeriv.projKerOfRightInverse
              rightInverse
              (activeConstraintDerivative_rightInverse
                problem xStar rightInverse hRightInverse) x))
        (activeDeriv.prod
          (activeDeriv.projKerOfRightInverse
            rightInverse
            (activeConstraintDerivative_rightInverse
              problem xStar rightInverse hRightInverse)))
        xStar := by
    exact hactiveMap.prodMk hkernelProj
  have hcoordMap_eq :
      coordMap =
        fun x : Point ↦
          (activeMap x,
            activeDeriv.projKerOfRightInverse
              rightInverse
              (activeConstraintDerivative_rightInverse
                problem xStar rightInverse hRightInverse) x) := by
    funext x
    refine Prod.ext rfl ?_
    apply Subtype.ext
    rfl
  -- The full restoration chart is the product of the active block and the kernel projection.
  change HasStrictFDerivAt coordMap
      (activeDeriv.prod
        (activeDeriv.projKerOfRightInverse
          rightInverse
          (activeConstraintDerivative_rightInverse
            problem xStar rightInverse hRightInverse)))
      xStar
  rw [hcoordMap_eq]
  exact hprod

/-- Helper for Chapter10 Theorem 10.6.7: each active clipped-target correction coordinate is
bounded by the full `ℓ₁` norm of the source violation vector. -/
lemma activeConstraintTarget_coordinate_sub_le_constraintViolation_l1
    (problem : StandardPenaltyProblem n m) (xStar x : Point) :
    ∀ j : {i // i ∈ problem.activeConstraintSet xStar},
      |activeConstraintTarget problem xStar x j - problem.constraint j.1 x| ≤
        ‖c⁽-⁾[problem] x‖₁ := by
  classical
  let activeSet : Finset (Fin m) :=
    Finset.univ.filter fun i : Fin m ↦ i ∈ problem.activeConstraintSet xStar
  have hsum_bound :
      Finset.sum activeSet
          (fun i ↦
            |(if i.1 < problem.eqCount then 0 else max (problem.constraint i x) 0) -
                problem.constraint i x|) ≤
        ‖c⁽-⁾[problem] x‖₁ :=
    activeConstraintTarget_sum_abs_sub_le_constraintViolation_l1 problem xStar x
  intro j
  have hj_mem : j.1 ∈ activeSet := by
    exact Finset.mem_filter.2 ⟨Finset.mem_univ j.1, j.2⟩
  have hcoord_le_sum :
      |activeConstraintTarget problem xStar x j - problem.constraint j.1 x| ≤
        Finset.sum activeSet
        (fun i ↦
          |(if i.1 < problem.eqCount then 0 else max (problem.constraint i x) 0) -
              problem.constraint i x|) := by
    change
      |(if j.1.1 < problem.eqCount then 0 else max (problem.constraint j.1 x) 0) -
          problem.constraint j.1 x| ≤
        Finset.sum activeSet
          (fun i ↦
            |(if i.1 < problem.eqCount then 0 else max (problem.constraint i x) 0) -
                problem.constraint i x|)
    exact
      Finset.single_le_sum
        (fun i hi ↦ abs_nonneg
          ((if i.1 < problem.eqCount then 0 else max (problem.constraint i x) 0) -
            problem.constraint i x))
        hj_mem
  exact hcoord_le_sum.trans hsum_bound

/-- Helper for Chapter10 Theorem 10.6.7: pairing the active clipped-target correction with the
multiplier vector is bounded by `‖lamStar‖∞` times the source violation `ℓ₁` norm. -/
lemma activeTargetCorrection_pairing_le_linfty_mul_constraintViolation
    (problem : StandardPenaltyProblem n m) (xStar x : Point) (lamStar : ConstraintPoint) :
    let activeSet : Finset (Fin m) :=
      Finset.univ.filter fun i : Fin m ↦ i ∈ problem.activeConstraintSet xStar
    |Finset.sum activeSet
        (fun i ↦
          lamStar i *
            ((if i.1 < problem.eqCount then 0 else max (problem.constraint i x) 0) -
              problem.constraint i x))| ≤
      ‖lamStar‖∞ * ‖c⁽-⁾[problem] x‖₁ := by
  classical
  let activeSet : Finset (Fin m) :=
    Finset.univ.filter fun i : Fin m ↦ i ∈ problem.activeConstraintSet xStar
  have hcoord_bound :
      ∀ i ∈ activeSet, |lamStar i| ≤ ‖lamStar‖∞ := by
    intro i hi
    simpa [EuclideanSpace.linftyNorm_eq, linftyNorm, lpNorm] using
      (PiLp.norm_apply_le (x := WithLp.toLp (⊤ : ENNReal) lamStar.ofLp) i)
  have hsum_abs :
      Finset.sum activeSet
          (fun i ↦
            |(if i.1 < problem.eqCount then 0 else max (problem.constraint i x) 0) -
                problem.constraint i x|) ≤
        ‖c⁽-⁾[problem] x‖₁ := by
    simpa [activeSet] using
      activeConstraintTarget_sum_abs_sub_le_constraintViolation_l1 problem xStar x
  calc
    |Finset.sum activeSet
        (fun i ↦
          lamStar i *
            ((if i.1 < problem.eqCount then 0 else max (problem.constraint i x) 0) -
              problem.constraint i x))| ≤
      Finset.sum activeSet
        (fun i ↦
          |lamStar i *
            ((if i.1 < problem.eqCount then 0 else max (problem.constraint i x) 0) -
              problem.constraint i x)|) := by
        exact Finset.abs_sum_le_sum_abs _ _
    _ = Finset.sum activeSet
          (fun i ↦
            |lamStar i| *
              |(if i.1 < problem.eqCount then 0 else max (problem.constraint i x) 0) -
                problem.constraint i x|) := by
          simp_rw [abs_mul]
    _ ≤ Finset.sum activeSet
          (fun i ↦
            ‖lamStar‖∞ *
              |(if i.1 < problem.eqCount then 0 else max (problem.constraint i x) 0) -
                problem.constraint i x|) := by
          refine Finset.sum_le_sum ?_
          intro i hi
          exact mul_le_mul_of_nonneg_right (hcoord_bound i hi) (abs_nonneg _)
    _ = ‖lamStar‖∞ *
          Finset.sum activeSet
            (fun i ↦
              |(if i.1 < problem.eqCount then 0 else max (problem.constraint i x) 0) -
                problem.constraint i x|) := by
          rw [Finset.mul_sum]
    _ ≤ ‖lamStar‖∞ * ‖c⁽-⁾[problem] x‖₁ := by
          exact mul_le_mul_of_nonneg_left hsum_abs (norm_nonneg _)

/-- Helper for Chapter10 Theorem 10.6.7: replacing the active-coordinate block of
`restorationCoordMap problem xStar rightInverse hRightInverse (xSeq k)` by the clipped target
`activeConstraintTarget problem xStar (xSeq k)` still converges back to `coordMap xStar`. -/
lemma restorationTarget_tendsto
    (problem : StandardPenaltyProblem n m) (xStar : Point)
    (h_constraint_contDiff : ∀ i, ContDiffAt ℝ 1 (problem.constraint i) xStar)
    (rightInverse :
      ({i // i ∈ problem.activeConstraintSet xStar} → ℝ) →L[ℝ] Point)
    (hRightInverse :
      (ContinuousLinearMap.pi fun j : {i // i ∈ problem.activeConstraintSet xStar} ↦
          fderiv ℝ (problem.constraint j.1) xStar).comp
          rightInverse =
        ContinuousLinearMap.id ℝ ({i // i ∈ problem.activeConstraintSet xStar} → ℝ))
    {xSeq : ℕ → Point}
    (hactive_zero :
      ∀ j : {i // i ∈ problem.activeConstraintSet xStar}, problem.constraint j.1 xStar = 0)
    (hxSeq_tendsto : Tendsto xSeq atTop (nhds xStar)) :
    let coordMap := restorationCoordMap problem xStar rightInverse hRightInverse
    let targetSeq := fun k : ℕ ↦
      (activeConstraintTarget problem xStar (xSeq k), (coordMap (xSeq k)).2)
    Tendsto targetSeq atTop (nhds (coordMap xStar)) := by
  dsimp
  have hfstTendsto :
      Tendsto (fun k ↦ activeConstraintTarget problem xStar (xSeq k)) atTop
        (nhds ((restorationCoordMap problem xStar rightInverse hRightInverse xStar).1)) := by
    rw [tendsto_pi_nhds]
    intro j
    by_cases hj_eq : j.1.1 < problem.eqCount
    · -- Equality coordinates of the clipped target are identically `0`.
      simp [activeConstraintTarget, restorationCoordMap, hj_eq, hactive_zero j]
    · have hconstraintTendsto :
          Tendsto (fun k ↦ problem.constraint j.1 (xSeq k)) atTop
            (nhds (problem.constraint j.1 xStar)) := by
        -- Each active source constraint is continuous at `xStar`.
        exact (h_constraint_contDiff j.1).continuousAt.tendsto.comp hxSeq_tendsto
      have hmaxCont : Continuous fun y : ℝ ↦ max y 0 :=
        continuous_id.max continuous_const
      have htargetTendsto :
          Tendsto (fun k ↦ max (problem.constraint j.1 (xSeq k)) 0) atTop
            (nhds (max (problem.constraint j.1 xStar) 0)) := by
        -- Active inequality coordinates are clipped by the continuous map `y ↦ max y 0`.
        exact hmaxCont.continuousAt.tendsto.comp hconstraintTendsto
      simpa [activeConstraintTarget, restorationCoordMap, hj_eq, hactive_zero j] using
        htargetTendsto
  have hsndTendsto :
      Tendsto
        (fun k ↦ (restorationCoordMap problem xStar rightInverse hRightInverse (xSeq k)).2)
        atTop
        (nhds ((restorationCoordMap problem xStar rightInverse hRightInverse xStar).2)) := by
    have hcoordMapTendsto :
        Tendsto
          (fun k ↦ restorationCoordMap problem xStar rightInverse hRightInverse (xSeq k))
          atTop
          (nhds (restorationCoordMap problem xStar rightInverse hRightInverse xStar)) := by
      have hcoordMapStrict :=
        restorationCoordMap_hasStrictFDerivAt
          problem xStar h_constraint_contDiff rightInverse hRightInverse
      -- The saved split chart is continuous at `xStar`, so its second block tracks the source
      -- sequence continuously.
      exact hcoordMapStrict.continuousAt.tendsto.comp hxSeq_tendsto
    exact continuous_snd.continuousAt.tendsto.comp hcoordMapTendsto
  simpa [restorationCoordMap] using Filter.Tendsto.prodMk_nhds hfstTendsto hsndTendsto

/-- Helper for Chapter10 Theorem 10.6.7: LICQ forbids any nearby bad penalty sequence once the
strict penalty decrease has already been rewritten into the source Lagrangian-plus-violation
upper bound, the sequence is known to be eventually infeasible, and the source section's local
`C¹` regularity of the objective and every constraint is available at `xStar` for the
feasible-restoration step. -/
lemma badPenaltySequence_forbidden_of_licq
    (problem : StandardPenaltyProblem n m) (xStar : Point) (lamStar : ConstraintPoint)
    (σ δ : ℝ) (h : ConstraintPoint → ℝ) [IsStrongDistanceFunction h]
    (h_localMin : IsLocalMinOn problem.objective problem.feasibleSet xStar)
    (h_multiplier : problem.IsLagrangeMultiplier xStar lamStar)
    (h_objective_contDiff : ContDiffAt ℝ 1 problem.objective xStar)
    (h_constraint_contDiff : ∀ i, ContDiffAt ℝ 1 (problem.constraint i) xStar)
    (h_licq : problem.LicqAt xStar)
    (hδ : 0 < δ)
    (h_lower_l1 : ∀ c : ConstraintPoint, δ * ‖c‖₁ ≤ h c)
    (h_sigma : σ * δ > ‖lamStar‖∞)
    {xSeq : ℕ → Point}
    (hxSeq_tendsto : Tendsto xSeq atTop (nhds xStar))
    (hxSeq_penalty_lt :
      ∀ k,
        problem.nonsmoothExactPenalty h σ (xSeq k) <
          problem.nonsmoothExactPenalty h σ xStar)
    (hxSeq_eventually_infeasible : ∀ᶠ k in atTop, xSeq k ∉ problem.feasibleSet)
    (_hxSeq_upper :
      ∀ k,
        problem.lagrangian (xSeq k) lamStar - problem.lagrangian xStar lamStar +
          (σ * δ - ‖lamStar‖∞) * ‖c⁽-⁾[problem] (xSeq k)‖₁ ≤ 0) :
    False := by
  classical
  have hxStar_feasible : xStar ∈ problem.feasibleSet := h_multiplier.feasible
  have hσ_nonneg : 0 ≤ σ := by
    have hlinfty_nonneg : 0 ≤ ‖lamStar‖∞ := norm_nonneg _
    nlinarith
  have hgap : 0 < σ * δ - ‖lamStar‖∞ := by
    linarith
  rcases
      activeConstraintDerivative_hasRightInverse_of_licq
        problem xStar h_licq with
    ⟨rightInverse, hRightInverse⟩
  let activeDeriv :
      Point →L[ℝ] ({i // i ∈ problem.activeConstraintSet xStar} → ℝ) :=
    ContinuousLinearMap.pi fun j : {i // i ∈ problem.activeConstraintSet xStar} ↦
      fderiv ℝ (problem.constraint j.1) xStar
  let splitEquiv :
      Point ≃L[ℝ]
        (({i // i ∈ problem.activeConstraintSet xStar} → ℝ) × activeDeriv.ker) :=
    ContinuousLinearEquiv.equivOfRightInverse activeDeriv rightInverse
      (activeConstraintDerivative_rightInverse
        problem xStar rightInverse hRightInverse)
  let coordMap := restorationCoordMap problem xStar rightInverse hRightInverse
  have hcoordMapStrict :
      HasStrictFDerivAt coordMap
        (splitEquiv : Point →L[ℝ]
          (({i // i ∈ problem.activeConstraintSet xStar} → ℝ) × activeDeriv.ker))
        xStar := by
    -- The restoration chart is strictly differentiable at the multiplier point.
    simpa [coordMap, activeDeriv, splitEquiv] using
      (restorationCoordMap_hasStrictFDerivAt
        problem xStar h_constraint_contDiff rightInverse hRightInverse)
  let localInv :
      (({i // i ∈ problem.activeConstraintSet xStar} → ℝ) × activeDeriv.ker) → Point :=
    hcoordMapStrict.localInverse coordMap
  have hactive_zero :
      ∀ j : {i // i ∈ problem.activeConstraintSet xStar},
        problem.constraint j.1 xStar = 0 :=
    activeConstraintMap_eq_zero_at_multiplier_point
      problem xStar lamStar h_multiplier
  let targetSeq : ℕ →
      ({i // i ∈ problem.activeConstraintSet xStar} → ℝ) × activeDeriv.ker :=
    fun k ↦
      (activeConstraintTarget problem xStar (xSeq k), (coordMap (xSeq k)).2)
  have htargetSeq_tendsto :
      Tendsto targetSeq atTop (nhds (coordMap xStar)) := by
    -- The clipped active target and untouched kernel coordinate still converge to the base chart.
    simpa [targetSeq, coordMap, activeDeriv] using
      restorationTarget_tendsto
        problem xStar h_constraint_contDiff rightInverse hRightInverse
        hactive_zero hxSeq_tendsto
  let ySeq : ℕ → Point := fun k ↦ localInv (targetSeq k)
  have hySeq_tendsto : Tendsto ySeq atTop (nhds xStar) := by
    -- Transport the target sequence back through the local inverse.
    have hlocalInvTendsto :
        Tendsto (localInv ∘ targetSeq) atTop (nhds xStar) := by
      exact hcoordMapStrict.localInverse_tendsto.comp htargetSeq_tendsto
    change Tendsto (localInv ∘ targetSeq) atTop (nhds xStar)
    exact hlocalInvTendsto
  have hySeq_coord :
      ∀ᶠ k in atTop, coordMap (ySeq k) = targetSeq k := by
    -- Near the base chart point, the local inverse is a right inverse.
    simpa [ySeq, localInv] using
      htargetSeq_tendsto.eventually hcoordMapStrict.eventually_right_inverse
  have hxSeq_localInv :
      ∀ᶠ k in atTop, xSeq k = localInv (coordMap (xSeq k)) := by
    -- Near `xStar`, the local inverse also recovers the original source point.
    exact
      (hxSeq_tendsto.eventually hcoordMapStrict.eventually_left_inverse).mono fun _ hk ↦ hk.symm
  rcases
      inactiveConstraints_pos_on_smallBall
        problem xStar lamStar h_multiplier h_constraint_contDiff with
    ⟨ρInactive, hρInactive_pos, hInactiveBall⟩
  have hySeq_ballInactive :
      ∀ᶠ k in atTop, ySeq k ∈ Metric.closedBall xStar ρInactive := by
    -- The restored sequence stays in the inactive-feasibility closed ball eventually.
    exact hySeq_tendsto (Metric.closedBall_mem_nhds xStar hρInactive_pos)
  have hySeq_feasible :
      ∀ᶠ k in atTop, ySeq k ∈ problem.feasibleSet := by
    filter_upwards [hySeq_coord, hySeq_ballInactive] with k hkCoord hkBall
    refine (problem.mem_feasibleSet_iff (ySeq k)).2 ?_
    constructor
    · intro i hi_eq
      let j : {i // i ∈ problem.activeConstraintSet xStar} :=
        ⟨i, (problem.mem_activeConstraintSet_iff xStar i).2 (Or.inl hi_eq)⟩
      have hkFirst :
          (fun j : {i // i ∈ problem.activeConstraintSet xStar} ↦
            problem.constraint j.1 (ySeq k)) =
            activeConstraintTarget problem xStar (xSeq k) := by
        simpa [coordMap, targetSeq, restorationCoordMap] using congrArg Prod.fst hkCoord
      have hcoordEq :
          problem.constraint i (ySeq k) =
            activeConstraintTarget problem xStar (xSeq k) j := by
        exact congrArg (fun u => u j) hkFirst
      simpa [j, activeConstraintTarget, hi_eq] using hcoordEq
    · intro i hi_ineq
      by_cases hi_active : i ∈ problem.activeConstraintSet xStar
      · let j : {i // i ∈ problem.activeConstraintSet xStar} := ⟨i, hi_active⟩
        have hkFirst :
            (fun j : {i // i ∈ problem.activeConstraintSet xStar} ↦
              problem.constraint j.1 (ySeq k)) =
              activeConstraintTarget problem xStar (xSeq k) := by
          simpa [coordMap, targetSeq, restorationCoordMap] using congrArg Prod.fst hkCoord
        have hcoordEq :
            problem.constraint i (ySeq k) =
              activeConstraintTarget problem xStar (xSeq k) j := by
          exact congrArg (fun u => u j) hkFirst
        have hnonnegTarget :
            0 ≤ activeConstraintTarget problem xStar (xSeq k) j := by
          simp [activeConstraintTarget, j, Nat.not_lt_of_ge hi_ineq]
        exact hcoordEq ▸ hnonnegTarget
      · exact (hInactiveBall hkBall hi_active).le
  have hcoordMap_tendsto :
      Tendsto (fun k ↦ coordMap (xSeq k)) atTop (nhds (coordMap xStar)) := by
    -- The chart is continuous at `xStar`, so it follows the bad sequence to the base chart.
    exact hcoordMapStrict.continuousAt.tendsto.comp hxSeq_tendsto
  let lagChart :
      (({i // i ∈ problem.activeConstraintSet xStar} → ℝ) × activeDeriv.ker) → ℝ :=
    fun z ↦ problem.lagrangian (localInv z) lamStar
  have hLagrangianContDiff :
      ContDiffAt ℝ 1 (fun x : Point ↦ problem.lagrangian x lamStar) xStar := by
    -- The Lagrangian is `C¹` because it is the objective minus a finite `C¹` constraint sum.
    simpa [StandardPenaltyProblem.lagrangian_eq] using
      h_objective_contDiff.sub <|
        ContDiffAt.sum fun i _ ↦ contDiffAt_const.mul (h_constraint_contDiff i)
  have hLagrangianDerivZero :
      fderiv ℝ (fun x : Point ↦ problem.lagrangian x lamStar) xStar = 0 := by
    ext v
    -- Stationarity turns the Lagrangian Fréchet derivative into the zero functional.
    simpa [h_multiplier.stationarity] using
      (inner_gradient_left
        (𝕜 := ℝ)
        (f := fun x : Point ↦ problem.lagrangian x lamStar)
        (x := xStar) (y := v)).symm
  have hLagChartStrict :
      HasStrictFDerivAt lagChart
        (0 :
          (({i // i ∈ problem.activeConstraintSet xStar} → ℝ) × activeDeriv.ker) →L[ℝ] ℝ)
        (coordMap xStar) := by
    -- Compose the strictly differentiable Lagrangian with the strictly differentiable local
    -- inverse; stationarity kills the linear part at the base chart point.
    have hLocalInv :
        HasStrictFDerivAt localInv
          (splitEquiv.symm :
            (({i // i ∈ problem.activeConstraintSet xStar} → ℝ) × activeDeriv.ker) →L[ℝ] Point)
          (coordMap xStar) := by
      simpa [localInv, activeDeriv] using hcoordMapStrict.to_localInverse
    have hLagrangianStrict :
        HasStrictFDerivAt
          (fun x : Point ↦ problem.lagrangian x lamStar)
          (fderiv ℝ (fun x : Point ↦ problem.lagrangian x lamStar) xStar)
          xStar :=
      hLagrangianContDiff.hasStrictFDerivAt (by norm_num : (1 : WithTop ℕ∞) ≠ 0)
    have hLocalInvBase : localInv (coordMap xStar) = xStar := by
      simp [localInv]
    have hLagrangianStrictAtLocalInv :
        HasStrictFDerivAt
          (fun x : Point ↦ problem.lagrangian x lamStar)
          (fderiv ℝ (fun x : Point ↦ problem.lagrangian x lamStar) xStar)
          (localInv (coordMap xStar)) := by
      simpa [hLocalInvBase] using hLagrangianStrict
    have hLagChartStrictRaw :
        HasStrictFDerivAt
          (fun z : (({i // i ∈ problem.activeConstraintSet xStar} → ℝ) × activeDeriv.ker) ↦
            problem.lagrangian (localInv z) lamStar)
          ((fderiv ℝ (fun x : Point ↦ problem.lagrangian x lamStar) xStar).comp
            (splitEquiv.symm :
              (({i // i ∈ problem.activeConstraintSet xStar} → ℝ) × activeDeriv.ker) →L[ℝ] Point))
          (coordMap xStar) := by
      exact
        HasStrictFDerivAt.comp
          (x := coordMap xStar)
          hLagrangianStrictAtLocalInv hLocalInv
    simpa [lagChart, localInv, hLagrangianDerivZero] using
      hLagChartStrictRaw
  let activeCard : ℝ := Fintype.card {i // i ∈ problem.activeConstraintSet xStar}
  have hactiveCard_nonneg : 0 ≤ activeCard := by
    positivity
  let η : ℝ := (σ * δ - ‖lamStar‖∞) / (2 * (activeCard + 1))
  have hη_pos : 0 < η := by
    have hden_pos : 0 < 2 * (activeCard + 1) := by
      nlinarith
    have hnum_pos : 0 < σ * δ - ‖lamStar‖∞ := hgap
    exact div_pos hnum_pos hden_pos
  have hLagChartRemainder :
      ∀ᶠ k in atTop,
        ‖lagChart (targetSeq k) - lagChart (coordMap (xSeq k))‖ ≤
          η * ‖targetSeq k - coordMap (xSeq k)‖ := by
    let pairSeq := fun k : ℕ ↦ (targetSeq k, coordMap (xSeq k))
    have hpairSeq_tendsto :
        Tendsto pairSeq atTop (nhds (coordMap xStar, coordMap xStar)) := by
      exact Filter.Tendsto.prodMk_nhds htargetSeq_tendsto hcoordMap_tendsto
    -- Strict differentiability gives the needed two-point remainder estimate directly.
    have hbound :
        ∀ᶠ p in nhds (coordMap xStar, coordMap xStar),
          ‖lagChart p.1 - lagChart p.2‖ ≤ η * ‖p.1 - p.2‖ := by
      refine (hLagChartStrict.isLittleO.def hη_pos).mono ?_
      intro p hp
      simpa only [zero_apply, sub_zero] using hp
    exact hpairSeq_tendsto.eventually hbound
  have hDeltaBound :
      ∀ k,
        ‖targetSeq k - coordMap (xSeq k)‖ ≤
          activeCard * ‖c⁽-⁾[problem] (xSeq k)‖₁ := by
    intro k
    let activeDiff : {i // i ∈ problem.activeConstraintSet xStar} → ℝ :=
      fun j ↦ activeConstraintTarget problem xStar (xSeq k) j - problem.constraint j.1 (xSeq k)
    have hpair_eq :
        targetSeq k - coordMap (xSeq k) = (activeDiff, 0) := by
      refine Prod.ext ?_ ?_
      · ext j
        rfl
      · apply Subtype.ext
        have hsecond : (targetSeq k).2 = (coordMap (xSeq k)).2 := by
          rfl
        change
          (((targetSeq k).2 - (coordMap (xSeq k)).2 : activeDeriv.ker) : Point) = 0
        rw [hsecond]
        exact sub_self _
    have hnorm_le_sum_abs :
        ‖activeDiff‖ ≤
          ∑ j : {i // i ∈ problem.activeConstraintSet xStar}, |activeDiff j| := by
      have hsum_nonneg :
          0 ≤ ∑ j : {i // i ∈ problem.activeConstraintSet xStar}, |activeDiff j| := by
        exact Finset.sum_nonneg fun j _ ↦ abs_nonneg (activeDiff j)
      refine (pi_norm_le_iff_of_nonneg (x := activeDiff) hsum_nonneg).2 ?_
      intro j
      have hcoord_le :
          |activeDiff j| ≤
            ∑ j : {i // i ∈ problem.activeConstraintSet xStar}, |activeDiff j| := by
        exact
          Finset.single_le_sum
            (fun j _ ↦ abs_nonneg (activeDiff j))
            (Finset.mem_univ j)
      simpa [Real.norm_eq_abs] using hcoord_le
    calc
      ‖targetSeq k - coordMap (xSeq k)‖ = ‖activeDiff‖ := by
        rw [hpair_eq]
        simp
      _ ≤ ∑ j : {i // i ∈ problem.activeConstraintSet xStar}, |activeDiff j| :=
        hnorm_le_sum_abs
      _ ≤ ∑ _j : {i // i ∈ problem.activeConstraintSet xStar},
            ‖c⁽-⁾[problem] (xSeq k)‖₁ := by
          refine Finset.sum_le_sum ?_
          intro j hj
          simpa [activeDiff] using
            activeConstraintTarget_coordinate_sub_le_constraintViolation_l1
              problem xStar (xSeq k) j
      _ = activeCard * ‖c⁽-⁾[problem] (xSeq k)‖₁ := by
          simp [activeCard, nsmul_eq_mul]
  have hη_activeCard_le_halfGap :
      η * activeCard ≤ (σ * δ - ‖lamStar‖∞) / 2 := by
    have hcard_le : activeCard ≤ activeCard + 1 := by
      linarith
    have hmul_le :
        η * activeCard ≤ η * (activeCard + 1) := by
      exact mul_le_mul_of_nonneg_left hcard_le hη_pos.le
    have hcard1_ne : activeCard + 1 ≠ 0 := by
      linarith
    have hmul_eq :
        η * (activeCard + 1) = (σ * δ - ‖lamStar‖∞) / 2 := by
      have hη_mul : η * (2 * (activeCard + 1)) = σ * δ - ‖lamStar‖∞ := by
        rw [show η = (σ * δ - ‖lamStar‖∞) / (2 * (activeCard + 1)) by rfl]
        field_simp [hcard1_ne]
      nlinarith
    exact hmul_le.trans (le_of_eq hmul_eq)
  have hcoef_lt :
      ‖lamStar‖∞ + η * activeCard < σ * δ := by
    linarith
  have hPenaltyObjectiveUpper :
      ∀ k,
        problem.objective (xSeq k) + σ * δ * ‖c⁽-⁾[problem] (xSeq k)‖₁ <
          problem.objective xStar := by
    intro k
    have hpenaltyStar_eq :
        problem.nonsmoothExactPenalty h σ xStar = problem.objective xStar :=
      problem.nonsmoothExactPenalty_eq_objective_of_mem_feasibleSet h σ hxStar_feasible
    have hraw := hxSeq_penalty_lt k
    rw [problem.nonsmoothExactPenalty_apply, hpenaltyStar_eq] at hraw
    have hlower :
        σ * δ * ‖c⁽-⁾[problem] (xSeq k)‖₁ ≤
          σ * h (c⁽-⁾[problem] (xSeq k)) := by
      simpa [mul_assoc] using
        mul_le_mul_of_nonneg_left
          (h_lower_l1 (c⁽-⁾[problem] (xSeq k))) hσ_nonneg
    linarith
  rcases
      closedBallLocalMinData_of_isLocalMinOn
        problem xStar h_localMin hxStar_feasible with
    ⟨rMin, hrMin_pos, hClosedBallLocalMin⟩
  have hySeq_ballMin :
      ∀ᶠ k in atTop, ySeq k ∈ Metric.closedBall xStar rMin := by
    -- The restored feasible sequence also stays inside the saved minimizing closed ball.
    exact hySeq_tendsto (Metric.closedBall_mem_nhds xStar hrMin_pos)
  have hxSeq_violation_pos :
      ∀ᶠ k in atTop, 0 < ‖c⁽-⁾[problem] (xSeq k)‖₁ := by
    filter_upwards [hxSeq_eventually_infeasible] with k hkInfeasible
    have hviol_ne :
        c⁽-⁾[problem] (xSeq k) ≠ 0 := by
      intro hzero
      exact hkInfeasible ((problem.mem_iff_constraintViolation_eq_zero (xSeq k)).2 hzero)
    have hnorm_nonneg : 0 ≤ ‖c⁽-⁾[problem] (xSeq k)‖₁ := by
      rw [← EuclideanSpace.l1Norm_eq, EuclideanSpace.l1Norm_eq_sum_abs]
      exact Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    have hnorm_ne : ‖c⁽-⁾[problem] (xSeq k)‖₁ ≠ 0 := by
      intro hnorm_zero
      have hsum_zero : ∑ j, |(c⁽-⁾[problem] (xSeq k)) j| = 0 := by
        rw [← EuclideanSpace.l1Norm_eq_sum_abs]
        exact hnorm_zero
      have hviol_zero : c⁽-⁾[problem] (xSeq k) = 0 := by
        refine PiLp.ext fun i ↦ ?_
        have habs_zero :
            |(c⁽-⁾[problem] (xSeq k)) i| = 0 := by
          refine
            (Finset.sum_eq_zero_iff_of_nonneg
              fun j _ ↦ abs_nonneg ((c⁽-⁾[problem] (xSeq k)) j)).mp ?_ i (Finset.mem_univ i)
          exact hsum_zero
        exact abs_eq_zero.mp habs_zero
      exact hviol_ne hviol_zero
    exact lt_of_le_of_ne hnorm_nonneg (Ne.symm hnorm_ne)
  have hEventuallyFalse : ∀ᶠ k in (atTop : Filter ℕ), False := by
    filter_upwards [hySeq_feasible, hySeq_ballMin, hySeq_coord, hxSeq_localInv,
      hLagChartRemainder, hxSeq_violation_pos] with
      k hkFeasible hkBall hkCoord hkLocalInv hkRemainder hkViolationPos
    let deltaVec := targetSeq k - coordMap (xSeq k)
    have hLagDiffAbs :
        |problem.lagrangian (ySeq k) lamStar - problem.lagrangian (xSeq k) lamStar| ≤
          η * ‖deltaVec‖ := by
      have hkRemainder' :
          ‖problem.lagrangian (ySeq k) lamStar - problem.lagrangian (xSeq k) lamStar‖ ≤
            η * ‖deltaVec‖ := by
        change
          ‖problem.lagrangian (localInv (targetSeq k)) lamStar -
              problem.lagrangian (localInv (coordMap (xSeq k))) lamStar‖ ≤
            η * ‖targetSeq k - coordMap (xSeq k)‖ at hkRemainder
        rw [show localInv (targetSeq k) = ySeq k by rfl] at hkRemainder
        rw [← hkLocalInv] at hkRemainder
        simpa [deltaVec] using hkRemainder
      simpa [Real.norm_eq_abs] using hkRemainder'
    have hLagDiff :
        problem.lagrangian (ySeq k) lamStar - problem.lagrangian (xSeq k) lamStar ≤
          η * ‖deltaVec‖ := by
      exact (le_abs_self _).trans hLagDiffAbs
    have hCorrectionEq :
      ∑ i : Fin m, lamStar i *
          (problem.constraint i (ySeq k) - problem.constraint i (xSeq k)) =
        Finset.sum
          (Finset.univ.filter fun i : Fin m ↦ i ∈ problem.activeConstraintSet xStar)
          (fun i ↦
            lamStar i *
              ((if i.1 < problem.eqCount then 0 else max (problem.constraint i (xSeq k)) 0) -
                problem.constraint i (xSeq k))) := by
      let activePred : Fin m → Prop := fun i ↦ i ∈ problem.activeConstraintSet xStar
      let inactiveSet : Finset (Fin m) :=
        Finset.univ.filter fun i : Fin m ↦ ¬ activePred i
      have hInactiveZero :
          Finset.sum inactiveSet
            (fun i ↦
              lamStar i * (problem.constraint i (ySeq k) - problem.constraint i (xSeq k))) = 0 := by
        refine Finset.sum_eq_zero ?_
        intro i hi
        have hi_inactive : i ∉ problem.activeConstraintSet xStar := by
          simpa [inactiveSet, activePred] using (Finset.mem_filter.1 hi).2
        have hlam_zero :
            lamStar i = 0 :=
          inactiveMultiplier_eq_zero_of_not_active
            problem xStar lamStar h_multiplier hi_inactive
        simp [hlam_zero]
      have hsplit :
          ∑ i : Fin m, lamStar i *
              (problem.constraint i (ySeq k) - problem.constraint i (xSeq k)) =
            Finset.sum (Finset.univ.filter fun i : Fin m ↦ activePred i)
              (fun i ↦
                lamStar i *
                  (problem.constraint i (ySeq k) - problem.constraint i (xSeq k))) := by
        have hdecomp :=
          Finset.sum_filter_add_sum_filter_not
            (s := (Finset.univ : Finset (Fin m)))
            (p := fun i : Fin m ↦ activePred i)
            (f := fun i : Fin m ↦
              lamStar i * (problem.constraint i (ySeq k) - problem.constraint i (xSeq k)))
        rw [hInactiveZero, add_zero] at hdecomp
        simpa using hdecomp.symm
      rw [hsplit]
      refine Finset.sum_congr rfl ?_
      intro i hi
      have hi_active : i ∈ problem.activeConstraintSet xStar := by
        simpa [activePred] using (Finset.mem_filter.1 hi).2
      let j : {i // i ∈ problem.activeConstraintSet xStar} := ⟨i, hi_active⟩
      have hkFirst :
          (fun j : {i // i ∈ problem.activeConstraintSet xStar} ↦
            problem.constraint j.1 (ySeq k)) =
            activeConstraintTarget problem xStar (xSeq k) := by
        simpa [coordMap, targetSeq, restorationCoordMap] using congrArg Prod.fst hkCoord
      have hcoordEq :
          problem.constraint i (ySeq k) =
            activeConstraintTarget problem xStar (xSeq k) j := by
        exact congrArg (fun u => u j) hkFirst
      simpa [activeConstraintTarget, j] using
        congrArg
          (fun t : ℝ ↦ lamStar i * (t - problem.constraint i (xSeq k)))
          hcoordEq
    have hCorrectionUpper :
      ∑ i : Fin m, lamStar i *
          (problem.constraint i (ySeq k) - problem.constraint i (xSeq k)) ≤
        ‖lamStar‖∞ * ‖c⁽-⁾[problem] (xSeq k)‖₁ := by
      have hAbs :
          |∑ i : Fin m, lamStar i *
              (problem.constraint i (ySeq k) - problem.constraint i (xSeq k))| ≤
            ‖lamStar‖∞ * ‖c⁽-⁾[problem] (xSeq k)‖₁ := by
        rw [hCorrectionEq]
        exact
          activeTargetCorrection_pairing_le_linfty_mul_constraintViolation
            problem xStar (xSeq k) lamStar
      exact (le_abs_self _).trans hAbs
    have hDeltaUpper :
      η * ‖deltaVec‖ ≤
        η * activeCard * ‖c⁽-⁾[problem] (xSeq k)‖₁ := by
      have := mul_le_mul_of_nonneg_left (hDeltaBound k) hη_pos.le
      simpa [deltaVec, mul_assoc] using this
    have hObjectiveRestore :
      problem.objective (ySeq k) ≤
        problem.objective (xSeq k) +
          (‖lamStar‖∞ + η * activeCard) * ‖c⁽-⁾[problem] (xSeq k)‖₁ := by
      have hObjY :
          problem.objective (ySeq k) =
            problem.lagrangian (ySeq k) lamStar +
              ∑ i : Fin m, lamStar i * problem.constraint i (ySeq k) := by
        rw [problem.lagrangian_eq]
        ring
      have hObjX :
          problem.objective (xSeq k) =
            problem.lagrangian (xSeq k) lamStar +
              ∑ i : Fin m, lamStar i * problem.constraint i (xSeq k) := by
        rw [problem.lagrangian_eq]
        ring
      have hObjectiveRestoreDelta :
          problem.objective (ySeq k) ≤
            problem.objective (xSeq k) +
              η * ‖deltaVec‖ +
              ‖lamStar‖∞ * ‖c⁽-⁾[problem] (xSeq k)‖₁ := by
        have hConstraintDiff :
            (∑ i : Fin m, lamStar i * problem.constraint i (ySeq k)) -
                ∑ i : Fin m, lamStar i * problem.constraint i (xSeq k) =
              ∑ i : Fin m, lamStar i *
                (problem.constraint i (ySeq k) - problem.constraint i (xSeq k)) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl ?_
          intro i hi
          ring
        have hObjectiveDiff :
            problem.objective (ySeq k) - problem.objective (xSeq k) =
              problem.lagrangian (ySeq k) lamStar - problem.lagrangian (xSeq k) lamStar +
                ∑ i : Fin m, lamStar i *
                  (problem.constraint i (ySeq k) - problem.constraint i (xSeq k)) := by
          calc
            problem.objective (ySeq k) - problem.objective (xSeq k) =
                (problem.lagrangian (ySeq k) lamStar +
                    ∑ i : Fin m, lamStar i * problem.constraint i (ySeq k)) -
                  (problem.lagrangian (xSeq k) lamStar +
                    ∑ i : Fin m, lamStar i * problem.constraint i (xSeq k)) := by
                    rw [hObjY, hObjX]
            _ =
                problem.lagrangian (ySeq k) lamStar - problem.lagrangian (xSeq k) lamStar +
                  ((∑ i : Fin m, lamStar i * problem.constraint i (ySeq k)) -
                    ∑ i : Fin m, lamStar i * problem.constraint i (xSeq k)) := by
                    ring
            _ =
                problem.lagrangian (ySeq k) lamStar - problem.lagrangian (xSeq k) lamStar +
                  ∑ i : Fin m, lamStar i *
                    (problem.constraint i (ySeq k) - problem.constraint i (xSeq k)) := by
                    rw [hConstraintDiff]
        linarith [hLagDiff, hCorrectionUpper, hObjectiveDiff]
      linarith
    have hObjectiveStrict :
      problem.objective (ySeq k) < problem.objective xStar := by
      have hScaledViolation :
          (‖lamStar‖∞ + η * activeCard) * ‖c⁽-⁾[problem] (xSeq k)‖₁ <
            σ * δ * ‖c⁽-⁾[problem] (xSeq k)‖₁ := by
        exact mul_lt_mul_of_pos_right hcoef_lt hkViolationPos
      linarith [hPenaltyObjectiveUpper k, hObjectiveRestore]
    have hObjectiveMin :
      problem.objective xStar ≤ problem.objective (ySeq k) :=
      hClosedBallLocalMin (ySeq k) ⟨hkFeasible, hkBall⟩
    exact (not_lt_of_ge hObjectiveMin) hObjectiveStrict
  exact Filter.atTop_neBot.ne (Filter.eventually_false_iff_eq_bot.mp hEventuallyFalse)

/-- Theorem 10 6 7: let `xStar` be a local minimizer of the constrained problem
`problem.objective` on `problem.feasibleSet` and let `lamStar` be a corresponding Lagrange
multiplier. If LICQ holds at `xStar` for the active-constraint gradients, and if the source
section's local `C¹` regularity of `problem.objective` and every `problem.constraint i` holds at
`xStar`, and if the source penalty-parameter condition `(10.6.4)` holds for the strong distance
function `h`, meaning that some positive lower `ℓ₁` bound constant `δ` for `h` satisfies
`σ * δ > ‖lamStar‖∞`, then `xStar` is also a local minimizer of the nonsmooth exact penalty function
`problem.nonsmoothExactPenalty h σ`. Internal statement-repair provenance:
`sun_yuan_otm_ch10_theorem_10_6_7_0488::statement_repair::28`. -/
theorem isLocalMin_nonsmoothExactPenalty_of_isLagrangeMultiplier_of_licq
    (problem : StandardPenaltyProblem n m) (xStar : Point) (lamStar : ConstraintPoint)
    (σ : ℝ) (h : ConstraintPoint → ℝ) [IsStrongDistanceFunction h]
    (h_localMin : IsLocalMinOn problem.objective problem.feasibleSet xStar)
    (h_multiplier : problem.IsLagrangeMultiplier xStar lamStar)
    (h_objective_contDiff : ContDiffAt ℝ 1 problem.objective xStar)
    (h_constraint_contDiff : ∀ i, ContDiffAt ℝ 1 (problem.constraint i) xStar)
    (h_licq : problem.LicqAt xStar)
    (h_sigma :
      ∃ δ : ℝ, 0 < δ ∧ (∀ c : ConstraintPoint, δ * ‖c‖₁ ≤ h c) ∧
        σ * δ > ‖lamStar‖∞) :
    IsLocalMin (problem.nonsmoothExactPenalty h σ) xStar := by
  rcases h_sigma with ⟨δ, hδ, h_lower_l1, hσδ⟩
  by_contra h_not
  rcases
      existsBadPenaltySequence_of_notIsLocalMin
        problem xStar lamStar σ δ h h_localMin h_multiplier hδ h_lower_l1 hσδ h_not with
    ⟨xSeq, hxSeq_tendsto, hxSeq_penalty_lt, hxSeq_eventually_infeasible, hxSeq_upper⟩
  exact
    badPenaltySequence_forbidden_of_licq
      problem xStar lamStar σ δ h h_localMin h_multiplier h_objective_contDiff
      h_constraint_contDiff h_licq hδ h_lower_l1 hσδ hxSeq_tendsto hxSeq_penalty_lt
      hxSeq_eventually_infeasible hxSeq_upper

#print axioms StandardPenaltyProblem.activeConstraintSet
#print axioms isLocalMin_nonsmoothExactPenalty_of_isLagrangeMultiplier_of_licq

end
