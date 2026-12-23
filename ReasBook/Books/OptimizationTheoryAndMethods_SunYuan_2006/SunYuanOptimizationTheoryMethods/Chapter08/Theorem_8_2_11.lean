/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.Implicit
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.PiL2
import SunYuanOptimizationTheoryMethods.Chapter08.Definition_8_2_10
import SunYuanOptimizationTheoryMethods.Chapter08.Theorem_8_2_7
import SunYuanOptimizationTheoryMethods.Chapter08.Definition_8_2_2.Inactive

noncomputable section

open Filter

section Chapter08Theorem8211

variable {n m : ℕ} {E I : Set (Fin m)}

local notation "Point" => Fin n → ℝ
local notation "EPoint" => EuclideanSpace ℝ (Fin n)

namespace ConstrainedOptimizationProblem

/-- Standing local `C¹` constraint regularity at `xStar`: every constraint of `problem` is
pointwise `C¹` at `xStar`. This is the regularity field later packaged by the Chapter 8
LICQ-to-CQ setup owner. -/
def HasConstraintContDiffAt
    (problem : ConstrainedOptimizationProblem n m E I) (xStar : Point) : Prop :=
  ∀ i, ContDiffAt ℝ 1 (problem.constraint i) xStar

/-- Unfolding formula for `HasConstraintContDiffAt`. -/
@[simp] theorem hasConstraintContDiffAt_iff
    (problem : ConstrainedOptimizationProblem n m E I) (xStar : Point) :
    problem.HasConstraintContDiffAt xStar ↔
      ∀ i, ContDiffAt ℝ 1 (problem.constraint i) xStar :=
  Iff.rfl

/-- Under `problem.HasConstraintContDiffAt xStar`, each constraint of `problem` is pointwise
`C¹` at `xStar`. -/
theorem HasConstraintContDiffAt.contDiffAt
    {problem : ConstrainedOptimizationProblem n m E I} {xStar : Point}
    (h : problem.HasConstraintContDiffAt xStar) (i : Fin m) :
    ContDiffAt ℝ 1 (problem.constraint i) xStar :=
  h i

/-- The standing `C¹` setup owner immediately supplies the chapter's pointwise differentiability
owner for all constraints at `xStar`. -/
theorem HasConstraintContDiffAt.hasConstraintGradientsAt
    {problem : ConstrainedOptimizationProblem n m E I} {xStar : Point}
    (h : problem.HasConstraintContDiffAt xStar) :
    problem.HasConstraintGradientsAt xStar := by
  intro i
  exact (h.contDiffAt i).differentiableAt (by norm_num)

/-- Standing active-system `C¹` regularity at `xStar`: every active constraint of `problem` is
pointwise `C¹` at `xStar`. This is the exact regularity needed for the active implicit-function
system in the Chapter 8 LICQ-to-CQ argument. -/
def HasActiveConstraintContDiffAt
    (problem : ConstrainedOptimizationProblem n m E I) (xStar : Point) : Prop :=
  ∀ i ∈ problem.activeConstraintIndexSet xStar, ContDiffAt ℝ 1 (problem.constraint i) xStar

/-- Unfolding formula for `HasActiveConstraintContDiffAt`. -/
@[simp] theorem hasActiveConstraintContDiffAt_iff
    (problem : ConstrainedOptimizationProblem n m E I) (xStar : Point) :
    problem.HasActiveConstraintContDiffAt xStar ↔
      ∀ i ∈ problem.activeConstraintIndexSet xStar,
        ContDiffAt ℝ 1 (problem.constraint i) xStar :=
  Iff.rfl

/-- Under `problem.HasActiveConstraintContDiffAt xStar`, each active constraint of `problem` is
pointwise `C¹` at `xStar`. -/
theorem HasActiveConstraintContDiffAt.contDiffAt_of_mem
    {problem : ConstrainedOptimizationProblem n m E I} {xStar : Point} {i : Fin m}
    (h : problem.HasActiveConstraintContDiffAt xStar)
    (hi : i ∈ problem.activeConstraintIndexSet xStar) :
    ContDiffAt ℝ 1 (problem.constraint i) xStar :=
  h i hi

/-- The stronger all-constraints `C¹` setup immediately supplies the active-system `C¹`
regularity used by the implicit-function step. -/
theorem HasConstraintContDiffAt.hasActiveConstraintContDiffAt
    {problem : ConstrainedOptimizationProblem n m E I} {xStar : Point}
    (h : problem.HasConstraintContDiffAt xStar) :
    problem.HasActiveConstraintContDiffAt xStar := by
  intro i hi
  exact h.contDiffAt i

/-- Local support owner for the LICQ-to-CQ development: besides the source-explicit feasible-point
and LICQ hypotheses, the proof needs pointwise differentiability of every constraint to control
inactive inequalities and pointwise `C¹` regularity of the active system for the
implicit-function-theorem step. This source-faithful owner packages exactly that inherited local
setup for the honest strengthened bridge. -/
abbrev ConstraintQualificationSetupAt
    (problem : ConstrainedOptimizationProblem n m E I) (xStar : Point) : Prop :=
  problem.HasConstraintGradientsAt xStar ∧ problem.HasActiveConstraintContDiffAt xStar

/-- Unfolding formula for `ConstraintQualificationSetupAt`. -/
@[simp] theorem constraintQualificationSetupAt_iff
    (problem : ConstrainedOptimizationProblem n m E I) (xStar : Point) :
    problem.ConstraintQualificationSetupAt xStar ↔
      problem.HasConstraintGradientsAt xStar ∧ problem.HasActiveConstraintContDiffAt xStar :=
  Iff.rfl

/-- The packaged Chapter 8 local setup supplies pointwise differentiability of every constraint
at `xStar`. -/
theorem ConstraintQualificationSetupAt.hasConstraintGradientsAt
    {problem : ConstrainedOptimizationProblem n m E I} {xStar : Point}
    (h : problem.ConstraintQualificationSetupAt xStar) :
    problem.HasConstraintGradientsAt xStar :=
  h.1

/-- The packaged Chapter 8 local setup supplies pointwise `C¹` regularity of the active-system
constraints at `xStar`. -/
theorem ConstraintQualificationSetupAt.hasActiveConstraintContDiffAt
    {problem : ConstrainedOptimizationProblem n m E I} {xStar : Point}
    (h : problem.ConstraintQualificationSetupAt xStar) :
    problem.HasActiveConstraintContDiffAt xStar :=
  h.2

/-- The packaged Chapter 8 local setup supplies pointwise `C¹` regularity of every active
constraint at `xStar`. -/
theorem ConstraintQualificationSetupAt.activeConstraintContDiffAt
    {problem : ConstrainedOptimizationProblem n m E I} {xStar : Point}
    (h : problem.ConstraintQualificationSetupAt xStar) :
    ∀ i ∈ problem.activeConstraintIndexSet xStar, ContDiffAt ℝ 1 (problem.constraint i) xStar := by
  intro i hi
  exact h.hasActiveConstraintContDiffAt.contDiffAt_of_mem hi

/-- Helper for the LICQ-to-CQ development: the stronger all-constraints `C¹` hypothesis used in the
current file implies the smaller local setup needed by the strengthened bridge. -/
theorem constraintQualificationSetupAt_of_hasConstraintContDiffAt
    (problem : ConstrainedOptimizationProblem n m E I) (xStar : Point)
    (h_constraint_contDiff : problem.HasConstraintContDiffAt xStar) :
    problem.ConstraintQualificationSetupAt xStar :=
  ⟨h_constraint_contDiff.hasConstraintGradientsAt,
    h_constraint_contDiff.hasActiveConstraintContDiffAt⟩

/-- Helper for the LICQ-to-CQ development: pointwise `C¹` regularity of every constraint at
`xStar` gives the chapter's differentiability owner `problem.HasConstraintGradientsAt xStar`. -/
theorem hasConstraintGradientsAt_of_contDiffAt
    (problem : ConstrainedOptimizationProblem n m E I) (xStar : Point)
    (h_constraint_contDiff : problem.HasConstraintContDiffAt xStar) :
    problem.HasConstraintGradientsAt xStar := by
  simpa using h_constraint_contDiff.hasConstraintGradientsAt

/-- Helper for the LICQ-to-CQ development: LICQ already packages linear independence of the active
Euclidean constraint gradients on the active subtype. -/
lemma activeEuclideanConstraintGradient_linearIndependent_of_licq
    (problem : ConstrainedOptimizationProblem n m E I) (xStar : Point)
    (h_licq : problem.LicqAt xStar) :
    LinearIndependent ℝ
      (fun j : {i // i ∈ problem.activeConstraintIndexSet xStar} ↦
        gradient (problem.euclideanConstraint j.1) (WithLp.toLp 2 xStar)) := by
  -- Expand `LinearIndepOn` to the active subtype and reuse the LICQ field directly.
  simpa [LinearIndepOn] using h_licq.linearIndepOn

/-- Helper for the LICQ-to-CQ development: LICQ makes the Euclidean active derivative onto, so the
Euclidean active derivative map admits a continuous linear right inverse. -/
lemma activeEuclideanConstraintDerivative_hasRightInverse_of_licq
    (problem : ConstrainedOptimizationProblem n m E I) (xStar : Point)
    (h_licq : problem.LicqAt xStar) :
    ∃ rightInverse :
        ({i // i ∈ problem.activeConstraintIndexSet xStar} → ℝ) →L[ℝ] EPoint,
      (ContinuousLinearMap.pi fun j : {i // i ∈ problem.activeConstraintIndexSet xStar} ↦
          fderiv ℝ (problem.euclideanConstraint j.1) (WithLp.toLp 2 xStar)).comp rightInverse =
        ContinuousLinearMap.id ℝ ({i // i ∈ problem.activeConstraintIndexSet xStar} → ℝ) := by
  classical
  let activeGrad :
      {i // i ∈ problem.activeConstraintIndexSet xStar} → EPoint :=
    fun j ↦ gradient (problem.euclideanConstraint j.1) (WithLp.toLp 2 xStar)
  have hactive_grad_linearIndependent :
      LinearIndependent ℝ activeGrad := by
    -- Use the LICQ active Euclidean gradient family as the basis data for the active span.
    simpa [activeGrad] using
      activeEuclideanConstraintGradient_linearIndependent_of_licq problem xStar h_licq
  let activeSpan : Submodule ℝ EPoint := Submodule.span ℝ (Set.range activeGrad)
  let activeBasis :
      Module.Basis {i // i ∈ problem.activeConstraintIndexSet xStar} ℝ activeSpan :=
    Module.Basis.span hactive_grad_linearIndependent
  let dualActiveBasis :
      {i // i ∈ problem.activeConstraintIndexSet xStar} → activeSpan :=
    fun i ↦
      (InnerProductSpace.toDual ℝ activeSpan).symm
        (show StrongDual ℝ activeSpan from (activeBasis.dualBasis i).toContinuousLinearMap)
  let rightInverseLin :
      ({i // i ∈ problem.activeConstraintIndexSet xStar} → ℝ) →ₗ[ℝ] EPoint :=
    (Submodule.subtype activeSpan).comp (Fintype.linearCombination ℝ dualActiveBasis)
  let rightInverse :
      ({i // i ∈ problem.activeConstraintIndexSet xStar} → ℝ) →L[ℝ] EPoint :=
    ⟨rightInverseLin, rightInverseLin.continuous_of_finiteDimensional⟩
  have hdual_coordinate :
      ∀ i j : {i // i ∈ problem.activeConstraintIndexSet xStar},
        fderiv ℝ (problem.euclideanConstraint j.1) (WithLp.toLp 2 xStar)
            (dualActiveBasis i : EPoint) =
          if j = i then 1 else 0 := by
    intro i j
    -- Rewrite the derivative through the active gradient and then apply the dual-basis formula.
    calc
      fderiv ℝ (problem.euclideanConstraint j.1) (WithLp.toLp 2 xStar)
          (dualActiveBasis i : EPoint) =
          inner ℝ (activeGrad j) (dualActiveBasis i : EPoint) := by
            symm
            change
              inner ℝ
                  (gradient (problem.euclideanConstraint j.1) (WithLp.toLp 2 xStar))
                  (dualActiveBasis i : EPoint) =
                fderiv ℝ (problem.euclideanConstraint j.1) (WithLp.toLp 2 xStar)
                  (dualActiveBasis i : EPoint)
            exact _root_.inner_gradient_left
      _ = inner ℝ (dualActiveBasis i : EPoint) (activeGrad j) := by
            simpa using (real_inner_comm (activeGrad j) (dualActiveBasis i : EPoint)).symm
      _ = inner ℝ (dualActiveBasis i) (activeBasis j) := by
            change
              inner ℝ (dualActiveBasis i : EPoint) (activeGrad j) =
                inner ℝ (dualActiveBasis i : EPoint) ((activeBasis j : activeSpan) : EPoint)
            rw [show ((activeBasis j : activeSpan) : EPoint) = activeGrad j by
              change
                (((Module.Basis.span hactive_grad_linearIndependent) j : activeSpan) : EPoint) =
                  activeGrad j
              exact Module.Basis.coe_span_apply hactive_grad_linearIndependent j]
      _ = ((activeBasis.dualBasis i).toContinuousLinearMap) (activeBasis j) := by
            change
              inner ℝ
                  (((InnerProductSpace.toDual ℝ activeSpan).symm
                      ((activeBasis.dualBasis i).toContinuousLinearMap)) : activeSpan)
                  (activeBasis j) =
                ((activeBasis.dualBasis i).toContinuousLinearMap) (activeBasis j)
            exact InnerProductSpace.toDual_symm_apply
      _ = if j = i then 1 else 0 := by
            simpa using activeBasis.dualBasis_apply_self i j
  refine ⟨rightInverse, ?_⟩
  ext delta j
  -- Evaluate the composition coordinatewise and collapse the dual-basis expansion.
  change
    fderiv ℝ (problem.euclideanConstraint j.1) (WithLp.toLp 2 xStar)
        (rightInverseLin delta) = delta j
  rw [show rightInverseLin delta = ∑ i, delta i • (dualActiveBasis i : EPoint) by
    simp [rightInverseLin, Fintype.linearCombination_apply]]
  rw [map_sum]
  simp_rw [map_smul, hdual_coordinate, smul_eq_mul, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    simp [hij.symm]
  · intro hj
    exact False.elim (hj (Finset.mem_univ j))

/-- Helper for the LICQ-to-CQ development: applying the saved Euclidean LICQ right inverse recovers
each active derivative coordinate exactly. -/
lemma activeEuclideanConstraintDerivative_rightInverse_apply
    (problem : ConstrainedOptimizationProblem n m E I) (xStar : Point)
    (rightInverse :
      ({i // i ∈ problem.activeConstraintIndexSet xStar} → ℝ) →L[ℝ] EPoint)
    (hRightInverse :
      (ContinuousLinearMap.pi fun j : {i // i ∈ problem.activeConstraintIndexSet xStar} ↦
          fderiv ℝ (problem.euclideanConstraint j.1) (WithLp.toLp 2 xStar)).comp rightInverse =
        ContinuousLinearMap.id ℝ ({i // i ∈ problem.activeConstraintIndexSet xStar} → ℝ)) :
    ∀ u : ({i // i ∈ problem.activeConstraintIndexSet xStar} → ℝ),
      ∀ j : {i // i ∈ problem.activeConstraintIndexSet xStar},
        fderiv ℝ (problem.euclideanConstraint j.1) (WithLp.toLp 2 xStar)
          (rightInverse u) = u j := by
  intro u j
  -- Read the `j`th coordinate of the saved right-inverse identity.
  have hApply :
      ((ContinuousLinearMap.pi fun j : {i // i ∈ problem.activeConstraintIndexSet xStar} ↦
            fderiv ℝ (problem.euclideanConstraint j.1) (WithLp.toLp 2 xStar)).comp
              rightInverse) u j =
        (ContinuousLinearMap.id ℝ ({i // i ∈ problem.activeConstraintIndexSet xStar} → ℝ)) u j := by
    exact congrArg
      (fun T :
        ({i // i ∈ problem.activeConstraintIndexSet xStar} → ℝ) →L[ℝ]
          ({i // i ∈ problem.activeConstraintIndexSet xStar} → ℝ) ↦ T u j)
      hRightInverse
  simpa [ContinuousLinearMap.pi_apply] using hApply

/-- Helper for the LICQ-to-CQ development: the Euclidean active derivative has full range under
LICQ. This is the linear-algebra input for the inverse-function chart used in the hard inclusion. -/
lemma activeEuclideanConstraintDerivative_range_eq_top_of_licq
    (problem : ConstrainedOptimizationProblem n m E I) (xStar : Point)
    (h_licq : problem.LicqAt xStar) :
    (ContinuousLinearMap.pi
      fun j : {i // i ∈ problem.activeConstraintIndexSet xStar} ↦
        fderiv ℝ (problem.euclideanConstraint j.1) (WithLp.toLp 2 xStar)).range = ⊤ := by
  rcases activeEuclideanConstraintDerivative_hasRightInverse_of_licq problem xStar h_licq with
    ⟨rightInverse, hRightInverse⟩
  refine LinearMap.range_eq_top.2 ?_
  intro u
  refine ⟨rightInverse u, ?_⟩
  -- Compare the active derivative image with `u` coordinatewise through the right inverse.
  ext j
  exact
    activeEuclideanConstraintDerivative_rightInverse_apply
      problem xStar rightInverse hRightInverse u j

/-- Helper for the LICQ-to-CQ development: the Euclidean transport of a constraint is the original
constraint precomposed with `WithLp.ofLp`. -/
lemma euclideanConstraint_eq_comp_ofLp
    (problem : ConstrainedOptimizationProblem n m E I) (i : Fin m) :
    problem.euclideanConstraint i = problem.constraint i ∘ WithLp.ofLp := by
  rfl

/-- Helper for the LICQ-to-CQ development: every active constraint vanishes at a feasible base
point. -/
lemma constraint_eq_zero_of_mem_activeConstraintIndexSet
    (problem : ConstrainedOptimizationProblem n m E I) (xStar : Point)
    (hxStar : xStar ∈ problem) {i : Fin m}
    (hi : i ∈ problem.activeConstraintIndexSet xStar) :
    problem.constraint i xStar = 0 := by
  -- Unpack the active-set membership into the equality or active-inequality case.
  rcases (problem.mem_activeConstraintIndexSet_iff xStar i).1 hi with hi_eq | hi_ineq
  · exact (problem.mem_iff xStar).1 hxStar |>.1 i hi_eq
  · exact hi_ineq.2

/-- Helper for the LICQ-to-CQ development: `C¹` regularity of a source constraint transports to
strict differentiability of its Euclidean owner spelling. -/
lemma euclideanConstraint_hasStrictFDerivAt_of_contDiffAt
    (problem : ConstrainedOptimizationProblem n m E I) (xStar : Point) (i : Fin m)
    (h_constraint_contDiff : ContDiffAt ℝ 1 (problem.constraint i) xStar) :
    HasStrictFDerivAt
      (problem.euclideanConstraint i)
      (fderiv ℝ (problem.euclideanConstraint i) (WithLp.toLp 2 xStar))
      (WithLp.toLp 2 xStar) := by
  -- Compose the source `C¹` regularity with the Euclidean coordinate equivalence.
  have hcontDiffEuclidean :
      ContDiffAt ℝ 1 (problem.euclideanConstraint i) (WithLp.toLp 2 xStar) := by
    simpa [problem.euclideanConstraint_eq] using
      h_constraint_contDiff.comp (WithLp.toLp 2 xStar)
        (ContinuousLinearEquiv.contDiff (EuclideanSpace.equiv (Fin n) ℝ)).contDiffAt
  -- `C¹` regularity at the base point upgrades to the strict derivative used by the IFT.
  simpa using hcontDiffEuclidean.hasStrictFDerivAt

/-- Helper for the LICQ-to-CQ development: the active Euclidean constraint map has the strict
derivative obtained by collecting the active Fréchet derivatives coordinatewise. -/
lemma activeEuclideanConstraintMap_hasStrictFDerivAt
    (problem : ConstrainedOptimizationProblem n m E I) (xStar : Point)
    (h_activeConstraintContDiff : problem.HasActiveConstraintContDiffAt xStar) :
    let Active := {i // i ∈ problem.activeConstraintIndexSet xStar}
    let activeMap : EPoint → Active → ℝ := fun xE j ↦ problem.euclideanConstraint j.1 xE
    let activeDeriv : EPoint →L[ℝ] (Active → ℝ) :=
      ContinuousLinearMap.pi fun j : Active ↦
        fderiv ℝ (problem.euclideanConstraint j.1) (WithLp.toLp 2 xStar)
    HasStrictFDerivAt activeMap activeDeriv (WithLp.toLp 2 xStar) := by
  -- The active map is a finite coordinate family, so strict differentiability is coordinatewise.
  refine (hasStrictFDerivAt_pi.2 ?_)
  intro j
  -- Transport the source `C¹` hypothesis to the exact Euclidean owner spelling used here.
  exact
    problem.euclideanConstraint_hasStrictFDerivAt_of_contDiffAt xStar j.1
      (h_activeConstraintContDiff.contDiffAt_of_mem j.2)

/-- Helper for the LICQ-to-CQ development: every inactive inequality remains strictly feasible on a
small closed ball around `xStar`. -/
lemma inactiveConstraints_pos_on_smallBall
    (problem : ConstrainedOptimizationProblem n m E I) (xStar : Point)
    (hxStar : xStar ∈ problem)
    (h_constraints : problem.HasConstraintGradientsAt xStar) :
    ∃ ρ > 0, ∀ ⦃x : Point⦄, x ∈ Metric.closedBall xStar ρ →
      ∀ ⦃i : Fin m⦄, i ∈ problem.ineqIndices →
        i ∉ problem.activeConstraintIndexSet xStar →
        0 < problem.constraint i x := by
  classical
  have h_radius :
      ∀ i : Fin m, i ∈ problem.ineqIndices →
        i ∉ problem.activeConstraintIndexSet xStar →
        ∃ ρi > 0, ∀ ⦃x : Point⦄, x ∈ Metric.closedBall xStar ρi →
          0 < problem.constraint i x := by
    intro i hi_ineq hi_not_active
    have hpos :
        0 < problem.constraint i xStar :=
      (problem.not_mem_activeConstraintIndexSet_iff hxStar i).1 hi_not_active |>.2
    have hcont : ContinuousAt (problem.constraint i) xStar := by
      exact (h_constraints.differentiableAt i).continuousAt
    have hpos_event :
        ∀ᶠ x in nhds xStar, 0 < problem.constraint i x :=
      hcont (lt_mem_nhds hpos)
    rcases Metric.mem_nhds_iff.mp hpos_event with ⟨ρi, hρi_pos, hρi_ball⟩
    refine ⟨ρi / 2, by positivity, ?_⟩
    intro x hx
    have hxdist : dist x xStar ≤ ρi / 2 := Metric.mem_closedBall.1 hx
    have hxball : x ∈ Metric.ball xStar ρi := by
      refine Metric.mem_ball.2 ?_
      linarith
    exact hρi_ball hxball
  let radius : Fin m → ℝ := fun i ↦
    if h : i ∈ problem.ineqIndices ∧ i ∉ problem.activeConstraintIndexSet xStar then
      Classical.choose (h_radius i h.1 h.2)
    else
      1
  have hradius_pos : ∀ i : Fin m, 0 < radius i := by
    intro i
    by_cases hi : i ∈ problem.ineqIndices ∧ i ∉ problem.activeConstraintIndexSet xStar
    · simpa [radius, hi] using (Classical.choose_spec (h_radius i hi.1 hi.2)).1
    · simp [radius, hi]
  have hradius_mem :
      ∀ {i : Fin m}, i ∈ problem.ineqIndices →
        i ∉ problem.activeConstraintIndexSet xStar →
        ∀ {x : Point}, x ∈ Metric.closedBall xStar (radius i) →
          0 < problem.constraint i x := by
    intro i hi_ineq hi_not_active x hx
    have hi' : i ∈ problem.ineqIndices ∧ i ∉ problem.activeConstraintIndexSet xStar :=
      ⟨hi_ineq, hi_not_active⟩
    have hx' :
        x ∈ Metric.closedBall xStar
          (Classical.choose (h_radius i hi_ineq hi_not_active)) := by
      simpa [radius, hi'] using hx
    exact (Classical.choose_spec (h_radius i hi_ineq hi_not_active)).2 hx'
  let inactive : Finset (Fin m) :=
    Finset.univ.filter
      (fun i ↦ i ∈ problem.ineqIndices ∧ i ∉ problem.activeConstraintIndexSet xStar)
  let radii : Finset ℝ := insert 1 (inactive.image radius)
  let ρ : ℝ := radii.min' (by simp [radii])
  have hρ_pos : 0 < ρ := by
    -- The inserted radius `1` keeps the minimum positive even when no inactive inequality exists.
    rw [show ρ = radii.min' (by simp [radii]) by rfl, Finset.lt_min'_iff]
    intro y hy
    rcases Finset.mem_insert.1 hy with rfl | hy
    · norm_num
    · rcases Finset.mem_image.1 hy with ⟨i, hi_mem, rfl⟩
      exact hradius_pos i
  refine ⟨ρ, hρ_pos, ?_⟩
  intro x hx i hi_ineq hi_not_active
  have hi_mem : i ∈ inactive := by
    exact Finset.mem_filter.2 ⟨Finset.mem_univ i, hi_ineq, hi_not_active⟩
  have hρ_le : ρ ≤ radius i := by
    exact Finset.min'_le radii (radius i) <|
      Finset.mem_insert.2 <| Or.inr <| Finset.mem_image.2 ⟨i, hi_mem, rfl⟩
  exact hradius_mem hi_ineq hi_not_active (Metric.mem_closedBall.2 (le_trans hx hρ_le))

/-- Helper for the LICQ-to-CQ development: `WithLp.ofLp` transports a scaled Euclidean displacement
to the corresponding point-space scaled displacement. -/
lemma ofLp_smul_sub
    (a : ℝ) (xE yE : EPoint) :
    (a • (xE - yE)).ofLp = a • (xE.ofLp - yE.ofLp) := by
  -- Compare both sides coordinatewise in the ambient `Fin n → ℝ` model.
  ext i
  simp [Pi.sub_apply]

/-- Construct a curve in the feasible set in any linearized feasible direction.
Strict differentiability is used only for the active constraints. -/
theorem mem_posTangentConeAt_of_mem_linearized_of_licq_of_inactive
    (problem : ConstrainedOptimizationProblem n m E I) (xStar d : Point)
    (hxStar : xStar ∈ problem)
    (hi : problem.InactiveFeasibleNear xStar)
    (ha : ∀ i ∈ problem.activeConstraintIndexSet xStar,
      HasStrictFDerivAt (problem.euclideanConstraint i)
        (fderiv ℝ (problem.euclideanConstraint i) (WithLp.toLp 2 xStar))
        (WithLp.toLp 2 xStar))
    (h_licq : problem.LicqAt xStar)
    (hd : d ∈ problem.linearizedFeasibleDirectionSet xStar) :
    d ∈ posTangentConeAt problem.feasibleSet xStar := by
  classical
  rw [problem.mem_linearizedFeasibleDirectionSet_iff_explicit] at hd
  rcases hd with ⟨_, _, h_eq, h_activeIneq⟩
  let Active := {i // i ∈ problem.activeConstraintIndexSet xStar}
  letI : Fintype Active := inferInstance
  let xStarE : EPoint := WithLp.toLp 2 xStar
  let dE : EPoint := WithLp.toLp 2 d
  let activeMap : EPoint → Active → ℝ := fun xE j ↦ problem.euclideanConstraint j.1 xE
  let activeDeriv : EPoint →L[ℝ] (Active → ℝ) :=
    ContinuousLinearMap.pi fun j : Active ↦
      fderiv ℝ (problem.euclideanConstraint j.1) xStarE
  rcases activeEuclideanConstraintDerivative_hasRightInverse_of_licq problem xStar h_licq with
    ⟨rightInverse, hRightInverseEq⟩
  have hRightInverse :
      Function.RightInverse rightInverse activeDeriv := by
    intro u
    ext j
    exact
      activeEuclideanConstraintDerivative_rightInverse_apply
        problem xStar rightInverse hRightInverseEq u j
  let splitEquiv : EPoint ≃L[ℝ] (Active → ℝ) × activeDeriv.ker :=
    ContinuousLinearEquiv.equivOfRightInverse activeDeriv rightInverse hRightInverse
  let coordMap : EPoint → (Active → ℝ) × activeDeriv.ker :=
    fun xE ↦
      (activeMap xE, activeDeriv.projKerOfRightInverse rightInverse hRightInverse xE)
  have hcoordMap_strict :
      HasStrictFDerivAt coordMap
        (splitEquiv : EPoint →L[ℝ] ((Active → ℝ) × activeDeriv.ker)) xStarE := by
    have hactiveMap :
        HasStrictFDerivAt activeMap activeDeriv xStarE := by
      -- Rebuild the active-map derivative in the local theorem spelling.
      refine (hasStrictFDerivAt_pi.2 ?_)
      intro j
      exact ha j.1 j.2
    have hkernelProj :
        HasStrictFDerivAt
          (fun xE ↦ activeDeriv.projKerOfRightInverse rightInverse hRightInverse xE)
          (activeDeriv.projKerOfRightInverse rightInverse hRightInverse)
          xStarE := by
      -- The kernel projection term is linear, so its strict derivative is itself.
      exact
        (activeDeriv.projKerOfRightInverse rightInverse hRightInverse).hasStrictFDerivAt
    -- The split chart derivative is exactly the product of the two component derivatives.
    change HasStrictFDerivAt coordMap
      (activeDeriv.prod (activeDeriv.projKerOfRightInverse rightInverse hRightInverse))
      xStarE
    simpa [coordMap] using hactiveMap.prodMk hkernelProj
  obtain ⟨ρInactive, hρInactive_pos, hInactiveBall⟩ := hi.on_closedBall
  let localInv : ((Active → ℝ) × activeDeriv.ker) → EPoint :=
    hcoordMap_strict.localInverse coordMap
  let ray : ℝ → (Active → ℝ) × activeDeriv.ker :=
    fun t ↦ coordMap xStarE + t • splitEquiv dE
  let raySolution : ℝ → EPoint := localInv ∘ ray
  have hray_zero : ray 0 = coordMap xStarE := by
    simp [ray]
  have hraySolution_zero : raySolution 0 = xStarE := by
    -- The local inverse fixes the base image of the split chart.
    change localInv (ray 0) = xStarE
    rw [hray_zero]
    exact hcoordMap_strict.localInverse_apply_image
  have hActiveCoord :
      ∀ {xE : EPoint} {t : ℝ},
        coordMap xE = coordMap xStarE + t • splitEquiv dE →
          ∀ j : Active,
            problem.euclideanConstraint j.1 xE =
              t * problem.linearizedConstraintPairing xStar d j.1 := by
    intro xE t hcoord j
    -- Read the active constraint value from the first coordinate of the split chart.
    have hcoordEval :
        problem.euclideanConstraint j.1 xE =
          problem.euclideanConstraint j.1 xStarE + t * ((splitEquiv dE).1 j) := by
      have hfst := congrArg Prod.fst hcoord
      have hEval := congrArg (fun u : Active → ℝ ↦ u j) hfst
      simpa [coordMap, activeMap, Pi.add_apply, Pi.smul_apply, smul_eq_mul] using hEval
    have hbase_zero :
        problem.euclideanConstraint j.1 xStarE = 0 := by
      -- Active constraints vanish at the feasible base point.
      change problem.constraint j.1 xStar = 0
      exact
        problem.constraint_eq_zero_of_mem_activeConstraintIndexSet
          xStar hxStar j.property
    have hsplit :
        (splitEquiv dE).1 j = activeDeriv dE j := by
      -- The first component of the split equivalence is the active derivative.
      change
        (ContinuousLinearEquiv.equivOfRightInverse activeDeriv rightInverse hRightInverse dE).1 j =
          activeDeriv dE j
      exact
        congrArg
          (fun u : Active → ℝ ↦ u j)
          (ContinuousLinearEquiv.fst_equivOfRightInverse
            activeDeriv rightInverse hRightInverse dE)
    calc
      problem.euclideanConstraint j.1 xE
          = problem.euclideanConstraint j.1 xStarE + t * ((splitEquiv dE).1 j) :=
            hcoordEval
      _ = t * ((splitEquiv dE).1 j) := by rw [hbase_zero, zero_add]
      _ = t * activeDeriv dE j := by rw [hsplit]
      _ =
          t *
            fderiv ℝ (problem.euclideanConstraint j.1) (WithLp.toLp 2 xStar)
              (WithLp.toLp 2 d) := by
            rfl
      _ = t * problem.linearizedConstraintPairing xStar d j.1 := by
            rw [problem.linearizedConstraintPairing_eq_euclideanConstraint xStar d j.1]
  have hray_hasDerivAt :
      HasDerivAt ray (splitEquiv dE) 0 := by
    -- The affine split ray has derivative `splitEquiv dE` at the origin.
    simpa [ray, one_smul] using
      ((((hasDerivAt_id (0 : ℝ)).smul_const (splitEquiv dE)).const_add
        (coordMap xStarE)))
  have hraySolution_hasDerivAt :
      HasDerivAt raySolution dE 0 := by
    -- Compose the local inverse derivative with the affine split ray.
    have hLocalInv :
        HasFDerivAt localInv
          (splitEquiv.symm : ((Active → ℝ) × activeDeriv.ker) →L[ℝ] EPoint)
          (coordMap xStarE) := by
      exact
        hcoordMap_strict.to_localInverse.hasFDerivAt
    simpa [raySolution, Function.comp] using
      (hLocalInv.comp_hasDerivAt_of_eq (0 : ℝ) hray_hasDerivAt hray_zero.symm)
  let delta : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
  have hdelta_pos : ∀ k, 0 < delta k := by
    intro k
    positivity
  have hdelta_tendsto : Tendsto delta atTop (nhds (0 : ℝ)) := by
    exact tendsto_one_div_add_atTop_nhds_zero_nat
  have hdelta_tendsto_right :
      Tendsto delta atTop (nhdsWithin (0 : ℝ) (Set.Ioi 0)) := by
    -- The canonical step sizes stay positive while tending to `0`.
    exact
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within delta
        hdelta_tendsto
        (Filter.Eventually.of_forall fun k ↦ hdelta_pos k)
  have hRayTendsto : Tendsto ray (nhds (0 : ℝ)) (nhds (coordMap xStarE)) := by
    -- The affine split ray converges to the base chart point at `t = 0`.
    simpa [hray_zero] using hray_hasDerivAt.continuousAt.tendsto
  have hRayRightInvNear :
      ∀ᶠ t in nhds (0 : ℝ), coordMap (raySolution t) = ray t := by
    -- Pull the right-inverse statement back along the affine split ray.
    exact
      hRayTendsto.eventually <|
        hcoordMap_strict.eventually_right_inverse
  have hLocalInvPointTendsto :
      Tendsto (fun y : ((Active → ℝ) × activeDeriv.ker) ↦ (localInv y).ofLp)
        (nhds (coordMap xStarE)) (nhds xStar) := by
    -- Transport the local inverse back from `EPoint` to the source point space.
    have hLocalInvTendsto :
        Tendsto localInv (nhds (coordMap xStarE)) (nhds xStarE) := by
      exact
        hcoordMap_strict.localInverse_tendsto
    have hofLpCont : Continuous fun xE : EPoint ↦ xE.ofLp := by
      change Continuous (@WithLp.ofLp 2 (Fin n → ℝ))
      exact continuous_induced_dom
    have hofLpTendsto :
        Tendsto (@WithLp.ofLp 2 (Fin n → ℝ)) (nhds xStarE) (nhds xStar) := by
      simpa [xStarE] using hofLpCont.continuousAt.tendsto
    exact hofLpTendsto.comp hLocalInvTendsto
  have hRayBallNear :
      ∀ᶠ t in nhds (0 : ℝ), (raySolution t).ofLp ∈ Metric.closedBall xStar ρInactive := by
    -- The local inverse stays in the inactive-feasibility closed ball near the base point.
    have hBallMem : Metric.closedBall xStar ρInactive ∈ nhds xStar :=
      Metric.closedBall_mem_nhds xStar hρInactive_pos
    exact
      hRayTendsto.eventually <|
        hLocalInvPointTendsto hBallMem
  have hRayRightInvTail :
      ∀ᶠ k in atTop, coordMap (raySolution (delta k)) = ray (delta k) := by
    exact hdelta_tendsto.eventually hRayRightInvNear
  have hRayBallTail :
      ∀ᶠ k in atTop, (raySolution (delta k)).ofLp ∈ Metric.closedBall xStar ρInactive := by
    exact hdelta_tendsto.eventually hRayBallNear
  have hTail :
      ∀ᶠ k in atTop,
        coordMap (raySolution (delta k)) = ray (delta k) ∧
          (raySolution (delta k)).ofLp ∈ Metric.closedBall xStar ρInactive := by
    exact hRayRightInvTail.and hRayBallTail
  rw [Filter.eventually_atTop] at hTail
  rcases hTail with ⟨N, hTail⟩
  let xSeq : ℕ → Point :=
    fun k ↦ if k < N then xStar else (raySolution (delta k)).ofLp
  let dSeq : ℕ → Point :=
    fun k ↦ (delta k)⁻¹ • (xSeq k - xStar)
  have hFeasibleSeq : ∀ k, xStar + delta k • dSeq k ∈ problem.feasibleSet := by
    intro k
    by_cases hk : k < N
    · -- Freeze the finite prefix at the base point to satisfy feasibility trivially.
      simpa [xSeq, dSeq, hk, problem.feasibleSet_eq_setOf_mem] using hxStar
    · have hkTail := hTail k (le_of_not_gt hk)
      have hcoordk : coordMap (raySolution (delta k)) = ray (delta k) := hkTail.1
      have hballk : (raySolution (delta k)).ofLp ∈ Metric.closedBall xStar ρInactive := hkTail.2
      have hdelta_ne : delta k ≠ 0 := ne_of_gt (hdelta_pos k)
      have hstep :
          xStar + delta k • dSeq k = (raySolution (delta k)).ofLp := by
        -- The normalized displacement reconstructs the sampled feasible point.
        calc
          xStar + delta k • dSeq k
              = xStar + delta k • ((delta k)⁻¹ • ((raySolution (delta k)).ofLp - xStar)) := by
                  simp [dSeq, xSeq, hk]
          _ = xStar + (delta k * (delta k)⁻¹) • ((raySolution (delta k)).ofLp - xStar) := by
                rw [smul_smul]
          _ = xStar + ((raySolution (delta k)).ofLp - xStar) := by
                rw [mul_inv_cancel₀ hdelta_ne, one_smul]
          _ = (raySolution (delta k)).ofLp := by
                simp [sub_eq_add_neg]
      -- Check equality constraints, active inequalities, and inactive inequalities separately.
      rw [hstep, problem.feasibleSet_eq_setOf_mem, Set.mem_setOf_eq, problem.mem_iff]
      constructor
      · intro i hi_eq
        have hi_active :
            i ∈ problem.activeConstraintIndexSet xStar :=
          (problem.mem_activeConstraintIndexSet_iff xStar i).2 (Or.inl hi_eq)
        let j : Active := ⟨i, hi_active⟩
        have hValue :
            problem.euclideanConstraint i (raySolution (delta k)) =
              delta k * problem.linearizedConstraintPairing xStar d i :=
          hActiveCoord hcoordk j
        change problem.euclideanConstraint i (raySolution (delta k)) = 0
        rw [hValue, h_eq i hi_eq, mul_zero]
      · intro i hi_ineq
        by_cases hi_active : i ∈ problem.activeConstraintIndexSet xStar
        · have hi_not_eq : i ∉ problem.eqIndices := by
            have hdisj : Disjoint problem.eqIndices problem.ineqIndices := by
              simpa [ConstrainedOptimizationProblem.eqIndices,
                ConstrainedOptimizationProblem.ineqIndices] using
                problem.eqIndices_disjoint_ineqIndices
            exact Set.disjoint_right.mp hdisj hi_ineq
          have hi_activeIneq : i ∈ problem.activeIneqIndexSet xStar := by
            rcases (problem.mem_activeConstraintIndexSet_iff xStar i).1 hi_active with hi_eq | hi'
            · exact False.elim (hi_not_eq hi_eq)
            · exact hi'
          let j : Active := ⟨i, hi_active⟩
          have hValue :
              problem.euclideanConstraint i (raySolution (delta k)) =
                delta k * problem.linearizedConstraintPairing xStar d i :=
            hActiveCoord hcoordk j
          change 0 ≤ problem.euclideanConstraint i (raySolution (delta k))
          rw [hValue]
          exact mul_nonneg (hdelta_pos k).le (h_activeIneq i hi_activeIneq)
        · exact hInactiveBall hballk hi_ineq hi_active
  have hTailSlope :
      Tendsto (fun k ↦ (delta k)⁻¹ • (raySolution (delta k) - xStarE))
        atTop (nhds dE) := by
    -- The scalar-ray derivative gives the normalized Euclidean displacement limit on the
    -- right-hand neighborhood of `0`, and the sampled positive step sizes stay in that filter.
    have hSlopeRight :
        Tendsto (fun t : ℝ ↦ t⁻¹ • (raySolution t - xStarE))
          (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds dE) := by
      simpa [hraySolution_zero] using hraySolution_hasDerivAt.tendsto_slope_zero_right
    exact hSlopeRight.comp hdelta_tendsto_right
  have hTailPoint :
      Tendsto (fun k ↦ ((delta k)⁻¹ • (raySolution (delta k) - xStarE)).ofLp)
        atTop (nhds d) := by
    -- Transport the Euclidean slope limit back to the original point space with `WithLp.ofLp`.
    have hofLpCont : Continuous fun xE : EPoint ↦ xE.ofLp := by
      change Continuous (@WithLp.ofLp 2 Point)
      exact continuous_induced_dom
    have hofLpTendsto :
        Tendsto (fun xE : EPoint ↦ xE.ofLp) (nhds dE) (nhds d) := by
      simpa [dE] using hofLpCont.continuousAt.tendsto
    exact hofLpTendsto.comp hTailSlope
  have hDSeqEq :
      ∀ᶠ k in atTop,
        dSeq k = ((delta k)⁻¹ • (raySolution (delta k) - xStarE)).ofLp := by
    rw [Filter.eventually_atTop]
    refine ⟨N, ?_⟩
    intro k hk
    have hk' : ¬ k < N := not_lt.mpr hk
    -- Past the frozen prefix, `dSeq` is exactly the transported Euclidean slope sequence.
    change (delta k)⁻¹ • (xSeq k - xStar) =
      ((delta k)⁻¹ • (raySolution (delta k) - xStarE)).ofLp
    change
      (delta k)⁻¹ • ((if k < N then xStar else (raySolution (delta k)).ofLp) - xStar) =
        ((delta k)⁻¹ • (raySolution (delta k) - xStarE)).ofLp
    simp [hk', xStarE]
  have hDSeqTendsto : Tendsto dSeq atTop (nhds d) := by
    -- Replace the finite frozen prefix by the tail expression without changing the limit.
    exact Tendsto.congr' (Filter.EventuallyEq.symm hDSeqEq) hTailPoint
  -- The sampled feasible sequence now matches the canonical sequential criterion for
  -- `posTangentConeAt`.
  exact
    (mem_posTangentConeAt_iff_exists_seq_pos).2
      ⟨dSeq, delta, hdelta_pos, hFeasibleSeq, hDSeqTendsto, hdelta_tendsto⟩

/-- Helper for the LICQ-to-CQ development: a nonzero linearized feasible direction belongs to the
positive tangent cone once the LICQ inverse-function chart is constructed. -/
theorem mem_posTangentConeAt_of_mem_linearized_of_ne_of_licq
    (problem : ConstrainedOptimizationProblem n m E I) (xStar d : Point)
    (hxStar : xStar ∈ problem)
    (hSetup : problem.ConstraintQualificationSetupAt xStar)
    (h_licq : problem.LicqAt xStar)
    (hd : d ∈ problem.linearizedFeasibleDirectionSet xStar) (_hd_ne : d ≠ 0) :
    d ∈ posTangentConeAt problem.feasibleSet xStar := by
  exact problem.mem_posTangentConeAt_of_mem_linearized_of_licq_of_inactive xStar d hxStar
    (problem.inactiveFeasibleNear_of_gradients xStar hxStar hSetup.hasConstraintGradientsAt)
    (fun j hj => problem.euclideanConstraint_hasStrictFDerivAt_of_contDiffAt xStar j
      (hSetup.activeConstraintContDiffAt j hj)) h_licq hd

/-- Under LICQ, it suffices that the inactive inequalities stay feasible
near the point and that each active constraint have a strict derivative. -/
theorem constraintQualificationAt_of_licqAt_of_inactive
    (problem : ConstrainedOptimizationProblem n m E I) (xStar : Point)
    (hxStar : xStar ∈ problem)
    (hi : problem.InactiveFeasibleNear xStar)
    (ha : ∀ i ∈ problem.activeConstraintIndexSet xStar,
      HasStrictFDerivAt (problem.euclideanConstraint i)
        (fderiv ℝ (problem.euclideanConstraint i) (WithLp.toLp 2 xStar))
        (WithLp.toLp 2 xStar))
    (h_licq : problem.LicqAt xStar) :
    problem.ConstraintQualificationAt xStar := by
  rw [problem.constraintQualificationAt_iff]
  exact Set.Subset.antisymm
    (sequentialFeasibleDirections_subset_linearizedFeasibleDirectionSet problem xStar hxStar
      h_licq.hasActiveConstraintGradientsAt)
    (fun d hd => problem.mem_posTangentConeAt_of_mem_linearized_of_licq_of_inactive xStar d
      hxStar hi ha h_licq hd)

/-- Strengthened helper for the Chapter 8 LICQ-to-CQ bridge. The local regularity premise is made
explicit because the source proof uses an implicit-function argument and local feasibility
preservation for inactive inequalities, so `hSetup` packages both pointwise differentiability of
all constraints and pointwise `C¹` regularity of the active system. -/
theorem constraintQualificationAt_of_licqAt_of_setup
    (problem : ConstrainedOptimizationProblem n m E I) (xStar : Point)
    (hxStar : xStar ∈ problem)
    (hSetup : problem.ConstraintQualificationSetupAt xStar)
    (h_licq : problem.LicqAt xStar) :
    problem.ConstraintQualificationAt xStar := by
  exact problem.constraintQualificationAt_of_licqAt_of_inactive xStar hxStar
    (problem.inactiveFeasibleNear_of_gradients xStar hxStar hSetup.hasConstraintGradientsAt)
    (fun j hj => problem.euclideanConstraint_hasStrictFDerivAt_of_contDiffAt xStar j
      (hSetup.activeConstraintContDiffAt j hj)) h_licq

/-- Theorem 8 2 11: if `xStar` is a feasible point of `problem`, every constraint of
`problem` is differentiable at `xStar`, every active constraint is pointwise `C¹` at `xStar`,
and LICQ holds at `xStar`, then the Chapter 8 constraint qualification `(8.2.19)` holds at
`xStar`.
These explicit regularity premises are the concrete hidden assumptions used by the source proof's
implicit-function argument and inactive-constraint feasibility step. -/
theorem constraintQualificationAt_of_licqAt
    (problem : ConstrainedOptimizationProblem n m E I) (xStar : Point)
    (hxStar : xStar ∈ problem)
    (h_constraints : problem.HasConstraintGradientsAt xStar)
    (h_activeConstraintContDiff : problem.HasActiveConstraintContDiffAt xStar)
    (h_licq : problem.LicqAt xStar)
    : problem.ConstraintQualificationAt xStar := by
  -- Package the explicit regularity hypotheses into the local setup owner used by the strengthened
  -- LICQ-to-CQ bridge.
  exact
    ConstrainedOptimizationProblem.constraintQualificationAt_of_licqAt_of_setup problem xStar hxStar
      ⟨h_constraints, h_activeConstraintContDiff⟩ h_licq

end ConstrainedOptimizationProblem

end Chapter08Theorem8211
