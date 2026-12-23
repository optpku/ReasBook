/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Order.Filter.Extr
import Mathlib.Topology.MetricSpace.HausdorffDistance
import SunYuanOptimizationTheoryMethods.Chapter14.Algorithm_14_3_1
import SunYuanOptimizationTheoryMethods.Chapter14.Lemma_14_3_2
import ReasLib.Analysis.Convex.Subdifferential.Gap
import Mathlib.Tactic.Recall

noncomputable section

section

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

open Filter Metric

namespace SubgradientMethod

/-- `method.HasConstantStepSize α` means that the Algorithm 14.3.1 execution `method` uses the
same positive stepsize `α` at every stage `k ≥ 1`. -/
def HasConstantStepSize (method : SubgradientMethod E) (α : ℝ) : Prop :=
  ∀ k : ℕ, 1 ≤ k → method.stepSize k = α

/-- Unfolding `method.HasConstantStepSize α` gives the constant-stepsize condition for all
stages `k ≥ 1`. -/
theorem hasConstantStepSize_iff
    (method : SubgradientMethod E) (α : ℝ) :
    method.HasConstantStepSize α ↔
      ∀ k : ℕ, 1 ≤ k → method.stepSize k = α :=
  Iff.rfl

/-- A constant stepsize in a subgradient-method execution is automatically positive because every
recorded stepsize of Algorithm 14.3.1 is positive. -/
theorem hasConstantStepSize_pos
    (method : SubgradientMethod E) {α : ℝ}
    (hα : method.HasConstantStepSize α) :
    0 < α := by
  simpa [hα 1 le_rfl] using method.stepSize_pos 1 le_rfl

#print axioms SubgradientMethod.HasConstantStepSize

end SubgradientMethod

/-- Helper for Chapter14 Theorem 14.3.3: any point of `S⋆[f]` attains the optimal value `f⋆[f]`.
-/
lemma optimalValue_eq_of_mem_optimalSolutionSet
    (f : E → ℝ) {x : E} (hx : x ∈ S⋆[f]) :
    f x = f⋆[f] := by
  -- Convert global optimality into the lower-bound description of the infimum of `range f`.
  rw [mem_optimalSolutionSet_iff, isMinOn_univ_iff] at hx
  have h_bddBelow : BddBelow (Set.range f) := ⟨f x, by
    rintro _ ⟨y, rfl⟩
    exact hx y⟩
  apply le_antisymm
  · refine le_csInf ⟨f x, ⟨x, rfl⟩⟩ ?_
    rintro _ ⟨y, rfl⟩
    exact hx y
  · simpa [optimalValue_eq_sInf_range] using
      (csInf_le h_bddBelow (show f x ∈ Set.range f by exact ⟨x, rfl⟩))

/-- Helper for Chapter14 Theorem 14.3.3: if `S⋆[f]` is nonempty, then `f⋆[f]` is a lower bound for
every objective value of `f`. -/
lemma optimalValue_le_of_nonempty_solution
    (f : E → ℝ) (h_solution : Set.Nonempty S⋆[f]) (z : E) :
    f⋆[f] ≤ f z := by
  -- Fix one minimizer and compare the infimum with the value at the target point `z`.
  rcases h_solution with ⟨xStar, hxStar⟩
  rw [mem_optimalSolutionSet_iff, isMinOn_univ_iff] at hxStar
  have h_bddBelow : BddBelow (Set.range f) := ⟨f xStar, by
    rintro _ ⟨y, rfl⟩
    exact hxStar y⟩
  simpa [optimalValue_eq_sInf_range] using
    (csInf_le h_bddBelow (show f z ∈ Set.range f by exact ⟨z, rfl⟩))

#check @_root_.objectiveGap_le_subgradientNorm_mul_dist
example (f : E → ℝ)
    (h_solution : Set.Nonempty S⋆[f])
    {z y : E} (hy : y ∈ S⋆[f]) {ξ : StrongDual ℝ E} (hξ : ξ ∈ subdifferentialAt f (z)) :
    f z - f⋆[f] ≤ ‖ξ‖ * ‖z - y‖ := by
  apply _root_.objectiveGap_le_subgradientNorm_mul_dist <;> assumption

#check @_root_.objectiveGap_le_subgradientNorm_mul_infDist
example (f : E → ℝ)
    (h_solution : Set.Nonempty S⋆[f])
    {z : E} {ξ : StrongDual ℝ E} (hξ : ξ ∈ subdifferentialAt f (z)) :
    f z - f⋆[f] ≤ ‖ξ‖ * infDist z (S⋆[f]) := by
  apply _root_.objectiveGap_le_subgradientNorm_mul_infDist <;> assumption

/-- Helper for Chapter14 Theorem 14.3.3: on a fixed `δ`-bad shell, an upper bound on subgradient
norms together with an error bound gives a uniform squared-distance drop after one normalized
subgradient step. -/
lemma norm_sq_subgradient_step_lt_sub_of_shell_bounds
    (f : E → ℝ)
    (h_solution : Set.Nonempty S⋆[f])
    {xStar z : E} {ξ : StrongDual ℝ E}
    (hxStar : xStar ∈ S⋆[f])
    (hξ : ξ ∈ subdifferentialAt f (z))
    {δ cBar cHat α : ℝ}
    (hδ : 0 < δ)
    (hcBar : 0 < cBar)
    (hcHat : 0 < cHat)
    (hgap : f⋆[f] + δ < f z)
    (h_norm : ‖ξ‖ ≤ cBar)
    (h_error : cHat * infDist z (S⋆[f]) ≤ f z - f⋆[f])
    (hα_pos : 0 < α)
    (hα_lt : α < 2 * cHat * δ / cBar ^ (2 : ℕ)) :
    ‖z + α • normalizedSubgradientDirection ξ - xStar‖ ^ 2 <
      ‖z - xStar‖ ^ 2 - α * (2 * cHat * δ / cBar ^ (2 : ℕ) - α) := by
  let gap : ℝ := f z - f⋆[f]
  have hgap_pos : δ < gap := by
    have hgap' : δ < f z - f⋆[f] := by
      linarith [hgap]
    simpa [gap] using hgap'
  have hgap_nonneg : 0 ≤ gap := by
    exact le_of_lt (lt_trans hδ hgap_pos)
  have hgap_le :
      gap ≤ ‖ξ‖ * infDist z (S⋆[f]) := by
    simpa [gap] using! objectiveGap_le_subgradientNorm_mul_infDist f h_solution hξ
  have hnorm_ne : ‖ξ‖ ≠ 0 := by
    intro hzero
    have : gap ≤ 0 := by simpa [hzero] using hgap_le
    linarith
  have hnorm_pos : 0 < ‖ξ‖ := lt_of_le_of_ne (norm_nonneg _) hnorm_ne.symm
  have hd_lower :
      δ / cBar < infDist z (S⋆[f]) := by
    have hδ_lt : δ < cBar * infDist z (S⋆[f]) := by
      have h1 : δ < ‖ξ‖ * infDist z (S⋆[f]) := lt_of_lt_of_le hgap_pos hgap_le
      exact lt_of_lt_of_le h1 (mul_le_mul_of_nonneg_right h_norm infDist_nonneg)
    have hδ_lt' : δ < infDist z (S⋆[f]) * cBar := by
      simpa [mul_comm] using hδ_lt
    exact (div_lt_iff₀ hcBar).2 hδ_lt'
  have hgap_lower : cHat * δ / cBar < gap := by
    calc
      cHat * δ / cBar = cHat * (δ / cBar) := by ring
      _ < cHat * infDist z (S⋆[f]) := by
        exact mul_lt_mul_of_pos_left hd_lower hcHat
      _ ≤ gap := h_error
  have hgap_mul : cHat * δ < gap * cBar := by
    exact (div_lt_iff₀ hcBar).1 hgap_lower
  have hratio_lower :
      2 * cHat * δ / cBar ^ (2 : ℕ) < 2 * gap / ‖ξ‖ := by
    have h_num :
        2 * cHat * δ * ‖ξ‖ < 2 * gap * cBar ^ (2 : ℕ) := by
      have h_le :
          2 * cHat * δ * ‖ξ‖ ≤ 2 * cHat * δ * cBar := by
        have hcoef_nonneg : 0 ≤ 2 * cHat * δ := by positivity
        simpa [mul_assoc, mul_left_comm, mul_comm] using
          mul_le_mul_of_nonneg_left h_norm hcoef_nonneg
      have h_lt :
          2 * cHat * δ * cBar < 2 * gap * cBar ^ (2 : ℕ) := by
        have hmul_lt :
            (2 * cBar) * (cHat * δ) < (2 * cBar) * (gap * cBar) := by
          exact mul_lt_mul_of_pos_left hgap_mul (by positivity)
        simpa [pow_two, mul_assoc, mul_left_comm, mul_comm] using hmul_lt
      exact lt_of_le_of_lt h_le h_lt
    have hcBar_ne : cBar ≠ 0 := ne_of_gt hcBar
    have hnorm_ne' : ‖ξ‖ ≠ 0 := ne_of_gt hnorm_pos
    field_simp [pow_two, hcBar_ne, hnorm_ne'] at h_num ⊢
    exact h_num
  have hxStar_eq : f xStar = f⋆[f] :=
    optimalValue_eq_of_mem_optimalSolutionSet f hxStar
  have h_subgrad :
      f xStar ≥ f z + ξ (xStar - z) :=
    (mem_subdifferentialAt_iff f z ξ).1 hξ xStar
  have h_eval_le :
      ξ (xStar - z) ≤ -gap := by
    dsimp [gap] at *
    rw [hxStar_eq] at h_subgrad
    linarith
  have hcoeff_nonneg : 0 ≤ 2 * α / ‖ξ‖ := by
    exact div_nonneg (mul_nonneg (by positivity) hα_pos.le) (norm_nonneg _)
  have hterm_lt :
      (2 * α / ‖ξ‖) * ξ (xStar - z) + α ^ 2 <
        -α * (2 * cHat * δ / cBar ^ (2 : ℕ) - α) := by
    have hmul :
        (2 * α / ‖ξ‖) * ξ (xStar - z) ≤
          (2 * α / ‖ξ‖) * (-gap) := by
      exact mul_le_mul_of_nonneg_left h_eval_le hcoeff_nonneg
    have hstrict :
        (2 * α / ‖ξ‖) * (-gap) + α ^ 2 <
          -α * (2 * cHat * δ / cBar ^ (2 : ℕ) - α) := by
      have hmul_lt :
          α * (2 * cHat * δ / cBar ^ (2 : ℕ)) <
            α * (2 * gap / ‖ξ‖) := by
        exact mul_lt_mul_of_pos_left hratio_lower hα_pos
      have hsub_lt :
          α ^ 2 - α * (2 * gap / ‖ξ‖) <
            α ^ 2 - α * (2 * cHat * δ / cBar ^ (2 : ℕ)) := by
        exact sub_lt_sub_left hmul_lt (α ^ 2)
      have hcalcLeft :
          (2 * α / ‖ξ‖) * (-gap) + α ^ 2 =
            α ^ 2 - α * (2 * gap / ‖ξ‖) := by
        field_simp [hnorm_ne]
        ring
      have hcalcRight :
          α ^ 2 - α * (2 * cHat * δ / cBar ^ (2 : ℕ)) =
            -α * (2 * cHat * δ / cBar ^ (2 : ℕ) - α) := by
        ring
      calc
        (2 * α / ‖ξ‖) * (-gap) + α ^ 2 = α ^ 2 - α * (2 * gap / ‖ξ‖) := hcalcLeft
        _ < α ^ 2 - α * (2 * cHat * δ / cBar ^ (2 : ℕ)) := hsub_lt
        _ = -α * (2 * cHat * δ / cBar ^ (2 : ℕ) - α) := hcalcRight
    have hsum :
        (2 * α / ‖ξ‖) * ξ (xStar - z) + α ^ 2 ≤
          (2 * α / ‖ξ‖) * (-gap) + α ^ 2 := by
      nlinarith [hmul]
    exact lt_of_le_of_lt hsum hstrict
  -- Expand the squared norm and then substitute the bad-shell scalar bound into the cross term.
  rw [norm_sq_subgradient_step_eq hnorm_pos α]
  calc
    ‖z - xStar‖ ^ 2 + (2 * α / ‖ξ‖) * ξ (xStar - z) + α ^ 2 <
        ‖z - xStar‖ ^ 2 + (-α * (2 * cHat * δ / cBar ^ (2 : ℕ) - α)) := by
          nlinarith [hterm_lt]
    _ = ‖z - xStar‖ ^ 2 - α * (2 * cHat * δ / cBar ^ (2 : ℕ) - α) := by
      ring

/-- Helper for Chapter14 Theorem 14.3.3: a real sequence that drops by one fixed positive amount
at every tail step cannot remain bounded below. -/
private lemma false_of_tailFixedDrop_against_bddBelow
    {u : ℕ → ℝ} {c : ℝ}
    (hc : 0 < c)
    (hLower : BddBelow (Set.range u))
    {N : ℕ}
    (hDrop : ∀ j ≥ N, c ≤ u j - u (j + 1)) :
    False := by
  rcases hLower with ⟨L, hL⟩
  have hTelescoping :
      ∀ t : ℕ, (t : ℝ) * c ≤ u N - u (N + t) := by
    intro t
    induction t with
    | zero =>
        simp
    | succ t iht =>
        have hStep : c ≤ u (N + t) - u (N + t + 1) :=
          hDrop (N + t) (Nat.le_add_right N t)
        have hStep' : c ≤ u (N + t) - u (N + (t + 1)) := by
          simpa [Nat.add_assoc] using hStep
        have hGoal :
            ((t : ℝ) * c + c) ≤ u N - u (N + (t + 1)) := by
          nlinarith [iht, hStep']
        simpa [Nat.cast_add, add_mul, one_mul, Nat.add_assoc, add_comm, add_left_comm,
          add_assoc] using hGoal
  rcases exists_nat_gt ((u N - L) / c) with ⟨t, ht⟩
  have ht' : u N - L < (t : ℝ) * c := by
    exact (div_lt_iff₀ hc).1 ht
  have hLowerTail : L ≤ u (N + t) := by
    exact hL ⟨N + t, rfl⟩
  have hTel := hTelescoping t
  nlinarith

/-- Helper for Chapter14 Theorem 14.3.3: the normalized negative subgradient direction has unit
norm whenever the chosen dual subgradient is nonzero. -/
lemma normalizedSubgradientDirection_norm_eq_one_of_norm_pos
    (ξ : StrongDual ℝ E) (hξ : 0 < ‖ξ‖) :
    ‖normalizedSubgradientDirection ξ‖ = 1 := by
  -- Expand the normalized direction and simplify the resulting norm directly.
  rw [normalizedSubgradientDirection_eq, norm_smul]
  simp only [Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg ξ)), norm_neg,
    LinearIsometryEquiv.norm_map]
  field_simp [ne_of_gt hξ]

/-- Helper for Chapter14 Theorem 14.3.3: evaluating a nonzero dual subgradient on its normalized
negative direction gives `-‖ξ‖`. -/
lemma subgradient_apply_normalizedSubgradientDirection_eq_neg_norm
    (ξ : StrongDual ℝ E) (hξ : 0 < ‖ξ‖) :
    ξ (normalizedSubgradientDirection ξ) = -‖ξ‖ := by
  let v : E := (InnerProductSpace.toDual ℝ E).symm ξ
  have hv_norm : ‖v‖ = ‖ξ‖ := by
    simpa [v] using
      (LinearIsometryEquiv.norm_map (InnerProductSpace.toDual ℝ E).symm ξ)
  -- Rewrite the evaluation through the Riesz representative and collapse the scalar factor.
  rw [normalizedSubgradientDirection_eq, map_smul]
  calc
    (-((‖ξ‖ : ℝ)⁻¹)) * ξ v = (-((‖ξ‖ : ℝ)⁻¹)) * inner ℝ v v := by
      rw [real_inner_comm, InnerProductSpace.toDual_symm_apply]
    _ = (-((‖ξ‖ : ℝ)⁻¹)) * ‖ξ‖ ^ (2 : ℕ) := by
      rw [real_inner_self_eq_norm_sq, hv_norm]
    _ = -‖ξ‖ := by
      field_simp [ne_of_gt hξ]

/-- Helper for Chapter14 Theorem 14.3.3: continuity of a finite-dimensional convex function at an
optimal point produces a ball contained in the `δ / 2`-sublevel. -/
lemma exists_sublevelBall_le_optimalValue_add_halfDelta
    [FiniteDimensional ℝ E]
    (f : E → ℝ)
    (h_convex : ConvexOn ℝ Set.univ f)
    {xStar : E} (hxStar : xStar ∈ S⋆[f])
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ ρ : ℝ, 0 < ρ ∧
      ∀ y : E, ‖y - xStar‖ ≤ ρ → f y ≤ f⋆[f] + δ / 2 := by
  have hxStar_eq : f xStar = f⋆[f] :=
    optimalValue_eq_of_mem_optimalSolutionSet f hxStar
  have hcontAt : ContinuousAt f xStar := by
    exact (continuousWithinAt_univ f xStar).1 (h_convex.continuousOn isOpen_univ xStar (by simp))
  have hEventually :
      {y : E | f y < f⋆[f] + δ / 2} ∈ nhds xStar := by
    have hUpper : Set.Iio (f⋆[f] + δ / 2) ∈ nhds (f xStar) := by
      rw [hxStar_eq]
      exact Iio_mem_nhds (by linarith)
    exact hcontAt hUpper
  rcases Metric.mem_nhds_iff.mp hEventually with ⟨ρ0, hρ0_pos, hρ0_ball⟩
  refine ⟨ρ0 / 2, by positivity, ?_⟩
  intro y hy
  have hy_ball : y ∈ Metric.ball xStar ρ0 := by
    rw [Metric.mem_ball, dist_eq_norm]
    calc
      ‖y - xStar‖ ≤ ρ0 / 2 := hy
      _ < ρ0 := by linarith
  exact le_of_lt (hρ0_ball hy_ball)

/-- Helper for Chapter14 Theorem 14.3.3: a bad objective value forces the normalized subgradient
to point away from every small sublevel ball around an optimal point. -/
lemma subgradient_eval_displacement_ge_ballRadius_of_badObjective
    (f : E → ℝ)
    {xStar z : E} {ρ δ : ℝ} {ξ : StrongDual ℝ E}
    (hxStar : xStar ∈ S⋆[f])
    (hρ : 0 < ρ)
    (hδ : 0 < δ)
    (hball : ∀ y : E, ‖y - xStar‖ ≤ ρ → f y ≤ f⋆[f] + δ / 2)
    (hBad : f⋆[f] + δ < f z)
    (hξ : ξ ∈ subdifferentialAt f (z)) :
    ρ * ‖ξ‖ + δ / 2 ≤ ξ (z - xStar) := by
  have hξ_ne : ξ ≠ 0 := by
    intro hξ_zero
    have hz_mem : z ∈ S⋆[f] := by
      rw [mem_optimalSolutionSet_iff, isMinOn_univ_iff]
      simpa [hξ_zero] using (mem_subdifferentialAt_iff f z (0 : StrongDual ℝ E)).1
        (by simpa [hξ_zero] using hξ)
    have hz_eq : f z = f⋆[f] :=
      optimalValue_eq_of_mem_optimalSolutionSet f hz_mem
    have hbad' : f⋆[f] + δ < f⋆[f] := by
      simpa [hz_eq] using hBad
    linarith
  have hξ_norm_pos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ_ne
  let y : E := xStar - ρ • normalizedSubgradientDirection ξ
  have hy_mem_ball : ‖y - xStar‖ ≤ ρ := by
    have hdir_norm : ‖normalizedSubgradientDirection ξ‖ = 1 :=
      normalizedSubgradientDirection_norm_eq_one_of_norm_pos ξ hξ_norm_pos
    have hy_eq :
        y - xStar = (-ρ) • normalizedSubgradientDirection ξ := by
      simp [y, sub_eq_add_neg, add_assoc, add_left_comm, add_comm]
    -- The chosen test point sits exactly on the radius-`ρ` sphere around `xStar`.
    rw [hy_eq, norm_smul, hdir_norm, mul_one]
    have hnormρ : ‖-ρ‖ = ρ := by
      rw [Real.norm_eq_abs, abs_neg, abs_of_nonneg hρ.le]
    rw [hnormρ]
  have hy_sublevel : f y ≤ f⋆[f] + δ / 2 :=
    hball y hy_mem_ball
  have hsubgrad_y :
      f y ≥ f z + ξ (y - z) :=
    (mem_subdifferentialAt_iff f z ξ).1 hξ y
  have hdir_eval :
      ξ (normalizedSubgradientDirection ξ) = -‖ξ‖ :=
    subgradient_apply_normalizedSubgradientDirection_eq_neg_norm ξ hξ_norm_pos
  have hyz :
      y - z = (xStar - z) - ρ • normalizedSubgradientDirection ξ := by
    simp [y, sub_eq_add_neg, add_assoc, add_left_comm, add_comm]
  have hswap :
      ξ (xStar - z) = -ξ (z - xStar) := by
    simp [sub_eq_add_neg, add_assoc, add_left_comm, add_comm]
  have hsupport :
      f y ≥ f z - ξ (z - xStar) + ρ * ‖ξ‖ := by
    rw [hyz, map_sub, map_smul, hdir_eval, hswap, smul_eq_mul] at hsubgrad_y
    linarith
  have hbound :
      f z - ξ (z - xStar) + ρ * ‖ξ‖ ≤ f⋆[f] + δ / 2 := by
    linarith [hy_sublevel, hsupport]
  have hgap :
      f⋆[f] + δ / 2 < f z - δ / 2 := by
    linarith [hBad]
  linarith

/-- Helper for Chapter14 Theorem 14.3.3: every `δ`-bad normalized subgradient step decreases the
squared distance to a fixed optimal point by at least `α * (2 * ρ - α)` once `α < 2 * ρ`. -/
lemma norm_sq_subgradient_step_lt_sub_of_badBall
    (f : E → ℝ)
    {xStar z : E} {ρ δ α : ℝ} {ξ : StrongDual ℝ E}
    (hxStar : xStar ∈ S⋆[f])
    (hρ : 0 < ρ)
    (hδ : 0 < δ)
    (hball : ∀ y : E, ‖y - xStar‖ ≤ ρ → f y ≤ f⋆[f] + δ / 2)
    (hBad : f⋆[f] + δ < f z)
    (hξ : ξ ∈ subdifferentialAt f (z))
    (hα_pos : 0 < α)
    (hα_lt : α < 2 * ρ) :
    ‖z + α • normalizedSubgradientDirection ξ - xStar‖ ^ 2 <
      ‖z - xStar‖ ^ 2 - α * (2 * ρ - α) := by
  have hdisp :
      ρ * ‖ξ‖ + δ / 2 ≤ ξ (z - xStar) :=
    subgradient_eval_displacement_ge_ballRadius_of_badObjective
      f hxStar hρ hδ hball hBad hξ
  have hξ_ne : ξ ≠ 0 := by
    intro hξ_zero
    have hz_mem : z ∈ S⋆[f] := by
      rw [mem_optimalSolutionSet_iff, isMinOn_univ_iff]
      simpa [hξ_zero] using (mem_subdifferentialAt_iff f z (0 : StrongDual ℝ E)).1
        (by simpa [hξ_zero] using hξ)
    have hz_eq : f z = f⋆[f] :=
      optimalValue_eq_of_mem_optimalSolutionSet f hz_mem
    have hbad' : f⋆[f] + δ < f⋆[f] := by
      simpa [hz_eq] using hBad
    linarith
  have hξ_norm_pos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ_ne
  have hratio : ρ < ξ (z - xStar) / ‖ξ‖ := by
    have hstrict : ρ * ‖ξ‖ < ξ (z - xStar) := by
      have hδhalf_pos : 0 < δ / 2 := by linarith
      have hlt : ρ * ‖ξ‖ < ρ * ‖ξ‖ + δ / 2 := by linarith
      exact lt_of_lt_of_le hlt hdisp
    exact (lt_div_iff₀ hξ_norm_pos).2 <| by simpa [mul_comm] using hstrict
  have hswap :
      ξ (xStar - z) = -ξ (z - xStar) := by
    simp [sub_eq_add_neg, add_assoc, add_left_comm, add_comm]
  have hcross :
      (2 * α / ‖ξ‖) * ξ (xStar - z) < -2 * α * ρ := by
    have hmul :
        2 * α * ρ < 2 * α * (ξ (z - xStar) / ‖ξ‖) := by
      exact mul_lt_mul_of_pos_left hratio (by positivity)
    calc
      (2 * α / ‖ξ‖) * ξ (xStar - z)
          = -(2 * α * (ξ (z - xStar) / ‖ξ‖)) := by
              rw [hswap]
              field_simp [ne_of_gt hξ_norm_pos]
      _ < -(2 * α * ρ) := by
        exact neg_lt_neg hmul
      _ = -2 * α * ρ := by
        ring
  -- Insert the directional lower bound into the one-step expansion from Lemma 14.3.2.
  rw [norm_sq_subgradient_step_eq hξ_norm_pos α]
  calc
    ‖z - xStar‖ ^ 2 + (2 * α / ‖ξ‖) * ξ (xStar - z) + α ^ 2 <
        ‖z - xStar‖ ^ 2 + (-2 * α * ρ) + α ^ 2 := by
          nlinarith [hcross]
    _ = ‖z - xStar‖ ^ 2 - α * (2 * ρ - α) := by
      ring

/-- Helper for Chapter14 Theorem 14.3.3: once a fixed `δ / 2`-sublevel ball around one minimizer
is available, every constant-stepsize run with `α < 2 * ρ` visits the `δ`-sublevel frequently. -/
lemma frequently_objective_le_optimalValue_add_of_badBall
    (f : E → ℝ)
    {xStar : E} {ρ δ : ℝ}
    (hxStar : xStar ∈ S⋆[f])
    (hρ : 0 < ρ)
    (hδ : 0 < δ)
    (hball : ∀ y : E, ‖y - xStar‖ ≤ ρ → f y ≤ f⋆[f] + δ / 2)
    {method : SubgradientMethod E}
    (hobjective : method.objective = f)
    {α : ℝ}
    (hα_lt : α < 2 * ρ)
    (hα : method.HasConstantStepSize α) :
    ∃ᶠ k : ℕ in atTop, f (method (k + 1)) ≤ f⋆[f] + δ := by
  by_contra hNotFreq
  have hEventuallyBad :
      ∀ᶠ k : ℕ in atTop, f⋆[f] + δ < f (method (k + 1)) := by
    -- Negating the frequent-good-index statement gives an eventual bad tail.
    by_contra hNotEventually
    exact hNotFreq (by simpa [Filter.Frequently, not_le] using hNotEventually)
  rw [Filter.eventually_atTop] at hEventuallyBad
  rcases hEventuallyBad with ⟨N, hN⟩
  have hα_pos : 0 < α :=
    SubgradientMethod.hasConstantStepSize_pos method hα
  let η : ℝ := α * (2 * ρ - α)
  have hη_pos : 0 < η := by
    dsimp [η]
    exact mul_pos hα_pos (sub_pos.mpr hα_lt)
  let u : ℕ → ℝ := fun k ↦ ‖method (k + 1) - xStar‖ ^ 2
  have hLower : BddBelow (Set.range u) := ⟨0, by
    rintro _ ⟨k, rfl⟩
    exact sq_nonneg _⟩
  have hDrop : ∀ j ≥ N, η ≤ u j - u (j + 1) := by
    intro j hj
    have hjBad : f⋆[f] + δ < f (method (j + 1)) :=
      hN j hj
    have hjSubgrad :
        method.subgradient (j + 1) ∈ subdifferentialAt f (method (j + 1)) := by
      simpa [hobjective] using
        method.subgradient_mem_at (show 1 ≤ j + 1 by simp)
    have hStepSq :
        ‖method (j + 2) - xStar‖ ^ 2 <
          ‖method (j + 1) - xStar‖ ^ 2 - η := by
      -- Rewrite the method update with the constant stepsize `α` and apply the ball-drop lemma.
      have hIterateBase :
          method.iterate ((j + 1) + 1) =
            method.iterate (j + 1) +
              method.stepSize (j + 1) • method.directionAt (j + 1) :=
        method.iterate_succ_eq_add_direction (show 1 ≤ j + 1 by simp)
      have hIterate :
          method (j + 2) =
            method (j + 1) +
              α • normalizedSubgradientDirection (method.subgradient (j + 1)) := by
        simpa [SubgradientMethod.directionAt_eq, hobjective,
          hα (j + 1) (show 1 ≤ j + 1 by simp)] using
          hIterateBase
      simpa [η, hIterate] using
        norm_sq_subgradient_step_lt_sub_of_badBall
          f
          hxStar
          hρ
          hδ
          hball
          hjBad
          hjSubgrad
          hα_pos
          hα_lt
    dsimp [u, η]
    linarith
  exact false_of_tailFixedDrop_against_bddBelow hη_pos hLower hDrop

/-- Helper for Chapter14 Theorem 14.3.3: if the `δ`-sublevel is visited frequently, then the
claimed `liminf` bound follows immediately. -/
lemma liminf_le_optimalValue_add_of_frequently_objective_le
    (f : E → ℝ)
    (h_solution : Set.Nonempty S⋆[f])
    {δ : ℝ}
    {x : ℕ → E}
    (hFreq : ∃ᶠ k : ℕ in atTop, f (x (k + 1)) ≤ f⋆[f] + δ) :
    Filter.liminf (fun k : ℕ ↦ f (x (k + 1))) atTop ≤ f⋆[f] + δ := by
  by_contra hNotLe
  have hBdd :
      Filter.IsBoundedUnder (· ≥ ·) atTop (fun k : ℕ ↦ f (x (k + 1))) := by
    -- The nonempty optimal-solution set gives a global lower bound by `f⋆[f]`.
    refine Filter.isBoundedUnder_of ?_
    refine ⟨f⋆[f], ?_⟩
    intro k
    exact optimalValue_le_of_nonempty_solution f h_solution (x (k + 1))
  have hEventuallyBad :
      ∀ᶠ k : ℕ in atTop, f⋆[f] + δ < f (x (k + 1)) := by
    exact Filter.eventually_lt_of_lt_liminf (lt_of_not_ge hNotLe) hBdd
  exact hFreq (by simpa [Filter.Frequently, not_le] using hEventuallyBad)

end
