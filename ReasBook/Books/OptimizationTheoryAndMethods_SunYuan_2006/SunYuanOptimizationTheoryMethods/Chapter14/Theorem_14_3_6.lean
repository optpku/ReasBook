/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.MetricSpace.HausdorffDistance
import SunYuanOptimizationTheoryMethods.Chapter14.Algorithm_14_3_1
import SunYuanOptimizationTheoryMethods.Chapter14.Lemma_14_3_2
import ReasLib.Optimization.Algorithms.Subgradient.PolyakLinearRate
import ReasLib.Optimization.Algorithms.Subgradient.PolyakRun
import Mathlib.Tactic.Recall

noncomputable section

open Filter Metric

section

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

local notation "DualSpace" => StrongDual ℝ E


-- Domain sampling for this item:
-- * primary domain: convex subgradient methods on real Hilbert spaces;
-- * core/canonical Chapter 14 owners reused here: the subgradient surface `∂ f(x)`,
--   `normalizedSubgradientDirection`, `optimalSolutionSet`, `optimalValue`, and the chapter owner
--   `SubgradientMethod`;
-- * source-facing bridge kept here: the Polyak recursion with the source stopping branch
--   "if the current iterate is optimal, keep it fixed";
-- * canonical bridge added below: under the stronger regime where every iterate remains
--   nonoptimal, the Polyak recursion refines to the chapter owner `SubgradientMethod`.

#check @_root_.polyakSubgradientLinearRate

#check @_root_.polyakSubgradientLinearRate_eq

#check @_root_.HasPolyakSubgradientGeometricRate

section

omit [InnerProductSpace ℝ E] [CompleteSpace E]

#check @_root_.hasPolyakSubgradientGeometricRate_iff

end

section

omit [CompleteSpace E]

/-- If the zero functional lies in the subdifferential of `f` at `x`, then `x` is a global
minimizer of `f`. -/
theorem mem_optimalSolutionSet_of_zero_mem_subdifferential
    (f : E → ℝ) {x : E} (h_zero : (0 : DualSpace) ∈ subdifferentialAt f (x)) :
    x ∈ S⋆[f] := by
  -- The zero subgradient inequality is exactly the global-minimizer inequality on `Set.univ`.
  rw [mem_optimalSolutionSet_iff, isMinOn_univ_iff]
  simpa using (mem_subdifferentialAt_iff f x (0 : DualSpace)).1 h_zero

end

section

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Helper for Chapter14 Theorem 14.3.6: a point lies in the optimal solution set exactly when
its objective value equals the optimal value. -/
theorem mem_optimalSolutionSet_iff_eq_optimalValue
    (f : E → ℝ) (h_solution : Set.Nonempty S⋆[f]) (x : E) :
    x ∈ S⋆[f] ↔ f x = f⋆[f] := by
  constructor
  · intro hx
    -- A global minimizer gives a lower bound for the whole range, so its value is the infimum.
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
  · intro hx
    -- Equality with `f⋆[f]` turns the universal lower bound from `sInf` into optimality.
    rw [mem_optimalSolutionSet_iff, isMinOn_univ_iff]
    rcases h_solution with ⟨xStar, hxStar⟩
    have hxStar_min : IsMinOn f Set.univ xStar := by
      simpa [mem_optimalSolutionSet_iff] using hxStar
    have hxStar_lower : ∀ y : E, f xStar ≤ f y := by
      simpa [isMinOn_univ_iff] using hxStar_min
    have h_bddBelow : BddBelow (Set.range f) := ⟨f xStar, by
      rintro _ ⟨y, rfl⟩
      exact hxStar_lower y⟩
    intro y
    have hy_lower : f⋆[f] ≤ f y := by
      simpa [optimalValue_eq_sInf_range] using
        (csInf_le h_bddBelow (show f y ∈ Set.range f by exact ⟨y, rfl⟩))
    simpa [hx] using hy_lower

end

#check @_root_.IsPolyakSubgradientMethod

namespace IsPolyakSubgradientMethod

variable {f : E → ℝ} {x : ℕ → E} {g : ℕ → DualSpace} {lam : ℝ}

private theorem eq_add_one_of_one_le {k : ℕ} (hk : 1 ≤ k) :
    ∃ m : ℕ, k = m + 1 := by
  -- Reindex every positive stage as the source stage `m + 1`.
  refine ⟨k - 1, ?_⟩
  have hk_pos : 0 < k := lt_of_lt_of_le (by decide : 0 < 1) hk
  simpa [Nat.succ_eq_add_one] using (Nat.succ_pred_eq_of_pos hk_pos).symm

recall _root_.IsPolyakSubgradientMethod.subgradient_ne_zero_of_not_optimal (g : ℕ → DualSpace) (h_method : IsPolyakSubgradientMethod f x g lam) (k : ℕ)
    (hk : x (k + 1) ∉ S⋆[f]) :
    g (k + 1) ≠ (0 : DualSpace)

section

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

recall _root_.IsPolyakSubgradientMethod.objectiveGap_pos_of_not_optimal (h_solution : Set.Nonempty S⋆[f]) (k : ℕ)
    (hk : x (k + 1) ∉ S⋆[f]) :
    0 < f (x (k + 1)) - f⋆[f]

end

recall _root_.IsPolyakSubgradientMethod.polyak_subgradient_mem_at (g : ℕ → DualSpace)
    (h_method : IsPolyakSubgradientMethod f x g lam) {k : ℕ} (hk : 1 ≤ k) :
    g k ∈ subdifferentialAt f (x k)

recall _root_.IsPolyakSubgradientMethod.polyak_subgradient_norm_pos_at (g : ℕ → DualSpace)
    (h_method : IsPolyakSubgradientMethod f x g lam)
    (h_nonoptimal : ∀ k : ℕ, x (k + 1) ∉ S⋆[f]) {k : ℕ} (hk : 1 ≤ k) :
    0 < ‖g k‖

recall _root_.IsPolyakSubgradientMethod.polyak_stepSize_pos_at (g : ℕ → DualSpace)
    (h_method : IsPolyakSubgradientMethod f x g lam)
    (h_solution : Set.Nonempty S⋆[f])
    (hLam_pos : 0 < lam)
    (h_nonoptimal : ∀ k : ℕ, x (k + 1) ∉ S⋆[f]) {k : ℕ} (hk : 1 ≤ k) :
    0 < lam * (f (x k) - f⋆[f]) / ‖g k‖

recall _root_.IsPolyakSubgradientMethod.polyak_iterate_succ_at (g : ℕ → DualSpace)
    (h_method : IsPolyakSubgradientMethod f x g lam)
    (h_nonoptimal : ∀ k : ℕ, x (k + 1) ∉ S⋆[f]) {k : ℕ} (hk : 1 ≤ k) :
    x (k + 1) =
      x k +
        (lam * (f (x k) - f⋆[f]) / ‖g k‖) • normalizedSubgradientDirection (g k)

#check @_root_.IsPolyakSubgradientMethod.toSubgradientMethod

end IsPolyakSubgradientMethod

/-- Helper for Chapter14 Theorem 14.3.6: when the optimal solution set is nonempty, the optimal
value is a lower bound for every objective value. -/
private lemma optimalValue_le_of_nonempty_solution
    (f : E → ℝ) (h_solution : Set.Nonempty S⋆[f]) (z : E) :
    f⋆[f] ≤ f z := by
  rcases h_solution with ⟨xStar, hxStar⟩
  have hxStar_min : IsMinOn f Set.univ xStar := by
    simpa [mem_optimalSolutionSet_iff] using hxStar
  have hxStar_lower : ∀ y : E, f xStar ≤ f y := by
    simpa [isMinOn_univ_iff] using hxStar_min
  have h_bddBelow : BddBelow (Set.range f) := ⟨f xStar, by
    rintro _ ⟨y, rfl⟩
    exact hxStar_lower y⟩
  -- The infimum of the range is below every point of the range.
  simpa [optimalValue_eq_sInf_range] using
    (csInf_le h_bddBelow (show f z ∈ Set.range f by exact ⟨z, rfl⟩))

/-- Helper for Chapter14 Theorem 14.3.6: the normalized negative subgradient direction has unit
norm whenever the chosen subgradient is nonzero. -/
lemma normalizedSubgradientDirection_norm_eq_one
    (ξ : DualSpace) (hξ : 0 < ‖ξ‖) :
    ‖normalizedSubgradientDirection ξ‖ = 1 := by
  -- Expand the direction into the normalized Riesz representative and simplify the norm.
  rw [normalizedSubgradientDirection_eq, norm_smul]
  simp only [Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg ξ)), norm_neg,
    LinearIsometryEquiv.norm_map]
  field_simp [ne_of_gt hξ]

/-- Helper for Chapter14 Theorem 14.3.6: every subgradient controls the objective gap by the
distance to any optimal point. -/
private lemma local_objectiveGap_le_subgradientNorm_mul_dist
    (f : E → ℝ)
    (h_solution : Set.Nonempty S⋆[f])
    {z y : E} (hy : y ∈ S⋆[f]) {ξ : DualSpace} (hξ : ξ ∈ subdifferentialAt f (z)) :
    f z - f⋆[f] ≤ ‖ξ‖ * ‖z - y‖ := by
  have hy_eq : f y = f⋆[f] :=
    (mem_optimalSolutionSet_iff_eq_optimalValue f h_solution y).1 hy
  have h_subgrad :
      f y ≥ f z + ξ (y - z) :=
    (mem_subdifferentialAt_iff f z ξ).1 hξ y
  have h_eval :
      ξ (y - z) = -ξ (z - y) := by
    simp [sub_eq_add_neg, add_comm, add_left_comm, add_assoc]
  have h_opnorm :
      ξ (z - y) ≤ ‖ξ‖ * ‖z - y‖ := by
    exact le_trans (le_abs_self _) (by
      simpa [Real.norm_eq_abs] using ξ.le_opNorm (z - y))
  rw [h_eval] at h_subgrad
  -- Insert the minimizer identity and then bound the resulting dual evaluation by the operator
  -- norm estimate.
  calc
    f z - f⋆[f] ≤ ξ (z - y) := by
      rw [← hy_eq]
      linarith
    _ ≤ ‖ξ‖ * ‖z - y‖ := h_opnorm

/-- Helper for Chapter14 Theorem 14.3.6: every subgradient controls the objective gap directly by
the distance from the current point to the optimal solution set. -/
private lemma local_objectiveGap_le_subgradientNorm_mul_infDist
    (f : E → ℝ)
    (h_solution : Set.Nonempty S⋆[f])
    {z : E} {ξ : DualSpace} (hξ : ξ ∈ subdifferentialAt f (z)) :
    f z - f⋆[f] ≤ ‖ξ‖ * infDist z (S⋆[f]) := by
  by_cases hnorm : ‖ξ‖ = 0
  · -- A zero-norm subgradient is the zero functional, so the point is already optimal.
    have hξ_zero : ξ = 0 := norm_eq_zero.mp hnorm
    have hz_mem : z ∈ S⋆[f] := by
      apply mem_optimalSolutionSet_of_zero_mem_subdifferential f
      simpa [hξ_zero] using hξ
    have hz_eq : f z = f⋆[f] :=
      (mem_optimalSolutionSet_iff_eq_optimalValue f h_solution z).1 hz_mem
    rw [hz_eq, sub_self, hnorm, zero_mul]
  · have hnorm_ne : 0 ≠ ‖ξ‖ := by
      simpa [eq_comm] using hnorm
    have hnorm_pos : 0 < ‖ξ‖ := lt_of_le_of_ne (norm_nonneg _) hnorm_ne
    have h_div_le :
        (f z - f⋆[f]) / ‖ξ‖ ≤ infDist z (S⋆[f]) := by
      -- Divide the pointwise distance bound by the positive norm, then pass to the infimum.
      refine (Metric.le_infDist h_solution).2 ?_
      intro y hy
      exact (div_le_iff₀ hnorm_pos).2 <| by
        simpa [dist_eq_norm, mul_comm, mul_left_comm, mul_assoc] using
          local_objectiveGap_le_subgradientNorm_mul_dist f h_solution hy hξ
    -- Multiply the infimum bound back by `‖ξ‖` to recover the original gap.
    calc
      f z - f⋆[f] = ‖ξ‖ * ((f z - f⋆[f]) / ‖ξ‖) := by
        field_simp [hnorm]
      _ ≤ ‖ξ‖ * infDist z (S⋆[f]) :=
        mul_le_mul_of_nonneg_left h_div_le (norm_nonneg _)

recall _root_.polyak_sqdist_step_le (f : E → ℝ) (x : ℕ → E) (g : ℕ → DualSpace) (lam : ℝ)
    (h_solution : Set.Nonempty S⋆[f])
    (hLam_pos : 0 < lam)
    (h_method : IsPolyakSubgradientMethod f x g lam)
    {y : E} (hy : y ∈ S⋆[f]) (k : ℕ)
    (hk : x (k + 1) ∉ S⋆[f]) :
    ‖x (k + 2) - y‖ ^ 2 ≤
      ‖x (k + 1) - y‖ ^ 2 -
        lam * (2 - lam) * (f (x (k + 1)) - f⋆[f]) ^ 2 / ‖g (k + 1)‖ ^ 2

recall _root_.polyak_infDist_nonincreasing (f : E → ℝ) (x : ℕ → E) (g : ℕ → DualSpace) (lam : ℝ)
    (h_convex : ConvexOn ℝ Set.univ f)
    (h_solution : Set.Nonempty S⋆[f])
    (hLam_pos : 0 < lam)
    (hLam_lt_two : lam < 2)
    (h_method : IsPolyakSubgradientMethod f x g lam) :
    ∀ k : ℕ, infDist (x (k + 2)) (S⋆[f]) ≤ infDist (x (k + 1)) (S⋆[f])

/-- Helper for Chapter14 Theorem 14.3.6: one Polyak step contracts the distance to the optimal
solution set by the linear rate `q`. -/
lemma polyak_decrease_term_ge_rate_sq_mul_infDist_sq
    (f : E → ℝ) (x : ℕ → E) (g : ℕ → DualSpace) (lam cBar cHat : ℝ)
    (h_solution : Set.Nonempty S⋆[f])
    (hLam_pos : 0 < lam)
    (hLam_lt_two : lam < 2)
    (hcBar : 0 < cBar)
    (hcHat : 0 < cHat)
    (h_method : IsPolyakSubgradientMethod f x g lam)
    (h_subgradient_bound :
      ∀ z (ξ : DualSpace),
        infDist z (S⋆[f]) ≤ infDist (x 1) (S⋆[f]) →
          ξ ∈ subdifferentialAt f (z) →
            ‖ξ‖ ≤ cBar)
    (h_error_bound :
      ∀ z : E,
        infDist z (S⋆[f]) ≤ infDist (x 1) (S⋆[f]) →
          cHat * infDist z (S⋆[f]) ≤ f z - f⋆[f])
    (k : ℕ)
    (hk_region : infDist (x (k + 1)) (S⋆[f]) ≤ infDist (x 1) (S⋆[f]))
    (hk : x (k + 1) ∉ S⋆[f]) :
    lam * (2 - lam) * (cHat / cBar) ^ 2 * infDist (x (k + 1)) (S⋆[f]) ^ 2 ≤
      lam * (2 - lam) * (f (x (k + 1)) - f⋆[f]) ^ 2 / ‖g (k + 1)‖ ^ 2 := by
  let d : ℝ := infDist (x (k + 1)) (S⋆[f])
  let gap : ℝ := f (x (k + 1)) - f⋆[f]
  let gnorm : ℝ := ‖g (k + 1)‖
  have hgnorm_pos : 0 < gnorm := by
    -- Nonoptimal iterates cannot carry the zero subgradient, so the denominator is positive.
    dsimp [gnorm]
    exact norm_pos_iff.mpr <|
      IsPolyakSubgradientMethod.subgradient_ne_zero_of_not_optimal g h_method k hk
  have hgnorm_le : gnorm ≤ cBar := by
    -- The theorem hypotheses bound every subgradient on the invariant distance region.
    dsimp [gnorm]
    exact h_subgradient_bound _ _ hk_region (h_method.subgradient_mem k)
  have hd_nonneg : 0 ≤ d := by
    dsimp [d]
    exact infDist_nonneg
  have hgap_nonneg : 0 ≤ gap := by
    -- The error bound gives the objective gap a nonnegative lower bound.
    dsimp [gap]
    exact le_trans (mul_nonneg hcHat.le hd_nonneg) (h_error_bound _ hk_region)
  have hratio :
      (cHat / cBar) * d ≤ gap / gnorm := by
    -- First divide the error bound by `cBar`, then enlarge the denominator to `‖g‖`.
    have herror_div :
        (cHat * d) / cBar ≤ gap / cBar := by
      exact div_le_div_of_nonneg_right (h_error_bound _ hk_region) hcBar.le
    have hdenom_mono :
        gap / cBar ≤ gap / gnorm := by
      exact div_le_div_of_nonneg_left hgap_nonneg hgnorm_pos hgnorm_le
    calc
      (cHat / cBar) * d = (cHat * d) / cBar := by
        field_simp [hcBar.ne']
      _ ≤ gap / cBar := herror_div
      _ ≤ gap / gnorm := hdenom_mono
  have hratio_sq :
      ((cHat / cBar) * d) ^ 2 ≤ (gap / gnorm) ^ 2 := by
    -- Square only after recording nonnegativity on both sides.
    refine (sq_le_sq₀ ?_ ?_).2 hratio
    · exact mul_nonneg (div_nonneg hcHat.le hcBar.le) hd_nonneg
    · exact div_nonneg hgap_nonneg hgnorm_pos.le
  have hfactor_nonneg : 0 ≤ lam * (2 - lam) := by
    nlinarith
  have hmul :
      lam * (2 - lam) * (((cHat / cBar) * d) ^ 2) ≤
        lam * (2 - lam) * ((gap / gnorm) ^ 2) := by
    exact mul_le_mul_of_nonneg_left hratio_sq hfactor_nonneg
  have hsq_right : (gap / gnorm) ^ 2 = gap ^ 2 / gnorm ^ 2 := by
    field_simp [pow_two, hgnorm_pos.ne']
  -- This finishes the source algebraic bridge from the error bound to the decrease term.
  calc
    lam * (2 - lam) * (cHat / cBar) ^ 2 * infDist (x (k + 1)) (S⋆[f]) ^ 2
        = lam * (2 - lam) * (((cHat / cBar) * d) ^ 2) := by
            dsimp [d]
            ring
    _ ≤ lam * (2 - lam) * ((gap / gnorm) ^ 2) := hmul
    _ = lam * (2 - lam) * gap ^ 2 / gnorm ^ 2 := by
          rw [hsq_right]
          ring

/-- Helper for Chapter14 Theorem 14.3.6: one Polyak step contracts the distance to the optimal
solution set by the linear rate `q`. -/
lemma polyak_quadratic_perturbation_absorbed_by_epsilon
    {q d ε δ : ℝ}
    (hq_nonneg : 0 ≤ q)
    (hd_nonneg : 0 ≤ d)
    (hε_pos : 0 < ε)
    (hδ_nonneg : 0 ≤ δ)
    (hδ_le_one : δ ≤ 1)
    (hδ_le : δ ≤ ε ^ 2 / (2 * d + 1)) :
    q ^ 2 * d ^ 2 + 2 * d * δ + δ ^ 2 ≤ (q * d + ε) ^ 2 := by
  have hden_pos : 0 < 2 * d + 1 := by
    -- The denominator in the source choice `δ := min 1 (ε^2 / (2 * d + 1))` is strictly positive.
    nlinarith
  have hδ_sq_le : δ ^ 2 ≤ δ := by
    -- Since `0 ≤ δ ≤ 1`, the quadratic perturbation is dominated by its linear part.
    have hmul : δ * δ ≤ δ * 1 := mul_le_mul_of_nonneg_left hδ_le_one hδ_nonneg
    simpa [pow_two] using hmul
  have hsmall : 2 * d * δ + δ ^ 2 ≤ ε ^ 2 := by
    -- Multiply the source upper bound on `δ` back by the positive denominator.
    have hmul :
        δ * (2 * d + 1) ≤ (ε ^ 2 / (2 * d + 1)) * (2 * d + 1) :=
      mul_le_mul_of_nonneg_right hδ_le hden_pos.le
    have hcancel :
        (ε ^ 2 / (2 * d + 1)) * (2 * d + 1) = ε ^ 2 := by
      field_simp [hden_pos.ne']
    have hprod : (2 * d + 1) * δ ≤ ε ^ 2 := by
      calc
        (2 * d + 1) * δ = δ * (2 * d + 1) := by ring
        _ ≤ (ε ^ 2 / (2 * d + 1)) * (2 * d + 1) := hmul
        _ = ε ^ 2 := hcancel
    calc
      2 * d * δ + δ ^ 2 = δ ^ 2 + 2 * d * δ := by ring
      _ ≤ δ + 2 * d * δ := by
        nlinarith [hδ_sq_le]
      _ = (2 * d + 1) * δ := by ring
      _ ≤ ε ^ 2 := hprod
  -- The absorbed perturbation fits inside the positive cross term of `(q * d + ε)^2`.
  have hcross_nonneg : 0 ≤ 2 * q * d * ε := by
    positivity
  calc
    q ^ 2 * d ^ 2 + 2 * d * δ + δ ^ 2 = q ^ 2 * d ^ 2 + (2 * d * δ + δ ^ 2) := by
      ring
    _ ≤ q ^ 2 * d ^ 2 + ε ^ 2 := by
      nlinarith [hsmall]
    _ ≤ q ^ 2 * d ^ 2 + 2 * q * d * ε + ε ^ 2 := by
      nlinarith [hcross_nonneg]
    _ = (q * d + ε) ^ 2 := by
      ring

recall _root_.polyak_infDist_contracts_once (f : E → ℝ) (x : ℕ → E) (g : ℕ → DualSpace) (lam cBar cHat : ℝ)
    (h_convex : ConvexOn ℝ Set.univ f)
    (h_solution : Set.Nonempty S⋆[f])
    (hLam_pos : 0 < lam)
    (hLam_lt_two : lam < 2)
    (hcBar : 0 < cBar)
    (hcHat : 0 < cHat)
    (h_method : IsPolyakSubgradientMethod f x g lam)
    (h_subgradient_bound :
      ∀ z (ξ : DualSpace),
        infDist z (S⋆[f]) ≤ infDist (x 1) (S⋆[f]) →
          ξ ∈ subdifferentialAt f (z) →
            ‖ξ‖ ≤ cBar)
    (h_error_bound :
      ∀ z : E,
        infDist z (S⋆[f]) ≤ infDist (x 1) (S⋆[f]) →
          cHat * infDist z (S⋆[f]) ≤ f z - f⋆[f]) :
    ∀ k : ℕ,
      infDist (x (k + 1)) (S⋆[f]) ≤ infDist (x 1) (S⋆[f]) →
        infDist (x (k + 2)) (S⋆[f]) ≤
          polyakSubgradientLinearRate lam cBar cHat * infDist (x (k + 1)) (S⋆[f])

recall _root_.polyak_infDist_le_initial (f : E → ℝ) (x : ℕ → E) (g : ℕ → DualSpace) (lam : ℝ)
    (h_convex : ConvexOn ℝ Set.univ f)
    (h_solution : Set.Nonempty S⋆[f])
    (hLam_pos : 0 < lam)
    (hLam_lt_two : lam < 2)
    (h_method : IsPolyakSubgradientMethod f x g lam) :
    ∀ k : ℕ, infDist (x (k + 1)) (S⋆[f]) ≤ infDist (x 1) (S⋆[f])

#check @_root_.polyakSubgradientLinearRate_lt_one

recall _root_.polyak_infDist_geometric_bound (f : E → ℝ) (x : ℕ → E) (g : ℕ → DualSpace) (lam cBar cHat : ℝ)
    (h_convex : ConvexOn ℝ Set.univ f)
    (h_solution : Set.Nonempty S⋆[f])
    (hLam_pos : 0 < lam)
    (hLam_lt_two : lam < 2)
    (hcBar : 0 < cBar)
    (hcHat : 0 < cHat)
    (h_method : IsPolyakSubgradientMethod f x g lam)
    (h_subgradient_bound :
      ∀ z (ξ : DualSpace),
        infDist z (S⋆[f]) ≤ infDist (x 1) (S⋆[f]) →
          ξ ∈ subdifferentialAt f (z) →
            ‖ξ‖ ≤ cBar)
    (h_error_bound :
      ∀ z : E,
        infDist z (S⋆[f]) ≤ infDist (x 1) (S⋆[f]) →
          cHat * infDist z (S⋆[f]) ≤ f z - f⋆[f]) :
    ∀ k : ℕ,
      infDist (x (k + 1)) (S⋆[f]) ≤
        (polyakSubgradientLinearRate lam cBar cHat) ^ k * infDist (x 1) (S⋆[f])

recall _root_.polyak_step_norm_le_infDist (f : E → ℝ) (x : ℕ → E) (g : ℕ → DualSpace) (lam : ℝ)
    (h_convex : ConvexOn ℝ Set.univ f)
    (h_solution : Set.Nonempty S⋆[f])
    (hLam_pos : 0 < lam)
    (h_method : IsPolyakSubgradientMethod f x g lam) :
    ∀ k : ℕ,
      ‖x (k + 2) - x (k + 1)‖ ≤ lam * infDist (x (k + 1)) (S⋆[f])

namespace IsPolyakSubgradientMethod

recall _root_.IsPolyakSubgradientMethod.exists_tendsto_with_geometricRate [FiniteDimensional ℝ E]
    (f : E → ℝ) (x : ℕ → E) (g : ℕ → DualSpace) (lam cBar cHat : ℝ)
    (h_convex : ConvexOn ℝ Set.univ f)
    (h_solution : Set.Nonempty S⋆[f])
    (hLam_pos : 0 < lam)
    (hLam_lt_two : lam < 2)
    (hcBar : 0 < cBar)
    (hcHat : 0 < cHat)
    (h_method : IsPolyakSubgradientMethod f x g lam)
    (h_subgradient_bound :
      ∀ z (ξ : DualSpace),
        infDist z (S⋆[f]) ≤ infDist (x 1) (S⋆[f]) →
          ξ ∈ subdifferentialAt f (z) →
            ‖ξ‖ ≤ cBar)
    (h_error_bound :
      ∀ z : E,
        infDist z (S⋆[f]) ≤ infDist (x 1) (S⋆[f]) →
          cHat * infDist z (S⋆[f]) ≤ f z - f⋆[f]) :
    ∃ xStar ∈ S⋆[f],
      Tendsto (fun k : ℕ ↦ x (k + 1)) atTop (nhds xStar) ∧
        HasPolyakSubgradientGeometricRate x xStar
          (polyakSubgradientLinearRate lam cBar cHat)

end IsPolyakSubgradientMethod

#print axioms polyakSubgradientLinearRate
#print axioms IsPolyakSubgradientMethod

end
