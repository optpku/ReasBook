/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import SunYuanOptimizationTheoryMethods.Chapter14.Theorem_14_5_2.TerminationHypotheses
import ReasLib.Optimization.Bundle.DirectionDecrease
import ReasLib.Optimization.Bundle.Iterates

noncomputable section

open Filter Topology Chapter14
open scoped BigOperators

variable {n : ℕ}

namespace MinimumNormConjugateSubgradientMethod

variable {method : MinimumNormConjugateSubgradientMethod n}

def accepted (method : MinimumNormConjugateSubgradientMethod n) (k : ℕ) : Prop :=
  HasAcceptingBundleSubgradient method.objective (method.trialPoint k)
    (method.direction k) method.m₁

/-- Additional line-search conditions for the finite-termination assertion.
Accepted trials satisfy the sufficient decrease test. The search may reject
trials, but cannot keep rejecting forever on a nonterminating run. -/
structure SearchControl (method : MinimumNormConjugateSubgradientMethod n) : Prop where
  nonneg : ∀ k, 1 ≤ k → ¬method.stopsAt k → method.accepted k → 0 ≤ method.stepSize k
  descent : ∀ k, 1 ≤ k → ¬method.stopsAt k → method.accepted k →
    SatisfiesSufficientDescentStep method.objective (method.iterate k)
      (method.trialPoint k) (method.direction k) (method.stepSize k) method.m₂
  progress : ∃ᶠ k in atTop, method.stopsAt k ∨ method.accepted k

/-- A Wolfe search at every continuing stage is one way to meet the conditions. -/
theorem searchControl_of_wolfe
    (hw : ∀ k, 1 ≤ k → ¬method.stopsAt k → 0 ≤ method.stepSize k ∧
      SatisfiesSufficientDescentStep method.objective (method.iterate k)
        (method.trialPoint k) (method.direction k) (method.stepSize k) method.m₂ ∧
      method.accepted k) : method.SearchControl where
  nonneg k hk hn _ := (hw k hk hn).1
  descent k hk hn _ := (hw k hk hn).2.1
  progress := by
    apply Eventually.frequently
    filter_upwards [eventually_ge_atTop 1] with k hk
    exact or_iff_not_imp_left.mpr fun h => (hw k hk h).2.2

theorem SearchControl.travel (h : method.SearchControl)
    (hn : ∀ k, 1 ≤ k → ¬method.stopsAt k) {k : ℕ} (hk : 1 ≤ k) :
    method.m₂ * method.η * dist (method.iterate (k + 1)) (method.iterate k) ≤
      method.objective (method.iterate k) - method.objective (method.iterate (k + 1)) := by
  have hc : method.η < ‖method.direction k‖ := lt_of_not_ge (hn k hk)
  by_cases ha : method.accepted k
  · have hd := h.descent k hk (hn k hk) ha
    have hp := h.nonneg k hk (hn k hk) ha
    have hm := mul_le_mul_of_nonneg_left hc.le
      (mul_nonneg (mul_nonneg method.m₂_pos.le hp) (norm_nonneg (method.direction k)))
    rw [method.iterate_succ_of_accepting k hk hc ha, dist_eq_norm,
      show method.trialPoint k - method.iterate k = method.stepSize k • method.direction k by
        rw [(method.trialStep _ hk hc).1, add_sub_cancel_left],
      norm_smul, Real.norm_eq_abs, abs_of_nonneg hp]
    unfold SatisfiesSufficientDescentStep at hd
    linarith
  rw [method.iterate_succ_of_rejecting k hk hc ha, dist_self, mul_zero, sub_self]

theorem retained_candidates {k : ℕ} (hk : 1 ≤ k) (hn : ¬method.stopsAt k)
    (hi : method.activeSet k ⊆ method.activeSet (k + 1)) :
    ‖method.direction (k + 1)‖ ≤ ‖method.direction k‖ ∧
    ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      ‖method.direction (k + 1)‖ ≤
        ‖(1 - t) • (-method.direction k) + t • method.subgradient (k + 1)‖ := by
  have he : activeSubgradientHull method.subgradient (method.activeSet k) ⊆
      activeSubgradientHull method.subgradient (method.activeSet (k + 1)) := by
    apply convexHull_mono
    rintro _ ⟨i, rfl⟩
    exact ⟨⟨i.val, hi i.property⟩, rfl⟩
  have hd := he (method.stepTwoSpec k hk).1
  have hg : method.subgradient (k + 1) ∈
      activeSubgradientHull method.subgradient (method.activeSet (k + 1)) := by
    have hmem : k + 1 ∈ method.activeSet (k + 1) := by
      rw [method.activeSet_succ k hk (lt_of_not_ge hn)]
      simp [method.ε_pos.le]
    exact subset_convexHull ℝ _ ⟨⟨k + 1, hmem⟩, rfl⟩
  have hmin := (method.stepTwoSpec (k + 1) (by omega)).2
  refine ⟨by simpa using hmin _ hd, ?_⟩
  intro t ht ht'
  exact hmin _ ((convex_convexHull ℝ _) hd hg (sub_nonneg.mpr ht') ht (sub_add_cancel _ _))

/-- Theorem 14.5.2 with the line-search conditions made explicit.
The open-sublevel hypothesis is used only for accepted trial subgradients. -/
theorem exists_stopping_stage_of_hasOpenSublevelTerminationHypotheses
    (method : MinimumNormConjugateSubgradientMethod n) (C : ℝ) {U : Set (Point n)}
    (h_term : HasOpenSublevelTerminationHypotheses method.objective method.initialPoint
      method.shiftedIterate C U) (h : method.SearchControl) :
    ∃ k : ℕ, 1 ≤ k ∧ method.stopsAt k := by
  by_contra! hn
  have ha := mul_pos method.m₂_pos method.η_pos
  have hd := fun k hk => h.travel hn (k := k) hk
  have hx := (BundleDirections.cauchy_of_descent (x := method.iterate)
    (v := method.objective ∘ method.iterate) ha h_term.2.2.2.2 hd).1
  have hlevel (k : ℕ) (hk : 1 ≤ k) :
      method.objective (method.iterate k) ≤ method.objective method.initialPoint := by
    induction k, hk using Nat.le_induction with
    | base => rw [method.iterate_one]
    | succ j hj ih =>
      exact (sub_nonneg.mp ((mul_nonneg ha.le dist_nonneg).trans (hd j hj))).trans ih
  have hr : ∀ᶠ k in atTop, method.activeSet k ⊆ method.activeSet (k + 1) := by
    apply BundleDirections.eventually_retained method.ε_pos hx
    intro k hk i
    rw [method.activeSet_succ k hk (lt_of_not_ge (hn k hk)), dist_eq_norm]
    simp only [Finset.mem_filter, Finset.mem_insert]
  obtain ⟨t, D, ht, ht1, hD, hup⟩ := BundleDirections.exists_uniform_decrease
    (E := Point n) method.η_pos method.m₁_lt_one_half.le C
  apply BundleDirections.no_frequent_drop (v := fun k => ‖method.direction k‖ ^ 2)
    hD (fun _ => sq_nonneg _) _ _
  · filter_upwards [hr, eventually_ge_atTop 1] with k hi hk
    exact pow_le_pow_left₀ (norm_nonneg _) (retained_candidates hk (hn k hk) hi).1 2
  · refine (h.progress.and_eventually (hr.and (eventually_ge_atTop 1))).mono ?_
    rintro k ⟨hka, hi, hk⟩
    have hac := hka.resolve_left (hn k hk)
    have hc : method.η < ‖method.direction k‖ := lt_of_not_ge (hn k hk)
    have hmem : method.trialPoint k ∈ U := by
      rw [← method.iterate_succ_of_accepting _ hk hc hac]
      exact h_term.2.2.1 (hlevel _ (by omega))
    exact hup _ _ _ hc.le (h_term.2.2.2.1 hmem (method.trialSubgradient_mem _ hk hc))
      (method.subgradient_succ_accepts_of_hasAcceptingBundleSubgradient _ hk hc hac)
      ((retained_candidates hk (hn k hk) hi).2 _ ht.le ht1.le)

/-- At a minimum-norm aggregate the directional slope of each active cut
is at most minus the squared norm of the direction. -/
lemma slope_le {k i : ℕ} (hk : 1 ≤ k) (hi : i ∈ method.activeSet k) :
    inner ℝ (method.subgradient i) (method.direction k) ≤ -‖method.direction k‖ ^ 2 := by
  let K := activeSubgradientHull method.subgradient (method.activeSet k)
  obtain ⟨hv, hm⟩ := method.stepTwoSpec _ hk
  haveI : Nonempty K := ⟨⟨_, hv⟩⟩
  have he : ‖(0 : Point n) - -method.direction k‖ = ⨅ w : K, ‖(0 : Point n) - w.val‖ := by
    apply le_antisymm
    · exact le_ciInf fun w => by simpa using hm w.val w.property
    · have hb : BddBelow (Set.range (fun w : K => ‖(0 : Point n) - w.val‖)) := by
        refine ⟨0, ?_⟩
        rintro _ ⟨w, rfl⟩
        exact norm_nonneg _
      exact ciInf_le hb (⟨-method.direction k, hv⟩ : K)
  have hconv : Convex ℝ K := convex_convexHull _ _
  have hg : method.subgradient i ∈ K := subset_convexHull ℝ _ ⟨⟨i, hi⟩, rfl⟩
  have h := (norm_eq_iInf_iff_real_inner_le_zero hconv hv).mp he _ hg
  rw [zero_sub, neg_neg, sub_neg_eq_add, inner_add_right, real_inner_self_eq_norm_sq,
    real_inner_comm] at h
  linarith

/-- With the common-base subgradient reading printed next to (14.5.1),
even an accepted short trial satisfies (14.5.4). The active set keeps
the previous cut, so its new support inequality proves the estimate. -/
theorem exists_stopping_stage_of_active_subgradients
    (method : MinimumNormConjugateSubgradientMethod n) (C : ℝ) {U : Set (Point n)}
    (h_term : HasOpenSublevelTerminationHypotheses method.objective method.initialPoint
      method.shiftedIterate C U)
    (hactive : ∀ k, 1 ≤ k → ∀ i ∈ method.activeSet k,
      IsSubgradientAt method.objective (method.iterate k) (method.subgradient i))
    (ha : ∀ k, 1 ≤ k → ¬method.stopsAt k → method.accepted k → 0 ≤ method.stepSize k)
    (hp : ∃ᶠ k in atTop, method.stopsAt k ∨ method.accepted k) :
    ∃ k, 1 ≤ k ∧ method.stopsAt k := by
  by_contra! hn
  have hmem (k : ℕ) (hk : 1 ≤ k) : k ∈ method.activeSet k := by
    induction k, hk using Nat.le_induction with
    | base => simp [method.activeSet_one]
    | succ j hj _ =>
      rw [method.activeSet_succ j hj (lt_of_not_ge (hn j hj))]
      simp [method.ε_pos.le]
  suffices method.SearchControl by
    obtain ⟨k, hk, hs⟩ := method.exists_stopping_stage_of_hasOpenSublevelTerminationHypotheses
      C h_term this
    exact hn k hk hs
  refine ⟨ha, ?_, hp⟩
  intro k hk hns hacc
  have hc : method.η < ‖method.direction k‖ := lt_of_not_ge hns
  obtain ⟨he, hdesc | hs⟩ := method.trialStep k hk hc
  · exact hdesc
  have hprev : k ∈ method.activeSet (k + 1) := by
    rw [method.activeSet_succ k hk hc, method.iterate_succ_of_accepting k hk hc hacc]
    exact Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem (hmem _ hk), by
      rw [norm_sub_rev]
      exact hs.trans (mul_le_of_le_one_left method.ε_pos.le method.m₃_lt_one.le)⟩
  have hg := hactive (k + 1) (by omega) k hprev
  rw [method.iterate_succ_of_accepting k hk hc hacc] at hg
  have hsub := (isSubgradientAt_iff _ _ _).mp hg (method.iterate k)
  have hdiff : method.iterate k - method.trialPoint k =
      -(method.stepSize k • method.direction k) := by rw [he]; abel
  rw [hdiff, inner_neg_right, real_inner_smul_right] at hsub
  have hstep := ha k hk hns hacc
  have hm := method.m₂_lt_m₁.trans (method.m₁_lt_one_half.trans (by norm_num : (1 : ℝ)/2 < 1))
  unfold SatisfiesSufficientDescentStep
  linarith [mul_le_mul_of_nonneg_left (slope_le hk (hmem k hk)) hstep,
    mul_le_mul_of_nonneg_right hm.le (mul_nonneg hstep (sq_nonneg ‖method.direction k‖))]

end MinimumNormConjugateSubgradientMethod

/-- The full open-sublevel formulation with the explicit line-search control. -/
theorem Chapter14.exists_stopping_stage_1452
    (method : MinimumNormConjugateSubgradientMethod n)
    (C : ℝ)
    (h_convex : ConvexOn ℝ Set.univ method.objective)
    {U : Set (Chapter14.Point n)}
    (hU_open : IsOpen U)
    (h_initialSublevel_subset :
      method.objective ⁻¹' Set.Iic (method.objective method.initialPoint) ⊆ U)
    (h_subgradient_bound :
      ∀ ⦃z ξ : Chapter14.Point n⦄,
        z ∈ U →
        IsSubgradientAt method.objective z ξ →
          ‖ξ‖ ≤ C)
    (h_shifted_values_bddBelow :
      BddBelow (Set.range (method.objective ∘ method.shiftedIterate)))
    (h : method.SearchControl) :
    ∃ k : ℕ, 1 ≤ k ∧ method.stopsAt k :=
  MinimumNormConjugateSubgradientMethod.exists_stopping_stage_of_hasOpenSublevelTerminationHypotheses
    method
    C
    ⟨h_convex, hU_open, h_initialSublevel_subset, h_subgradient_bound,
      h_shifted_values_bddBelow⟩ h
