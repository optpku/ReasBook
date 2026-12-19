/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Mathlib.Order.Filter.Extr
import Mathlib.Order.Filter.ENNReal
import Mathlib.Data.Set.Finite.Lemmas
import SunYuanOptimizationTheoryMethods.Chapter01.Theorem_1_3_19
import SunYuanOptimizationTheoryMethods.Chapter06.Algorithm_6_1_1
import SunYuanOptimizationTheoryMethods.Chapter06.Assumption_6_1_extra_2
import SunYuanOptimizationTheoryMethods.Chapter06.Lemma_6_1_7
import SunYuanOptimizationTheoryMethods.Chapter06.Theorem_6_1_9.AssumptionA0SourceFaithful
import SunYuanOptimizationTheoryMethods.Chapter06.Theorem_6_1_9.FaithfulRun

noncomputable section

open Filter
open scoped Matrix.Norms.L2Operator

variable {n : ℕ}

-- Local declaration justification (source-local notation): this item is fixed to the concrete
-- Chapter 6 ambient space `ℝ^n = EuclideanSpace ℝ (Fin n)`, and the alias stays local to this
-- source-facing theorem file rather than introducing a reusable owner-level synonym.
local notation "Point" => EuclideanSpace ℝ (Fin n)

namespace TrustRegionAlgorithm

/-- Helper for Chapter06 Theorem 6.1.9: on a faithful run with infinitely many active-successful
iterations, every index lies before some later active textbook stage, hence every iteration is
active. -/
private lemma activeAt_of_hasInfinitelyManySuccessfulIterations_faithful
    {f : Point → ℝ} (A : TrustRegionAlgorithm.ExactFaithfulRun n f)
    (hSuccessful : A.hasInfinitelyManySuccessfulIterations) :
    ∀ k : ℕ, A.activeAt k := by
  intro k
  obtain ⟨j, hjSuccessful, hjgt⟩ := Set.Infinite.exists_gt hSuccessful k
  -- Any later active stage is already a genuine textbook stage on a faithful run.
  exact A.textbookStageAt_of_activeAt hjSuccessful.1 k (Nat.le_of_lt hjgt)

/-- Helper for Chapter06 Theorem 6.1.9: a finite set of natural-number indices has an empty
tail. -/
private lemma exists_tail_not_mem_of_finite
    {S : Set ℕ} (hS : S.Finite) :
    ∃ N : ℕ, ∀ k ≥ N, k ∉ S := by
  classical
  by_cases hNonempty : S.Nonempty
  · rcases Set.exists_max_image S id hS hNonempty with ⟨m, hm, hmax⟩
    refine ⟨m + 1, ?_⟩
    intro k hk hkS
    exact (Nat.not_succ_le_self m) (le_trans hk (hmax k hkS))
  · refine ⟨0, ?_⟩
    intro k _ hkS
    exact hNonempty ⟨k, hkS⟩

/-- Helper for Chapter06 Theorem 6.1.9: every active successful iteration strictly lowers the
objective value. -/
private lemma objective_strictDecrease_of_activeSuccessful
    {f : Point → ℝ} (A : TrustRegionAlgorithm n f)
    {k : ℕ} (hk : A.activeAt k) (hSuccessful : A.successfulAt k) :
    f (A.x (k + 1)) < f (A.x k) := by
  -- Successful iterations compare the actual reduction to a positive fraction of the predicted
  -- reduction, so the accepted iterate strictly lowers the objective.
  have hPredPos : 0 < (A.subproblem k).predictedReduction (A.s k) :=
    A.predictedReduction_pos_of_activeAt k hk
  have hActualLower :
      A.η1 * (A.subproblem k).predictedReduction (A.s k) ≤
        TrustRegionSubproblem.actualReduction (A.x k) f (A.s k) := by
    have hSuccessful' :
        A.η1 ≤
          TrustRegionSubproblem.actualReduction (A.x k) f (A.s k) /
            (A.subproblem k).predictedReduction (A.s k) := by
      simpa [TrustRegionAlgorithm.subproblem, TrustRegionAlgorithm.successfulAt,
        A.ratio_eq k hk, TrustRegionSubproblem.reductionRatio_eq] using hSuccessful
    exact (le_div_iff₀ hPredPos).mp hSuccessful'
  have hActualPos :
      0 < TrustRegionSubproblem.actualReduction (A.x k) f (A.s k) := by
    exact lt_of_lt_of_le (mul_pos A.eta1_pos hPredPos) hActualLower
  have hxSucc : A.x (k + 1) = A.x k + A.s k := by
    rw [A.iterate_update k hk]
    exact if_pos hSuccessful
  have hDrop :
      f (A.x k + A.s k) < f (A.x k) := by
    simpa [TrustRegionSubproblem.actualReduction_eq_sub, sub_pos] using hActualPos
  simpa [hxSucc] using hDrop

/-- Helper for Chapter06 Theorem 6.1.9: once every iteration is active, the accepted/rejected
update rule keeps all iterates in `lowerLevelSetOn Set.univ f A.x0`. -/
private lemma x_mem_lowerLevelSetOn_univ_of_allActive
    {f : Point → ℝ} (A : TrustRegionAlgorithm n f)
    (hActive : ∀ k : ℕ, A.activeAt k) :
    ∀ k : ℕ, A.x k ∈ lowerLevelSetOn Set.univ f A.x0 := by
  intro k
  induction k with
  | zero =>
      -- The initial iterate is the anchor point of the lower level set.
      rw [A.x_zero, mem_lowerLevelSetOn]
      simp
  | succ k ih =>
      by_cases hSuccessful : A.successfulAt k
      · -- Successful active steps realize an actual objective decrease.
        have hDecrease : f (A.x (k + 1)) < f (A.x k) :=
          A.objective_strictDecrease_of_activeSuccessful (hActive k) hSuccessful
        rw [mem_lowerLevelSetOn] at ih ⊢
        constructor
        · simp
        · exact le_trans (le_of_lt hDecrease) ih.2
      · -- Rejected active steps keep the iterate fixed, so lower-level-set membership persists.
        have hxSucc : A.x (k + 1) = A.x k := by
          rw [A.iterate_update k (hActive k)]
          exact if_neg hSuccessful
        simpa [hxSucc] using ih

/-- Helper for Chapter06 Theorem 6.1.9: once every iteration is active, the objective values are
nonincreasing along the run. -/
private lemma objective_nonincreasing_succ_of_allActive
    {f : Point → ℝ} (A : TrustRegionAlgorithm n f)
    (hActive : ∀ k : ℕ, A.activeAt k) (k : ℕ) :
    f (A.x (k + 1)) ≤ f (A.x k) := by
  by_cases hSuccessful : A.successfulAt k
  · -- Successful active steps strictly lower the objective.
    exact le_of_lt (A.objective_strictDecrease_of_activeSuccessful (hActive k) hSuccessful)
  · -- Rejected active steps keep the iterate fixed, so the objective value is unchanged.
    have hxSucc : A.x (k + 1) = A.x k := by
      rw [A.iterate_update k (hActive k)]
      exact if_neg hSuccessful
    simp [hxSucc]

/-- Helper for Chapter06 Theorem 6.1.9: once every iteration is active, each later objective
value stays below its earlier anchor value. -/
private lemma objective_le_anchor_of_allActive
    {f : Point → ℝ} (A : TrustRegionAlgorithm n f)
    (hActive : ∀ k : ℕ, A.activeAt k) :
    ∀ {N k : ℕ}, N ≤ k → f (A.x k) ≤ f (A.x N) := by
  intro N k hk
  rcases Nat.exists_eq_add_of_le hk with ⟨m, rfl⟩
  induction m with
  | zero =>
      simp
  | succ m ih =>
      -- Apply one monotonicity step and then reuse the anchored tail estimate.
      calc
        f (A.x (N + (m + 1))) = f (A.x (N + m + 1)) := by
          simp [Nat.add_assoc]
        _ ≤ f (A.x (N + m)) := A.objective_nonincreasing_succ_of_allActive hActive (N + m)
        _ ≤ f (A.x N) := ih (Nat.le_add_right N m)

/-- Helper for Chapter06 Theorem 6.1.9: a uniform positive drop on infinitely many indices is
incompatible with a lower-bounded objective range. -/
private lemma finite_of_uniform_positive_drop
    {f : Point → ℝ} (A : TrustRegionAlgorithm n f)
    (hActive : ∀ k : ℕ, A.activeAt k)
    (hObjectiveRangeBddBelow : BddBelow (Set.range fun k : ℕ ↦ f (A.x k)))
    {S : Set ℕ} {c : ℝ}
    (hc : 0 < c)
    (hDrop : ∀ k : ℕ, k ∈ S → c ≤ f (A.x k) - f (A.x (k + 1))) :
    S.Finite := by
  classical
  by_contra hSinf
  have hChoose : ∀ m : ℕ, ∃ k : ℕ, m < k ∧ k ∈ S := by
    intro m
    obtain ⟨k, hkS, hkm⟩ := Set.Infinite.exists_gt hSinf m
    exact ⟨k, hkm, hkS⟩
  let t : ℕ → ℕ :=
    Nat.rec (Classical.choose (hChoose 0)) fun m tm ↦ Classical.choose (hChoose tm)
  have ht_mem : ∀ m : ℕ, t m ∈ S := by
    intro m
    induction m with
    | zero =>
        simpa [t] using (Classical.choose_spec (hChoose 0)).2
    | succ m ih =>
        simpa [t] using (Classical.choose_spec (hChoose (t m))).2
  have ht_step : ∀ m : ℕ, t m < t (m + 1) := by
    intro m
    simpa [t] using (Classical.choose_spec (hChoose (t m))).1
  have ht_bound :
      ∀ m : ℕ, f (A.x (t m + 1)) ≤ f A.x0 - (((m : ℕ) : ℝ) + 1) * c := by
    intro m
    induction m with
    | zero =>
        have hDrop0 : c ≤ f (A.x (t 0)) - f (A.x (t 0 + 1)) :=
          hDrop (t 0) (ht_mem 0)
        have hAnchorAtZero : f (A.x (t 0)) ≤ f (A.x 0) :=
          A.objective_le_anchor_of_allActive hActive (Nat.zero_le _)
        have hAnchor : f (A.x (t 0)) ≤ f A.x0 :=
          by simpa [A.x_zero] using hAnchorAtZero
        have hStep : f (A.x (t 0 + 1)) ≤ f (A.x (t 0)) - c := by
          linarith
        calc
          f (A.x (t 0 + 1)) ≤ f (A.x (t 0)) - c := hStep
          _ ≤ f A.x0 - c := by linarith
          _ = f A.x0 - (((0 : ℕ) : ℝ) + 1) * c := by norm_num
    | succ m ih =>
        have hMonotone :
            f (A.x (t (m + 1))) ≤ f (A.x (t m + 1)) := by
          exact A.objective_le_anchor_of_allActive hActive
            (Nat.succ_le_of_lt (ht_step m))
        have hDropNext :
            c ≤ f (A.x (t (m + 1))) - f (A.x (t (m + 1) + 1)) :=
          hDrop (t (m + 1)) (ht_mem (m + 1))
        have hStep :
            f (A.x (t (m + 1) + 1)) ≤ f (A.x (t (m + 1))) - c := by
          linarith
        calc
          f (A.x (t (m + 1) + 1)) ≤ f (A.x (t (m + 1))) - c := hStep
          _ ≤ f (A.x (t m + 1)) - c := sub_le_sub_right hMonotone c
          _ ≤ (f A.x0 - (((m : ℕ) : ℝ) + 1) * c) - c := sub_le_sub_right ih c
          _ = f A.x0 - ((((m : ℕ) : ℝ) + 1) + 1) * c := by
            ring
          _ = f A.x0 - (((m + 1 : ℕ) : ℝ) + 1) * c := by
            norm_num
  rcases hObjectiveRangeBddBelow with ⟨b, hb⟩
  obtain ⟨M, hM⟩ := exists_nat_gt ((f A.x0 - b) / c)
  have hLarge : f A.x0 - (((M : ℕ) : ℝ) + 1) * c < b := by
    have hMsucc : ((f A.x0 - b) / c) < (((M : ℕ) : ℝ) + 1) := by
      simpa using lt_trans hM (by exact_mod_cast Nat.lt_succ_self M)
    have hMc : f A.x0 - (((M : ℕ) : ℝ) + 1) * c < f A.x0 - ((f A.x0 - b) / c) * c := by
      have hReal : (((f A.x0 - b) / c) : ℝ) * c < ((((M : ℕ) : ℝ) + 1) : ℝ) * c := by
        exact mul_lt_mul_of_pos_right hMsucc hc
      linarith
    have hc_ne : c ≠ 0 := ne_of_gt hc
    have hCancel : f A.x0 - ((f A.x0 - b) / c) * c = b := by
      field_simp [hc_ne]
      ring
    linarith [hMc]
  have hbSeq : b ≤ f (A.x (t M + 1)) :=
    hb ⟨t M + 1, rfl⟩
  have hUpper : f (A.x (t M + 1)) ≤ f A.x0 - (((M : ℕ) : ℝ) + 1) * c :=
    ht_bound M
  linarith

/-- Helper for Chapter06 Theorem 6.1.9: if the objective is bounded below on the source lower
level set, then the objective values along any fully active run are bounded below as well. -/
private lemma objectiveRange_bddBelow
    {f : Point → ℝ} (A : TrustRegionAlgorithm n f)
    (hActive : ∀ k : ℕ, A.activeAt k)
    (hObjectiveLowerBound :
      BddBelow (f '' lowerLevelSetOn Set.univ f A.x0)) :
    BddBelow (Set.range fun k : ℕ ↦ f (A.x k)) := by
  rcases hObjectiveLowerBound with ⟨b, hb⟩
  refine ⟨b, ?_⟩
  rintro y ⟨k, rfl⟩
  exact hb ⟨A.x k, A.x_mem_lowerLevelSetOn_univ_of_allActive hActive k, rfl⟩


/-- Helper for Chapter06 Theorem 6.1.9: if the gradient norm is bounded below by `ε` at an
active successful iteration, then the objective drop admits the source-style lower bound from
Lemma `6.1.5` with any positive uniform Hessian bound `β`. -/
private lemma objectiveDropLowerBound_of_activeSuccessful_of_gradientNorm_ge
    {f : Point → ℝ} (A : TrustRegionAlgorithm n f)
    {β ε : ℝ}
    (hβpos : 0 < β)
    (hhessian : ∀ k : ℕ, (A.subproblem k).hessianOperatorNorm ≤ β)
    {k : ℕ} (hk : A.activeAt k) (hSuccessful : A.successfulAt k)
    (hε_nonneg : 0 ≤ ε)
    (hε : ε ≤ A.gradientNormAt k) :
    ((1 / 2 : ℝ) * A.η1 * A.β₂ * ε) * min (A.Δ k) (ε / β) ≤
      f (A.x k) - f (A.x (k + 1)) := by
  -- First lower-bound the predicted reduction by the source-style `ε`/`β` expression.
  have hPredRaw :
      (if _ : (A.subproblem k).hessianOperatorNorm = 0 then
          (1 / 2 : ℝ) * A.β₂ * A.gradientNormAt k * A.Δ k
        else
          (1 / 2 : ℝ) * A.β₂ * A.gradientNormAt k *
            min (A.Δ k) (A.gradientNormAt k / (A.subproblem k).hessianOperatorNorm)) ≤
        (A.subproblem k).predictedReduction (A.s k) := by
    simpa [TrustRegionAlgorithm.subproblem, TrustRegionAlgorithm.gradientNormAt_eq] using
      (A.subproblem k).predictedReductionLowerBound_ofApproximateSolution
        A.β₂ (A.s k) A.beta2_mem (A.step_isApproximateSolution_of_activeAt k hk)
  have hCoeffNonneg : 0 ≤ (1 / 2 : ℝ) * A.β₂ := by
    nlinarith [A.beta2_mem.1]
  have hPredLower :
      ((1 / 2 : ℝ) * A.β₂ * ε) * min (A.Δ k) (ε / β) ≤
        (A.subproblem k).predictedReduction (A.s k) := by
    by_cases hB : (A.subproblem k).hessianOperatorNorm = 0
    · have hMinNonneg : 0 ≤ min (A.Δ k) (ε / β) := by
        refine le_min (A.delta_mem k).1.le ?_
        exact div_nonneg hε_nonneg hβpos.le
      have hScaled :
          ε * min (A.Δ k) (ε / β) ≤ A.gradientNormAt k * A.Δ k := by
        have hMinLe : min (A.Δ k) (ε / β) ≤ A.Δ k := min_le_left _ _
        have hStep1 :
            ε * min (A.Δ k) (ε / β) ≤ ε * A.Δ k := by
          exact mul_le_mul_of_nonneg_left hMinLe hε_nonneg
        have hStep2 :
            ε * A.Δ k ≤ A.gradientNormAt k * A.Δ k := by
          exact mul_le_mul_of_nonneg_right hε (A.delta_mem k).1.le
        exact le_trans hStep1 hStep2
      calc
        ((1 / 2 : ℝ) * A.β₂ * ε) * min (A.Δ k) (ε / β)
            = ((1 / 2 : ℝ) * A.β₂) * (ε * min (A.Δ k) (ε / β)) := by ring
        _ ≤ ((1 / 2 : ℝ) * A.β₂) * (A.gradientNormAt k * A.Δ k) := by
          exact mul_le_mul_of_nonneg_left hScaled hCoeffNonneg
        _ = (1 / 2 : ℝ) * A.β₂ * A.gradientNormAt k * A.Δ k := by ring
        _ ≤ (A.subproblem k).predictedReduction (A.s k) := by
          simpa [hB] using hPredRaw
    · have hNormB_nonneg : 0 ≤ (A.subproblem k).hessianOperatorNorm := by
        simp [TrustRegionSubproblem.hessianOperatorNorm_eq]
      have hNormB_pos : 0 < (A.subproblem k).hessianOperatorNorm :=
        lt_of_le_of_ne hNormB_nonneg (Ne.symm hB)
      have hQuotLe :
          ε / β ≤ A.gradientNormAt k / (A.subproblem k).hessianOperatorNorm := by
        have hFirst :
            ε / β ≤ ε / (A.subproblem k).hessianOperatorNorm := by
          exact div_le_div_of_nonneg_left hε_nonneg hNormB_pos (hhessian k)
        have hSecond :
            ε / (A.subproblem k).hessianOperatorNorm ≤
              A.gradientNormAt k / (A.subproblem k).hessianOperatorNorm := by
          exact div_le_div_of_nonneg_right hε hNormB_nonneg
        exact le_trans hFirst hSecond
      have hMinNonneg :
          0 ≤ min (A.Δ k) (A.gradientNormAt k / (A.subproblem k).hessianOperatorNorm) := by
        refine le_min (A.delta_mem k).1.le ?_
        have hGradNonneg : 0 ≤ A.gradientNormAt k := by
          simp [TrustRegionAlgorithm.gradientNormAt_eq]
        exact div_nonneg hGradNonneg hNormB_nonneg
      have hScaled :
          ε * min (A.Δ k) (ε / β) ≤
            A.gradientNormAt k *
              min (A.Δ k) (A.gradientNormAt k / (A.subproblem k).hessianOperatorNorm) := by
        have hMinLe :
            min (A.Δ k) (ε / β) ≤
              min (A.Δ k) (A.gradientNormAt k / (A.subproblem k).hessianOperatorNorm) := by
          exact min_le_min_left _ hQuotLe
        have hStep1 :
            ε * min (A.Δ k) (ε / β) ≤
              ε * min (A.Δ k) (A.gradientNormAt k / (A.subproblem k).hessianOperatorNorm) := by
          exact mul_le_mul_of_nonneg_left hMinLe hε_nonneg
        have hStep2 :
            ε * min (A.Δ k) (A.gradientNormAt k / (A.subproblem k).hessianOperatorNorm) ≤
              A.gradientNormAt k *
                min (A.Δ k) (A.gradientNormAt k / (A.subproblem k).hessianOperatorNorm) := by
          exact mul_le_mul_of_nonneg_right hε hMinNonneg
        exact le_trans hStep1 hStep2
      calc
        ((1 / 2 : ℝ) * A.β₂ * ε) * min (A.Δ k) (ε / β)
            = ((1 / 2 : ℝ) * A.β₂) * (ε * min (A.Δ k) (ε / β)) := by ring
        _ ≤ ((1 / 2 : ℝ) * A.β₂) *
            (A.gradientNormAt k *
              min (A.Δ k) (A.gradientNormAt k / (A.subproblem k).hessianOperatorNorm)) := by
          exact mul_le_mul_of_nonneg_left hScaled hCoeffNonneg
        _ = (1 / 2 : ℝ) * A.β₂ * A.gradientNormAt k *
            min (A.Δ k) (A.gradientNormAt k / (A.subproblem k).hessianOperatorNorm) := by ring
        _ ≤ (A.subproblem k).predictedReduction (A.s k) := by
          simpa [hB] using hPredRaw
  -- Successful iterations turn the predicted reduction lower bound into an actual objective drop.
  have hActualLower :
      A.η1 * (A.subproblem k).predictedReduction (A.s k) ≤
        TrustRegionSubproblem.actualReduction (A.x k) f (A.s k) := by
    have hSuccessful' :
        A.η1 ≤
          TrustRegionSubproblem.actualReduction (A.x k) f (A.s k) /
            (A.subproblem k).predictedReduction (A.s k) := by
      simpa [TrustRegionAlgorithm.subproblem, TrustRegionAlgorithm.successfulAt,
        A.ratio_eq k hk, TrustRegionSubproblem.reductionRatio_eq] using hSuccessful
    have hPredPos : 0 < (A.subproblem k).predictedReduction (A.s k) :=
      A.predictedReduction_pos_of_activeAt k hk
    exact (le_div_iff₀ hPredPos).mp hSuccessful'
  have hScaledActual :
      A.η1 * (((1 / 2 : ℝ) * A.β₂ * ε) * min (A.Δ k) (ε / β)) ≤
        TrustRegionSubproblem.actualReduction (A.x k) f (A.s k) := by
    have hScale : A.η1 * (((1 / 2 : ℝ) * A.β₂ * ε) * min (A.Δ k) (ε / β)) ≤
        A.η1 * (A.subproblem k).predictedReduction (A.s k) := by
      exact mul_le_mul_of_nonneg_left hPredLower A.eta1_pos.le
    exact le_trans hScale hActualLower
  have hxSucc : A.x (k + 1) = A.x k + A.s k := by
    rw [A.iterate_update k hk]
    exact if_pos hSuccessful
  calc
    ((1 / 2 : ℝ) * A.η1 * A.β₂ * ε) * min (A.Δ k) (ε / β)
        = A.η1 * (((1 / 2 : ℝ) * A.β₂ * ε) * min (A.Δ k) (ε / β)) := by ring
    _ ≤ TrustRegionSubproblem.actualReduction (A.x k) f (A.s k) := hScaledActual
    _ = f (A.x k) - f (A.x (k + 1)) := by
      simp [TrustRegionSubproblem.actualReduction_eq_sub, hxSucc]

/-- Helper for Chapter06 Theorem 6.1.9: on a tail where `‖g_k‖ ≥ ε > 0`, active-successful
indices with radius at least `δ` force a uniform positive objective drop and are therefore
finite. -/
private lemma finiteTailActiveSuccessful_of_radius_ge
    {f : Point → ℝ} (A : TrustRegionAlgorithm n f)
    (hActive : ∀ k : ℕ, A.activeAt k)
    (hRangeBddBelow : BddBelow (Set.range fun k : ℕ ↦ f (A.x k)))
    {β ε : ℝ}
    (hβpos : 0 < β)
    (hεpos : 0 < ε)
    (hhessian : ∀ k : ℕ, (A.subproblem k).hessianOperatorNorm ≤ β)
    {N : ℕ} (hTailGrad : ∀ k ≥ N, ε ≤ A.gradientNormAt k)
    {δ : ℝ} (hδ : 0 < δ) :
    ({k : ℕ | N ≤ k ∧ A.activeSuccessfulAt k ∧ δ ≤ A.Δ k}).Finite := by
  let c : ℝ := ((1 / 2 : ℝ) * A.η1 * A.β₂ * ε) * min δ (ε / β)
  have hCoeffPos : 0 < (1 / 2 : ℝ) * A.η1 * A.β₂ * ε := by
    have hHalfPos : 0 < (1 / 2 : ℝ) := by norm_num
    exact mul_pos (mul_pos (mul_pos hHalfPos A.eta1_pos) A.beta2_mem.1) hεpos
  have hMinPos : 0 < min δ (ε / β) := by
    refine lt_min_iff.mpr ?_
    constructor
    · exact hδ
    · exact div_pos hεpos hβpos
  have hc : 0 < c := by
    exact mul_pos hCoeffPos hMinPos
  let S : Set ℕ := {k : ℕ | N ≤ k ∧ A.activeSuccessfulAt k ∧ δ ≤ A.Δ k}
  have hCoeffNonneg : 0 ≤ (1 / 2 : ℝ) * A.η1 * A.β₂ * ε := by
    exact le_of_lt hCoeffPos
  have hDrop :
      ∀ k : ℕ, k ∈ S → c ≤ f (A.x k) - f (A.x (k + 1)) := by
    intro k hkS
    rcases hkS with ⟨hkN, hkActiveSuccessful, hkδ⟩
    have hBase :=
      A.objectiveDropLowerBound_of_activeSuccessful_of_gradientNorm_ge
        hβpos hhessian hkActiveSuccessful.1 hkActiveSuccessful.2 hεpos.le (hTailGrad k hkN)
    have hMinLe : min δ (ε / β) ≤ min (A.Δ k) (ε / β) := by
      exact min_le_min hkδ le_rfl
    have hScale :
        c ≤ ((1 / 2 : ℝ) * A.η1 * A.β₂ * ε) * min (A.Δ k) (ε / β) := by
      exact mul_le_mul_of_nonneg_left hMinLe hCoeffNonneg
    exact le_trans hScale hBase
  simpa [S, c] using A.finite_of_uniform_positive_drop hActive hRangeBddBelow hc hDrop

/-- Helper for Chapter06 Theorem 6.1.9: a very successful step with radius below `δ / γ₂` keeps
the next radius below `δ`. -/
private lemma delta_succ_lt_of_verySuccessful_of_lt_div_gamma2
    {f : Point → ℝ} (A : TrustRegionAlgorithm n f)
    {δ : ℝ} (hδpos : 0 < δ)
    {k : ℕ} (hkActive : A.activeAt k) (hkVery : A.verySuccessfulAt k)
    (hkSmall : A.Δ k < δ / A.γ2) :
    A.Δ (k + 1) < δ := by
  have hγ2pos : 0 < A.γ2 := lt_trans zero_lt_one A.gamma2_gt_one
  have hγ2Small : A.γ2 * A.Δ k < δ := by
    simpa [mul_comm] using (lt_div_iff₀ hγ2pos).mp hkSmall
  by_cases hBoundary : ‖A.s k‖ = A.Δ k
  · have hExpand := A.radius_expand k hkActive hkVery hBoundary
    have hUpper : A.Δ (k + 1) ≤ A.γ2 * A.Δ k := by
      exact le_trans hExpand.2 (min_le_left _ _)
    exact lt_of_le_of_lt hUpper hγ2Small
  · have hInterior : ‖A.s k‖ < A.Δ k := by
      exact lt_of_le_of_ne (A.step_feasible_of_activeAt k hkActive) hBoundary
    have hKeep := A.radius_keep_of_verySuccessfulInterior k hkActive hkVery hInterior
    have hDivLt : δ / A.γ2 < δ := by
      rw [div_lt_iff₀ hγ2pos]
      nlinarith [hδpos, A.gamma2_gt_one]
    exact lt_of_le_of_lt hKeep.2 (lt_trans hkSmall hDivLt)

/-- Helper for Chapter06 Theorem 6.1.9: once all sufficiently late successful iterations have
radius below `δ / γ₂`, the whole later radius sequence stays below `δ`. -/
private lemma eventually_radius_lt_of_successfulSmallTail
    {f : Point → ℝ} (A : TrustRegionAlgorithm n f)
    (hActive : ∀ k : ℕ, A.activeAt k)
    {δ : ℝ} (hδ : 0 < δ)
    {N0 : ℕ} (hSuccessfulSmall : ∀ k ≥ N0, A.successfulAt k → A.Δ k < δ / A.γ2)
    (hInf : A.hasInfinitelyManySuccessfulIterations) :
    ∃ K : ℕ, ∀ k ≥ K, A.Δ k < δ := by
  obtain ⟨k0, hk0ActiveSuccessful, hk0gt⟩ := Set.Infinite.exists_gt hInf N0
  have hγ2pos : 0 < A.γ2 := lt_trans zero_lt_one A.gamma2_gt_one
  have hDivLt : δ / A.γ2 < δ := by
    rw [div_lt_iff₀ hγ2pos]
    nlinarith [hδ, A.gamma2_gt_one]
  have hk0Small : A.Δ k0 < δ / A.γ2 :=
    hSuccessfulSmall k0 (Nat.le_of_lt hk0gt) hk0ActiveSuccessful.2
  have hTail : ∀ m : ℕ, A.Δ (k0 + m) < δ := by
    intro m
    induction m with
    | zero =>
        -- The starting successful index already lies in the small-radius regime.
        exact lt_trans hk0Small hDivLt
    | succ m ih =>
        by_cases hSucc : A.successfulAt (k0 + m)
        · have hSmall :
            A.Δ (k0 + m) < δ / A.γ2 := by
            exact hSuccessfulSmall (k0 + m)
              (le_trans (Nat.le_of_lt hk0gt) (Nat.le_add_right k0 m)) hSucc
          by_cases hVery : A.verySuccessfulAt (k0 + m)
          · -- Very successful late steps stay below `δ` by the standard `γ₂` bridge.
            simpa [Nat.add_assoc] using
              A.delta_succ_lt_of_verySuccessful_of_lt_div_gamma2 hδ
                (hActive (k0 + m)) hVery hSmall
          · -- Successful but not very successful late steps use the keep branch, so their next
            -- radius is bounded by the current small radius.
            have hKeep :
                A.Δ (k0 + m + 1) ≤ A.Δ (k0 + m) := by
              have hr : A.r (k0 + m) < A.η2 := lt_of_not_ge hVery
              exact (A.radius_keep (k0 + m) (hActive (k0 + m)) hSucc hr).2
            exact lt_of_le_of_lt hKeep (lt_trans hSmall hDivLt)
        · -- Unsuccessful late steps shrink the radius by `γ₁ < 1`, so the inductive bound
          -- remains strict.
          have hShrink :
              A.Δ (k0 + m + 1) ≤ A.γ1 * A.Δ (k0 + m) :=
            (A.radius_shrink (k0 + m) (hActive (k0 + m)) (lt_of_not_ge hSucc)).2
          have hMulLt : A.γ1 * A.Δ (k0 + m) < δ := by
            nlinarith [ih, A.gamma1_mem.2, (A.delta_mem (k0 + m)).1]
          exact lt_of_le_of_lt hShrink hMulLt
  refine ⟨k0, ?_⟩
  intro k hk
  rcases Nat.exists_eq_add_of_le hk with ⟨m, rfl⟩
  simpa [Nat.add_assoc] using hTail m

/-- Helper for Chapter06 Theorem 6.1.9: if the objective is bounded below on the source lower
level set, then no positive number can be an eventual lower bound for `A.gradientNormAt` along
an exact-stopping faithful run with infinitely many successful iterations. -/
theorem noPositiveEventualLowerBound_gradientNorm
    {f : Point → ℝ} (A : TrustRegionAlgorithm.ExactFaithfulRun n f)
    [TrustRegionAssumptionA0SourceFaithful f A.x0 A.subproblem A.s]
    [TrustRegionAlgorithm.TrustRegionAssumptionA0ClosureTrialNeighborhood f A.x0 A.subproblem A.s]
    [TrustRegionAlgorithm.TrustRegionAssumptionA0Step6SourceFaithful A.toTrustRegionAlgorithm]
    (hSuccessful : A.hasInfinitelyManySuccessfulIterations) :
    ∀ ε > 0, ¬ ∀ᶠ k : ℕ in atTop, ε ≤ A.gradientNormAt k := by
  intro ε hε hEventually
  let hA0Source :
      TrustRegionAssumptionA0SourceFaithful f A.x0 A.subproblem A.s := inferInstance
  let hA0 : TrustRegionAssumptionA0 f A.x0 A.subproblem A.s := inferInstance
  rcases Filter.eventually_atTop.1 hEventually with ⟨N, hTailGrad⟩
  have hActiveAll : ∀ k : ℕ, A.activeAt k :=
    TrustRegionAlgorithm.activeAt_of_hasInfinitelyManySuccessfulIterations_faithful A hSuccessful
  have hRangeBddBelow :
      BddBelow (Set.range fun k : ℕ ↦ f (A.x k)) :=
    A.objectiveRange_bddBelow hActiveAll hA0Source.objectiveLowerBound
  obtain ⟨β0, hβ0_nonneg, hhessian0⟩ := hA0.hessianBound_nonneg
  let β : ℝ := β0 + 1
  have hβpos : 0 < β := by
    dsimp [β]
    linarith
  have hhessian : ∀ k : ℕ, (A.subproblem k).hessianOperatorNorm ≤ β := by
    intro k
    dsimp [β]
    linarith [hhessian0 k]
  obtain ⟨deltaTilde, hDeltaTildePos, hThreshold⟩ :=
    A.toTrustRegionAlgorithm.existsVerySuccessfulThreshold_of_gradientLowerBound hε
  have hγ2pos : 0 < A.γ2 := lt_trans zero_lt_one A.gamma2_gt_one
  have hLargeFinite :
      ({k : ℕ | N ≤ k ∧ A.activeSuccessfulAt k ∧ deltaTilde / A.γ2 ≤ A.Δ k}).Finite := by
    simpa using
      A.finiteTailActiveSuccessful_of_radius_ge hActiveAll hRangeBddBelow
        hβpos hε hhessian hTailGrad (div_pos hDeltaTildePos hγ2pos)
  rcases exists_tail_not_mem_of_finite hLargeFinite with ⟨Nlarge, hLargeTail⟩
  let N0 : ℕ := max N Nlarge
  have hSuccessfulSmall : ∀ k ≥ N0, A.successfulAt k → A.Δ k < deltaTilde / A.γ2 := by
    intro k hk hSucc
    have hkN : N ≤ k := le_trans (le_max_left N Nlarge) hk
    have hkLarge : Nlarge ≤ k := le_trans (le_max_right N Nlarge) hk
    have hkNotMem :
        k ∉ {k : ℕ | N ≤ k ∧ A.activeSuccessfulAt k ∧ deltaTilde / A.γ2 ≤ A.Δ k} :=
      hLargeTail k hkLarge
    by_contra hNotSmall
    exact hkNotMem ⟨hkN, ⟨hActiveAll k, hSucc⟩, le_of_not_gt hNotSmall⟩
  obtain ⟨K0, hRadiusTail⟩ :=
    A.eventually_radius_lt_of_successfulSmallTail hActiveAll hDeltaTildePos
      hSuccessfulSmall hSuccessful
  have hTailVerySuccessful : ∀ k ≥ max K0 N, A.verySuccessfulAt k := by
    intro k hk
    exact (hThreshold k (fun j _ ↦ hActiveAll j) (hTailGrad k ((le_max_right _ _).trans hk))
      (hRadiusTail k ((le_max_left _ _).trans hk))).1
  have hTailRadiusStep : ∀ k ≥ max K0 N, A.Δ k ≤ A.Δ (k + 1) := by
    intro k hk
    exact A.toTrustRegionAlgorithm.delta_nondecreasing_of_textbookStageAt_verySuccessful
      (fun j _ ↦ hActiveAll j) (hTailVerySuccessful k hk)
  have hTailSuccessful : ∀ k ≥ max K0 N, A.successfulAt k := by
    intro k hk
    exact le_trans A.eta1_le_eta2 (hTailVerySuccessful k hk)
  let K : ℕ := max K0 N
  have hRadiusAnchor :
      ∀ {k : ℕ}, K ≤ k → A.Δ K ≤ A.Δ k := by
    intro k hk
    rcases Nat.exists_eq_add_of_le hk with ⟨m, rfl⟩
    induction m with
    | zero =>
        simp
    | succ m ih =>
        have hStep :
            A.Δ (K + m) ≤ A.Δ (K + m + 1) := by
          exact hTailRadiusStep (K + m)
            (Nat.le_add_right K m)
        calc
          A.Δ K ≤ A.Δ (K + m) := ih (Nat.le_add_right K m)
          _ ≤ A.Δ (K + m + 1) := hStep
  let c : ℝ := ((1 / 2 : ℝ) * A.η1 * A.β₂ * ε) * min (A.Δ K) (ε / β)
  have hCoeffPos : 0 < (1 / 2 : ℝ) * A.η1 * A.β₂ * ε := by
    have hHalfPos : 0 < (1 / 2 : ℝ) := by norm_num
    exact mul_pos (mul_pos (mul_pos hHalfPos A.eta1_pos) A.beta2_mem.1) hε
  have hc : 0 < c := by
    -- The late radius tail is positive and nondecreasing, so the source drop lower bound
    -- becomes a uniform positive constant on the whole tail.
    dsimp [c]
    refine mul_pos hCoeffPos ?_
    refine lt_min_iff.mpr ?_
    constructor
    · exact (A.delta_mem K).1
    · exact div_pos hε hβpos
  have hDrop :
      ∀ k : ℕ, k ∈ {k : ℕ | K ≤ k} → c ≤ f (A.x k) - f (A.x (k + 1)) := by
    intro k hkK

    have hkN : N ≤ k := le_trans (le_max_right K0 N) hkK
    have hBase :=
      A.objectiveDropLowerBound_of_activeSuccessful_of_gradientNorm_ge
        hβpos hhessian (hActiveAll k) (hTailSuccessful k hkK) hε.le (hTailGrad k hkN)
    have hCoeffNonneg : 0 ≤ (1 / 2 : ℝ) * A.η1 * A.β₂ * ε := le_of_lt hCoeffPos
    have hMinLe : min (A.Δ K) (ε / β) ≤ min (A.Δ k) (ε / β) := by
      exact min_le_min (hRadiusAnchor hkK) le_rfl
    have hScale :
        c ≤ ((1 / 2 : ℝ) * A.η1 * A.β₂ * ε) * min (A.Δ k) (ε / β) := by
      dsimp [c]
      exact mul_le_mul_of_nonneg_left hMinLe hCoeffNonneg
    exact le_trans hScale hBase
  have hTailFinite : ({k : ℕ | K ≤ k}).Finite := by
    simpa [c] using A.finite_of_uniform_positive_drop hActiveAll hRangeBddBelow hc hDrop
  exact (Set.Ici_infinite K).not_finite hTailFinite

end TrustRegionAlgorithm

/-- Helper for Chapter06 Theorem 6.1.9: the Chapter 6 contradiction lemma rules out any
positive eventual lower bound for the gradient norm sequence in existential form. -/
private lemma noPositiveEventualLowerBoundGradientNormExistsForm
    {f : Point → ℝ} (A : TrustRegionAlgorithm.ExactFaithfulRun n f)
    [TrustRegionAlgorithm.TrustRegionAssumptionA0SourceFaithful f A.x0 A.subproblem A.s]
    [TrustRegionAlgorithm.TrustRegionAssumptionA0ClosureTrialNeighborhood f A.x0 A.subproblem A.s]
    [TrustRegionAlgorithm.TrustRegionAssumptionA0Step6SourceFaithful A.toTrustRegionAlgorithm]
    (hSuccessful : A.hasInfinitelyManySuccessfulIterations) :
    ¬ ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ k : ℕ in atTop, δ ≤ A.gradientNormAt k := by
  -- Repackage the owner-level contradiction output into the existential form expected by the
  -- generic `liminf` lemma.
  rintro ⟨δ, hδ, hEvent⟩
  exact TrustRegionAlgorithm.noPositiveEventualLowerBound_gradientNorm A hSuccessful δ hδ hEvent

/-- Helper for Chapter06 Theorem 6.1.9: a nonnegative real sequence whose tail is not bounded
below by any positive constant has `Filter.liminf` equal to `0`. -/
private theorem liminf_eq_zero_of_noPositiveEventualLowerBound
    (u : ℕ → ℝ)
    (hu_nonneg : ∀ k : ℕ, 0 ≤ u k)
    (h_noLower :
      ¬ ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ k : ℕ in atTop, δ ≤ u k) :
    Filter.liminf u Filter.atTop = 0 := by
  let uNN : ℕ → NNReal := fun k ↦ ⟨u k, hu_nonneg k⟩
  have hNN : Filter.liminf uNN Filter.atTop = 0 := by
    by_contra hliminf
    have hpos : 0 < Filter.liminf uNN Filter.atTop := by
      exact pos_iff_ne_zero.mpr hliminf
    have hhalf :
        Filter.liminf uNN Filter.atTop / 2 <
          Filter.liminf uNN Filter.atTop := by
      -- Halving a positive liminf produces a strictly smaller positive lower bound candidate.
      simpa using half_lt_self hpos
    have hEvent :
        ∀ᶠ k : ℕ in atTop,
          Filter.liminf uNN Filter.atTop / 2 < uNN k := by
      -- The `NNReal` liminf API turns positivity into an eventual tail lower bound.
      exact eventually_lt_of_lt_liminf hhalf ⟨0, by simp⟩
    have hEventReal :
        ∀ᶠ k : ℕ in atTop,
          ((Filter.liminf uNN Filter.atTop / 2 : NNReal) : ℝ) ≤ u k := by
      -- Transport the eventual `NNReal` lower bound back to the original real sequence.
      filter_upwards [hEvent] with k hk
      have hkReal :
          ((Filter.liminf uNN Filter.atTop / 2 : NNReal) : ℝ) < u k := by
        exact_mod_cast hk
      exact le_of_lt hkReal
    exact
      h_noLower
        ⟨((Filter.liminf uNN Filter.atTop / 2 : NNReal) : ℝ), by positivity, hEventReal⟩
  have hCast : ((Filter.liminf uNN Filter.atTop : NNReal) : ℝ) = 0 := by
    exact_mod_cast hNN
  -- `NNReal.toReal_liminf` identifies the real liminf with the transported `NNReal` liminf.
  change Filter.liminf (fun k : ℕ ↦ ((uNN k : NNReal) : ℝ)) Filter.atTop = 0
  simpa [uNN] using
    (NNReal.toReal_liminf.trans hCast)

/-- Chapter06 Theorem 6.1.9: let Assumption `(A₀)` hold. If Algorithm `6.1.1` has infinitely many
successful iterations, then the gradient sequence satisfies
`liminf_(k → ∞) ‖g_k‖ = 0`. The labeled theorem is stated on the source-faithful
`TrustRegionAlgorithm.ExactFaithfulRun` owner so that the quantified object is a genuine
Chapter 6 execution, ruling out post-termination restart behavior while keeping the exact
stopping rule packaged in the owner instead of as an extra theorem hypothesis. The source proof's
contradiction step also uses that `f` is bounded below on the initial lower level set, so this
item packages that side condition into the source-faithful companion assumption class
`TrustRegionAlgorithm.TrustRegionAssumptionA0SourceFaithful` extending `(A₀)`. The conclusion
is written as
`liminf A.gradientNormAt atTop = 0`.
-/
theorem trustRegionAlgorithm_liminf_gradientNorm_eq_zero
    {f : Point → ℝ} (A : TrustRegionAlgorithm.ExactFaithfulRun n f)
    [TrustRegionAlgorithm.TrustRegionAssumptionA0SourceFaithful f A.x0 A.subproblem A.s]
    [TrustRegionAlgorithm.TrustRegionAssumptionA0ClosureTrialNeighborhood f A.x0 A.subproblem A.s]
    [TrustRegionAlgorithm.TrustRegionAssumptionA0Step6SourceFaithful A.toTrustRegionAlgorithm]
    (hSuccessful : A.hasInfinitelyManySuccessfulIterations) :
    liminf A.gradientNormAt atTop = 0 := by
  -- Reuse the established Chapter 6 contradiction lemma, then close the endpoint with the
  -- generic nonnegative-sequence `liminf = 0` criterion.
  refine liminf_eq_zero_of_noPositiveEventualLowerBound A.gradientNormAt ?_ ?_
  · -- Gradient norms are nonnegative pointwise.
    intro k
    simp [TrustRegionAlgorithm.gradientNormAt_eq]
  · -- The contradiction lemma already rules out any positive eventual lower bound.
    exact noPositiveEventualLowerBoundGradientNormExistsForm A hSuccessful
