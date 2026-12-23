/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter13.Theorem_13_4_5.Model
import ReasLib.Optimization.TrustRegion.Residual
import ReasLib.Optimization.TrustRegion.NullSpaceDecrease

noncomputable section

open Filter Topology SunYuanProjection
open scoped Matrix Matrix.Norms.L2Operator RealInnerProductSpace

namespace AdaptivePenaltyNullSpaceMethod

variable {ambientDim constraintDim tangentDim : ℕ}

local notation "Point" => EuclideanSpace ℝ (Fin ambientDim)
local notation "Method" => AdaptivePenaltyNullSpaceMethod ambientDim constraintDim tangentDim

/-- Helper for Chapter13 Theorem 13.4.5: every Step-2 residual is nonnegative because it is a
sum of two norms. -/
theorem stoppingResidual_nonneg
    (method : Method) (k : ℕ) :
    0 ≤ method.stoppingResidual k := by
  -- Normalize once to the owner-level residual and use norm nonnegativity.
  rw [method.stoppingResidual_eq, nullSpaceStoppingResidual_eq]
  positivity

/-- Helper for Chapter13 Theorem 13.4.5: every nonterminated stage has strictly positive
stopping residual because the stored termination test is `method.stoppingResidual k ≤ method.ε`
and `method.ε` is nonnegative. -/
theorem stoppingResidual_pos_of_not_terminated
    (method : Method) {k : ℕ}
    (_hk : 1 ≤ k) (h_not_term : ¬ method.terminatedAt k) :
    0 < method.stoppingResidual k := by
  -- Route correction: this bridge works directly with the owner-level stopping test instead of
  -- repeatedly unfolding the residual formula inside later finite-prefix arguments.
  have hε_lt : method.ε < method.stoppingResidual k := by
    by_contra h_le
    exact h_not_term ((method.terminatedAt_iff k).2 (not_lt.mp h_le))
  exact lt_of_le_of_lt method.epsilon_nonneg hε_lt

/-- Helper for Chapter13 Theorem 13.4.5: a bounded stagewise range provides a uniform norm bound
on that sequence. -/
theorem exists_norm_bound_of_isBoundedRange
    {α : Type*} [SeminormedAddCommGroup α]
    (u : ℕ → α)
    (h_bounded : Bornology.IsBounded (Set.range u)) :
    ∃ R : ℝ, ∀ k : ℕ, ‖u k‖ ≤ R := by
  -- Convert boundedness of the range into membership in one closed ball centered at `0`.
  obtain ⟨R, hR_ball⟩ := h_bounded.subset_closedBall (0 : α)
  refine ⟨R, ?_⟩
  intro k
  have hkBall : u k ∈ Metric.closedBall (0 : α) R := hR_ball ⟨k, rfl⟩
  simpa [Metric.mem_closedBall, dist_eq_norm] using hkBall

/-- Helper for Chapter13 Theorem 13.4.5: the source envelope
`M_k = method.hessianNormEnvelope k` is monotone in the book index because each new stage only
enlarges the supremum window `Finset.Icc 0 k`. -/
theorem hessianNormEnvelope_monotone
    (method : Method) :
    Monotone method.hessianNormEnvelope := by
  intro a b hab
  -- Compare the two envelope suprema through the inclusion `Icc 0 a ⊆ Icc 0 b`.
  rw [method.hessianNormEnvelope_eq, method.hessianNormEnvelope_eq]
  have hsup :
      (Finset.Icc 0 a).sup' (Finset.nonempty_Icc.mpr (Nat.zero_le a))
          (fun j ↦ if j = 0 then 0 else ‖method.hessianApproximation j‖₂) ≤
        (Finset.Icc 0 b).sup' (Finset.nonempty_Icc.mpr (Nat.zero_le b))
          (fun j ↦ if j = 0 then 0 else ‖method.hessianApproximation j‖₂) := by
    have hbound :
        ∀ i ∈ Finset.Icc 0 a,
          (if i = 0 then 0 else ‖method.hessianApproximation i‖₂ : ℝ) ≤
            (Finset.Icc 0 b).sup' (Finset.nonempty_Icc.mpr (Nat.zero_le b))
              (fun j : ℕ ↦ (if j = 0 then 0 else ‖method.hessianApproximation j‖₂ : ℝ)) := by
      intro i hi
      refine Finset.le_sup'
        (fun j : ℕ ↦ (if j = 0 then 0 else ‖method.hessianApproximation j‖₂ : ℝ)) ?_
      rcases Finset.mem_Icc.mp hi with ⟨hi0, hia⟩
      exact Finset.mem_Icc.mpr ⟨hi0, le_trans hia hab⟩
    exact Finset.sup'_le
      (Finset.nonempty_Icc.mpr (Nat.zero_le a))
      (fun j : ℕ ↦ (if j = 0 then 0 else ‖method.hessianApproximation j‖₂ : ℝ))
      hbound
  simpa [add_comm] using add_le_add_left hsup 1

/-- Helper for Chapter13 Theorem 13.4.5: boundedness of the shifted pseudoinverse sequence yields
the corresponding source-style stagewise operator-norm bound `‖A_k⁺‖₂ ≤ AplusBar` for every
`k ≥ 1`. -/
theorem exists_pseudoinverseStageBound
    (method : Method)
    (h_pseudoinverse_stages_bounded :
      Bornology.IsBounded (Set.range fun k : ℕ ↦ method.aPseudoInverse (k + 1))) :
    ∃ AplusBar : ℝ, ∀ k : ℕ, 1 ≤ k → ‖method.aPseudoInverse k‖₂ ≤ AplusBar := by
  rcases
      exists_norm_bound_of_isBoundedRange
        (fun j : ℕ ↦ method.aPseudoInverse (j + 1))
        h_pseudoinverse_stages_bounded with
    ⟨AplusBar, hAplusBar⟩
  refine ⟨AplusBar, ?_⟩
  intro k hk
  cases k with
  | zero =>
      cases hk
  | succ j =>
      simpa using hAplusBar j

/-- Helper for Chapter13 Theorem 13.4.5: the source envelope `M_k` always dominates the current
stage Hessian norm through the defining supremum `max_{1 ≤ i ≤ k} ‖B_i‖₂ + 1`. -/
theorem one_add_hessianApproximationNorm_le_hessianNormEnvelope
    (method : Method)
    {k : ℕ}
    (hk : 1 ≤ k) :
    1 + ‖method.hessianApproximation k‖₂ ≤ method.hessianNormEnvelope k := by
  -- Compare the current Hessian norm against the explicit `k`-term in the envelope supremum.
  rw [method.hessianNormEnvelope_eq]
  have hSup :
      (if k = 0 then 0 else ‖method.hessianApproximation k‖₂ : ℝ) ≤
        (Finset.Icc 0 k).sup' (Finset.nonempty_Icc.mpr (Nat.zero_le k))
          (fun i ↦ if i = 0 then 0 else ‖method.hessianApproximation i‖₂) := by
    let s : Finset ℕ := Finset.Icc 0 k
    let g : ℕ → ℝ := fun i ↦ if i = 0 then 0 else ‖method.hessianApproximation i‖₂
    have hk_mem : k ∈ s := by
      simp [s]
    let H : s.Nonempty := ⟨k, hk_mem⟩
    change g k ≤ s.sup' H g
    exact Finset.le_sup' g hk_mem
  have hk_ne_zero : k ≠ 0 := Nat.ne_of_gt hk
  have hSup' :
      ‖method.hessianApproximation k‖₂ ≤
      (Finset.Icc 0 k).sup' (Finset.nonempty_Icc.mpr (Nat.zero_le k))
          (fun i ↦ if i = 0 then 0 else ‖method.hessianApproximation i‖₂) := by
    simpa [hk_ne_zero] using hSup
  linarith

theorem exists_hessianNormEnvelopeStageBound
    (method : Method)
    (h_hessianApproximation_stages_bounded :
      Bornology.IsBounded (Set.range fun k : ℕ ↦ method.hessianApproximation (k + 1))) :
    ∃ Mbar : ℝ, 0 < Mbar ∧
      ∀ k : ℕ, 1 ≤ k → method.hessianNormEnvelope k ≤ Mbar := by
  rcases
      exists_norm_bound_of_isBoundedRange
        (fun j : ℕ ↦ method.hessianApproximation (j + 1))
        h_hessianApproximation_stages_bounded with
    ⟨Bbar, hBbar⟩
  have hBbar_nonneg : 0 ≤ Bbar := by
    -- Evaluating the bound at the first shifted stage forces the ambient matrix-norm bound
    -- to be nonnegative.
    have hStageOne : ‖method.hessianApproximation 1‖₂ ≤ Bbar := by
      simpa using hBbar 0
    exact le_trans (norm_nonneg _) hStageOne
  refine ⟨1 + Bbar, by linarith, ?_⟩
  intro k hk
  -- Bound the envelope supremum pointwise by the uniform Hessian-stage bound.
  rw [method.hessianNormEnvelope_eq]
  have hsup_le :
      (Finset.Icc 0 k).sup' (Finset.nonempty_Icc.mpr (Nat.zero_le k))
          (fun j ↦ if j = 0 then 0 else ‖method.hessianApproximation j‖₂) ≤
        Bbar := by
    exact Finset.sup'_le
      (Finset.nonempty_Icc.mpr (Nat.zero_le k))
      (fun j : ℕ ↦ (if j = 0 then 0 else ‖method.hessianApproximation j‖₂ : ℝ))
      (by
        intro j hj
        by_cases hj0 : j = 0
        · simp [hj0, hBbar_nonneg]
        · rcases Nat.exists_eq_succ_of_ne_zero hj0 with ⟨i, rfl⟩
          simpa using hBbar i)
  linarith


variable {f : EuclideanSpace ℝ (Fin ambientDim) → ℝ}
    {S : Set (EuclideanSpace ℝ (Fin ambientDim))}
    {method : AdaptivePenaltyNullSpaceMethod ambientDim constraintDim tangentDim}
    {P K : ℝ}

theorem normal_bound {k : ℕ} (hk : 1 ≤ k) (hi : ‖method.aPseudoInverse k‖ ≤ P) :
    ‖method.dHat k‖ ≤ P * ‖method.constraintResidual k‖ := by
  obtain ⟨θ, hθ, he⟩ := method.normal_step k hk
  rw [he, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg hθ.1]
  refine (mul_le_of_le_one_left (norm_nonneg _) hθ.2).trans ?_
  refine ((method.aPseudoInverse k).transpose.l2_opNorm_mulVec _).trans ?_
  rw [transpose_norm]
  exact mul_le_mul_of_nonneg_right hi (norm_nonneg _)

/-- A uniform predicted reduction for stages whose stopping residual is at least δ.
The case split uses the shifted gradient of (13.4.13). -/
theorem predicted_bound (hP : 1 ≤ P) (hi : ∀ k, 1 ≤ k → ‖method.aPseudoInverse k‖ ≤ P)
    (ha : 0 < method.ρ₁) (hb : 0 < method.ρ₂) {δ : ℝ} (hδ : 0 < δ) :
    ∃ c : ℝ, 0 < c ∧ ∀ k, 1 ≤ k → ¬method.terminatedAt k → δ ≤ method.stoppingResidual k →
      c * min (method.radius k) (1 / method.hessianNormEnvelope k) ≤ method.predictedReduction k := by
  obtain ⟨c, hc, ht⟩ := TrustRegion.nullSpace_decrease hδ hP ha hb
  refine ⟨c, hc, ?_⟩
  intro k hk hn he
  have hstep := method.trialStepCondition_at hk hn
  rw [← method.predictedReduction_spec_at hk hn] at hstep
  obtain ⟨_, h1, h2⟩ := hstep
  let y := nullSpaceReducedGradient (method.nullSpaceBasis k) (method.gradient k +
    (method.hessianApproximation k).toEuclideanLin (method.dHat k))
  have hM := method.one_add_hessianApproximationNorm_le_hessianNormEnvelope hk
  have hM' := method.one_le_hessianNormEnvelope k
  have hΔ := method.radius_pos k hk
  refine ht (x := ‖method.constraintResidual k‖) (y := ‖y‖) (d := ‖method.dHat k‖)
    (norm_nonneg _) (norm_nonneg _) (normal_bound hk (hi k hk)) hΔ.le hM' ?_ ?_ ?_
  · have hshift := shifted_reduced_bound _ (method.orthonormal k hk) (method.gradient k)
      (method.dHat k) (method.hessianApproximation k)
      (show ‖method.hessianApproximation k‖ ≤ method.hessianNormEnvelope k from
        le_trans (le_add_of_nonneg_left zero_le_one) hM)
    rw [stoppingResidual, nullSpaceStoppingResidual] at he
    rw [add_assoc]
    exact he.trans (add_le_add le_rfl hshift)
  · split at h1
    · exact (mul_le_mul_of_nonneg_left (min_le_left _ _) ha.le).trans h1
    · rename_i hne
      refine le_trans (mul_le_mul_of_nonneg_left (min_le_min_left _ ?_) ha.le) h1
      exact div_le_div_of_nonneg_left hΔ.le
        (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)) (hi k hk)
  · refine le_trans (mul_le_mul_of_nonneg_left (min_le_min_left _ ?_)
      (mul_nonneg hb.le (le_min (norm_nonneg _) zero_le_one))) h2
    exact div_le_div_of_nonneg_left (norm_nonneg _)
      (add_pos_of_pos_of_nonneg zero_lt_one (norm_nonneg _)) hM

theorem predicted_pos (hP : 1 ≤ P) (hi : ∀ k, 1 ≤ k → ‖method.aPseudoInverse k‖ ≤ P)
    (ha : 0 < method.ρ₁) (hb : 0 < method.ρ₂)
    {k : ℕ} (hk : 1 ≤ k) (hn : ¬method.terminatedAt k) :
    0 < method.predictedReduction k := by
  obtain ⟨c, hc, h⟩ := predicted_bound hP hi ha hb
    (method.stoppingResidual_pos_of_not_terminated hk hn)
  refine lt_of_lt_of_le ?_ (h k hk hn le_rfl)
  exact mul_pos hc (lt_min (method.radius_pos k hk)
    (one_div_pos.mpr (zero_lt_one.trans_le (method.one_le_hessianNormEnvelope _))))

/-- Both the ℓ₁ penalty and its linearised model use the stage parameter. -/
theorem reduction_error (h : method.SmoothTrials f S)
    (hm : method.HasSourceQuadraticPenaltyModel f)
    (hg : TrustRegion.RegularModel S f method.gradientAt method.constraintResidualAt
      method.constraintJacobianLinearization K)
    {k : ℕ} (hk : 1 ≤ k) (hn : ¬method.terminatedAt k) :
    |method.actualReduction k - method.predictedReduction k| ≤
      (1 + K + |method.stageSigma k| * (constraintDim : ℝ) * K) *
        method.hessianNormEnvelope k * ‖method.trialStep k‖ ^ 2 := by
  have hnorm : ∀ u v : EuclideanSpace ℝ (Fin constraintDim),
      |constraintOneNorm u - constraintOneNorm v| ≤ (constraintDim : ℝ) * ‖u - v‖ := by
    intro u v
    simpa only [Fintype.card_fin, constraintOneNorm] using TrustRegion.oneNorm_change u v
  have hb : ‖(method.hessianApproximation k).toEuclideanLin.toContinuousLinearMap‖ ≤
      method.hessianNormEnvelope k :=
    (le_add_of_nonneg_left zero_le_one).trans
      (method.one_add_hessianApproximationNorm_le_hessianNormEnvelope hk)
  refine hg.gap (h.segments k hk hn) (Nat.cast_nonneg constraintDim) hnorm
    (method.one_le_hessianNormEnvelope k) hb ?_ ?_
  · rw [method.actualReduction_spec_at hk hn]
    change method.penaltyFunction k _ - method.penaltyFunction k _ = _
    rw [hm.penalty k hk, hm.penalty k hk]
  · rw [method.predictedReduction_spec_at hk hn, hm.model k hk]
    simp only [nullSpacePredictedReduction, sourceQuadraticPenaltyModel,
      map_zero, inner_zero_right, add_zero, sub_self,
      LinearMap.coe_toContinuousLinearMap']
    ring

/-- Change of the stopping residual. Only the displacement of the accepted point
appears here. The comparison remains valid if the basis changes after rejection. -/
theorem residual_motion (h : method.SmoothTrials f S)
    (hP : 1 ≤ P) (hi : ∀ k, 1 ≤ k → ‖method.aPseudoInverse k‖ ≤ P)
    (hg : TrustRegion.RegularModel S f method.gradientAt method.constraintResidualAt
      method.constraintJacobianLinearization K)
    {k : ℕ} (hk : 1 ≤ k) (hn : ¬method.terminatedAt k) :
    method.stoppingResidual k ≤ method.stoppingResidual (k + 1) +
      (2 * K + K * (P * K)) * ‖method.iterate (k + 1) - method.iterate k‖ := by
  have hs : segment ℝ (method.iterate k) (method.iterate (k + 1)) ⊆ S := by
    rw [method.iterate_succ_of_not_terminated k hk hn, nullSpaceAcceptedPoint]
    split
    · exact h.segments k hk hn
    · simpa using h.iterates k hk
  have hk' : 1 ≤ k + 1 := by omega
  have hdiff {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] (u : Point → Y)
      (hd : ∀ y ∈ S, DifferentiableAt ℝ u y) (hu : ∀ y ∈ S, ‖fderiv ℝ u y‖ ≤ K) :
      ‖u (method.iterate (k + 1)) - u (method.iterate k)‖ ≤
        K * ‖method.iterate (k + 1) - method.iterate k‖ :=
    (convex_segment _ _).norm_image_sub_le_of_norm_fderiv_le
      (fun y hy => hd y (hs hy)) (fun y hy => hu y (hs hy))
      (left_mem_segment _ _ _) (right_mem_segment _ _ _)
  have hc := hdiff method.constraintResidualAt (fun y hy =>
    (hg.constraint y hy).differentiableAt) (fun y hy => by
      rw [(hg.constraint y hy).fderiv]; exact hg.jacBound y hy)
  have hJ := hdiff method.constraintJacobianLinearization hg.jacDiff hg.derivBound
  rw [stoppingResidual, stoppingResidual, method.constraintResidual_spec _ hk,
    method.constraintResidual_spec _ hk', method.gradient_spec _ hk, method.gradient_spec _ hk']
  refine residual_change _ _ _ _ (method.nullSpaceBasis_spec k hk)
    (method.nullSpaceBasis_spec (k + 1) hk') (method.orthonormal _ hk)
    (method.orthonormal _ hk') _ _ _ _ (zero_le_one.trans hP) hg.nonneg (norm_nonneg _)
    ?_ (hg.gradBound _ (h.iterates _ hk')) (hdiff _ hg.gradDiff hg.hessBound) hc ?_
  · rw [← method.aPseudoInverse_spec _ hk']
    exact hi _ hk'
  · rw [method.constraintJacobian_spec _ hk, method.constraintJacobian_spec _ hk']
    rw [Matrix.l2_opNorm_def, map_sub]
    exact hJ

/-- When the penalty parameter does not change, the merit change is the recorded
actual reduction on accepted trials and zero otherwise. -/
theorem merit_drop (hm : method.HasSourceQuadraticPenaltyModel f)
    {k : ℕ} (hk : 1 ≤ k) (hn : ¬method.terminatedAt k)
    (hs : method.stageSigma (k + 1) = method.stageSigma k) :
    method.merit k - method.merit (k + 1) =
      if method.β₀ < method.ratio k then method.actualReduction k else 0 := by
  have he : method.penaltyFunction (k + 1) = method.penaltyFunction k := by
    ext x
    rw [hm.penalty (k + 1) (by omega), hm.penalty k hk, hs]
  rw [merit, merit, he, method.iterate_succ_of_not_terminated k hk hn, nullSpaceAcceptedPoint]
  split
  · exact (method.actualReduction_spec_at hk hn).symm
  · exact sub_self _

end AdaptivePenaltyNullSpaceMethod
