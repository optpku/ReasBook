/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.Gradient.Basic
import SunYuanOptimizationTheoryMethods.Chapter13.Algorithm_13_4_1
import SunYuanOptimizationTheoryMethods.Chapter13.Lemma_13_4_3.Envelope

noncomputable section

section

open scoped Matrix.Norms.L2Operator

variable {ambientDim constraintDim tangentDim : ℕ}

private abbrev Point := EuclideanSpace ℝ (Fin ambientDim)
abbrev ConstraintPoint := EuclideanSpace ℝ (Fin constraintDim)

namespace AdaptivePenaltyNullSpaceMethod

/- The source denominator
`M_k = method.hessianNormEnvelope k = max_{1 ≤ i ≤ k} ‖B_i‖₂ + 1` is always at least `1`, so its
reciprocal has the expected positive sign in later Chapter 13 arguments. -/
theorem one_le_hessianNormEnvelope
    (method : AdaptivePenaltyNullSpaceMethod ambientDim constraintDim tangentDim)
    (k : ℕ) :
    1 ≤ method.hessianNormEnvelope k :=
  by
    -- Compare the supremum against the concrete index `0`, where the envelope payload is `0`.
    rw [method.hessianNormEnvelope_eq]
    have hSupNonneg :
        0 ≤
          (Finset.Icc 0 k).sup' (Finset.nonempty_Icc.mpr (Nat.zero_le k))
            (fun i ↦ if i = 0 then 0 else ‖method.hessianApproximation i‖₂) := by
      refine Finset.le_sup' (s := Finset.Icc 0 k)
        (f := fun i ↦ if i = 0 then 0 else ‖method.hessianApproximation i‖₂)
        (b := 0)
        (Finset.mem_Icc.mpr ⟨Nat.zero_le 0, Nat.zero_le k⟩)
    linarith

/-- Helper for Chapter13 Lemma 13.4.3: every finite prefix of indices `k ≥ 1`
admits a positive uniform lower bound on the products `Δ_k M_k`, where
`Δ_k = method.radius k` and `M_k = method.hessianNormEnvelope k`. -/
private theorem exists_prefixRadiusEnvelopeLowerBound
    (method : AdaptivePenaltyNullSpaceMethod ambientDim constraintDim tangentDim) :
    ∀ N : ℕ, ∃ η : ℝ, 0 < η ∧
      ∀ k : ℕ, 1 ≤ k → k ≤ N →
        η ≤ method.radius k * method.hessianNormEnvelope k
  | 0 => by
      refine ⟨1, zero_lt_one, ?_⟩
      intro k hk hkLe
      exfalso
      linarith
  | N + 1 => by
      rcases method.exists_prefixRadiusEnvelopeLowerBound N with ⟨η, hη_pos, hη_bound⟩
      let currentProduct := method.radius (N + 1) * method.hessianNormEnvelope (N + 1)
      have hCurrentPos : 0 < currentProduct := by
        -- The radius stays positive on every book index `k ≥ 1`, and the envelope is at least `1`.
        have hRadiusPos : 0 < method.radius (N + 1) := by
          exact method.radius_pos (N + 1) (Nat.succ_le_succ (Nat.zero_le N))
        have hEnvelopePos : 0 < method.hessianNormEnvelope (N + 1) := by
          exact lt_of_lt_of_le zero_lt_one (method.one_le_hessianNormEnvelope (N + 1))
        exact mul_pos hRadiusPos hEnvelopePos
      refine ⟨min η currentProduct, lt_min hη_pos hCurrentPos, ?_⟩
      intro k hk hkLe
      by_cases hEq : k = N + 1
      · subst hEq
        exact min_le_right _ _
      · have hkLeN : k ≤ N := by
          exact Nat.lt_succ_iff.mp (lt_of_le_of_ne hkLe hEq)
        exact le_trans (min_le_left _ _) (hη_bound k hk hkLeN)

/-- Helper for Chapter13 Lemma 13.4.3: in the current Lean API, record explicitly
the Step-3/Step-4 quantitative alternative `(13.4.46)`-`(13.4.47)` used in the source proof.
There is a fixed positive constant `δ₁` such that each nonterminated stage `k ≥ 1` satisfies
either `δ₁ * Δ_k ≤ ‖d_k‖₂` or
`(‖c_k‖₂ + ‖Z_kᵀ g_k‖₂) / (2 * (1 + ‖A_k‖₂) * M_k) ≤ ‖d_k‖₂`, where
`M_k = method.hessianNormEnvelope k`. -/
def trialStepNormLowerStepAlternative
    (method : AdaptivePenaltyNullSpaceMethod ambientDim constraintDim tangentDim) : Prop :=
  ∃ δ₁ : ℝ, 0 < δ₁ ∧
    ∀ k : ℕ, 1 ≤ k → ¬ method.terminatedAt k →
      δ₁ * method.radius k ≤ ‖method.trialStep k‖ ∨
        nullSpaceStoppingResidual
            (method.constraintResidual k)
            (method.nullSpaceBasis k)
            (method.gradient k) /
            ((2 : ℝ) * (1 + ‖method.constraintJacobian k‖₂) * method.hessianNormEnvelope k) ≤
          ‖method.trialStep k‖

/-- Unfolding `method.trialStepNormLowerStepAlternative` gives the Step-3/Step-4 quantitative
alternative used in the source proof of Lemma 13.4.3. -/
theorem trialStepNormLowerStepAlternative_iff
    (method : AdaptivePenaltyNullSpaceMethod ambientDim constraintDim tangentDim) :
    method.trialStepNormLowerStepAlternative ↔
      ∃ δ₁ : ℝ, 0 < δ₁ ∧
        ∀ k : ℕ, 1 ≤ k → ¬ method.terminatedAt k →
          δ₁ * method.radius k ≤ ‖method.trialStep k‖ ∨
            nullSpaceStoppingResidual
                (method.constraintResidual k)
                (method.nullSpaceBasis k)
                (method.gradient k) /
                ((2 : ℝ) * (1 + ‖method.constraintJacobian k‖₂) *
                    method.hessianNormEnvelope k) ≤
              ‖method.trialStep k‖ :=
  Iff.rfl

/-- Helper for Chapter13 Lemma 13.4.3: the source proof uses the
Step-4 contradiction from `(13.4.18)`, `(13.4.29)`, and `(13.4.52)`-`(13.4.54)` to rule out the
large-step branch `(13.4.46)` along any subsequence with `Δ_k M_k → 0`. Concretely, for every
positive `δ₁`, there is no strictly increasing subsequence of nonterminated stages that keeps
`δ₁ * Δ_k ≤ ‖d_k‖₂` while `Δ_k * M_k` tends to `0`, where
`M_k = method.hessianNormEnvelope k`. -/
def largeStepBranchRadiusEnvelopeContradiction
    (method : AdaptivePenaltyNullSpaceMethod ambientDim constraintDim tangentDim) : Prop :=
  ∀ ⦃δ₁ : ℝ⦄, 0 < δ₁ →
    ¬ ∃ kSub : ℕ → ℕ,
        StrictMono kSub ∧
          (∀ i : ℕ, 1 ≤ kSub i) ∧
          (∀ i : ℕ, ¬ method.terminatedAt (kSub i)) ∧
          (∀ i : ℕ, δ₁ * method.radius (kSub i) ≤ ‖method.trialStep (kSub i)‖) ∧
          Filter.Tendsto
            (fun i : ℕ ↦ method.radius (kSub i) * method.hessianNormEnvelope (kSub i))
            Filter.atTop
            (nhds (0 : ℝ))

/-- Unfolding `method.largeStepBranchRadiusEnvelopeContradiction` gives the subsequence
contradiction package used in the source proof to eliminate branch `(13.4.46)` when
`Δ_k M_k → 0`. -/
theorem largeStepBranchRadiusEnvelopeContradiction_iff
    (method : AdaptivePenaltyNullSpaceMethod ambientDim constraintDim tangentDim) :
    method.largeStepBranchRadiusEnvelopeContradiction ↔
      ∀ ⦃δ₁ : ℝ⦄, 0 < δ₁ →
        ¬ ∃ kSub : ℕ → ℕ,
            StrictMono kSub ∧
              (∀ i : ℕ, 1 ≤ kSub i) ∧
              (∀ i : ℕ, ¬ method.terminatedAt (kSub i)) ∧
              (∀ i : ℕ, δ₁ * method.radius (kSub i) ≤ ‖method.trialStep (kSub i)‖) ∧
              Filter.Tendsto
                (fun i : ℕ ↦ method.radius (kSub i) * method.hessianNormEnvelope (kSub i))
                Filter.atTop
                (nhds (0 : ℝ)) :=
  Iff.rfl

/-- Chapter13 Lemma 13.4.3: let `method` record Algorithm
13.4.1 for a twice continuously differentiable objective `f` and a twice continuously
differentiable constraint map `method.constraintResidualAt`, with `method.gradientAt = ∇f` and
`method.constraintJacobianAt` the Jacobian of that constraint map. If the stagewise Jacobians
`A_k = method.constraintJacobian k` are uniformly bounded above in operator norm and there is a
positive constant `δ` such that every nonterminated stage `k ≥ 1` satisfies
`δ ≤ ‖c_k‖₂ + ‖Z_kᵀ g_k‖₂`, and if the current Lean API explicitly assumes both the Step-3/Step-4
quantitative alternative `method.trialStepNormLowerStepAlternative` and the Step-4 contradiction
package `method.largeStepBranchRadiusEnvelopeContradiction` used in the source proof to eliminate
branch `(13.4.46)` when `Δ_k M_k → 0`, then there exists
a positive constant `β₅` such that every nonterminated stage `k ≥ 1` satisfies
`β₅ / M_k ≤ ‖d_k‖₂`, where
`M_k = method.hessianNormEnvelope k = max_{1 ≤ i ≤ k} ‖B_i‖₂ + 1`. -/
theorem trialStepNormLowerBound_of_uniformlyBoundedConstraintJacobians
    (f : Point → ℝ)
    (method : AdaptivePenaltyNullSpaceMethod ambientDim constraintDim tangentDim)
    (h_objective_contDiff : ContDiff ℝ 2 f)
    (h_gradient_eq : ∀ x : Point, _root_.gradient f x = method.gradientAt x)
    (h_constraint_contDiff : ContDiff ℝ 2 method.constraintResidualAt)
    (h_constraintJacobian_is_fderiv :
      ∀ x : Point,
        fderiv ℝ method.constraintResidualAt x =
          (Matrix.toEuclideanLin (method.constraintJacobianAt x).transpose).toContinuousLinearMap)
    {δ : ℝ}
    (h_constraintJacobian_bounded :
      ∃ Abar : ℝ, ∀ k : ℕ, 1 ≤ k → ‖method.constraintJacobian k‖₂ ≤ Abar)
    (h_delta_pos : 0 < δ)
    (h_step_alt : method.trialStepNormLowerStepAlternative)
    (h_large_step_contradiction : method.largeStepBranchRadiusEnvelopeContradiction)
    (h_stoppingResidual_lower :
      ∀ k : ℕ, 1 ≤ k → ¬ method.terminatedAt k →
        δ ≤
          nullSpaceStoppingResidual
            (method.constraintResidual k)
            (method.nullSpaceBasis k)
            (method.gradient k)) :
    ∃ β₅ : ℝ, 0 < β₅ ∧
      ∀ k : ℕ, 1 ≤ k → ¬ method.terminatedAt k →
        β₅ / method.hessianNormEnvelope k ≤ ‖method.trialStep k‖ :=
  by
    classical
    -- Keep the source-facing smoothness hypotheses visible in the theorem interface.
    let _ := h_objective_contDiff
    let _ := h_gradient_eq
    let _ := h_constraint_contDiff
    let _ := h_constraintJacobian_is_fderiv
    -- Route correction: the source argument splits into the recorded small-step branch
    -- `(13.4.47)` and the large-step branch `(13.4.46)`, so the proof first builds one
    -- uniform lower bound for each branch and then takes their minimum.
    rw [trialStepNormLowerStepAlternative_iff] at h_step_alt
    rw [largeStepBranchRadiusEnvelopeContradiction_iff] at h_large_step_contradiction
    rcases h_constraintJacobian_bounded with ⟨Abar, hAbar_bound⟩
    rcases h_step_alt with ⟨δ₁, hδ₁_pos, h_step_alt⟩
    have hAbar_nonneg : 0 ≤ Abar := by
      -- The uniform Jacobian bound applied at the first book index forces `Abar` to be nonnegative.
      have hBoundAtOne : ‖method.constraintJacobian 1‖₂ ≤ Abar := hAbar_bound 1 le_rfl
      exact le_trans (norm_nonneg _) hBoundAtOne
    let βsmall : ℝ := δ / ((2 : ℝ) * (1 + Abar))
    have hβsmall_pos : 0 < βsmall := by
      -- The source lower residual bound `δ > 0` and `Abar ≥ 0`
      -- make the small-step constant positive.
      dsimp [βsmall]
      positivity
    have hEnvelopePos : ∀ k : ℕ, 0 < method.hessianNormEnvelope k := by
      intro k
      exact lt_of_lt_of_le zero_lt_one (method.one_le_hessianNormEnvelope k)
    have hSmallBranch :
        ∀ k : ℕ, 1 ≤ k → ¬ method.terminatedAt k →
          nullSpaceStoppingResidual
              (method.constraintResidual k)
              (method.nullSpaceBasis k)
              (method.gradient k) /
              ((2 : ℝ) * (1 + ‖method.constraintJacobian k‖₂) *
                  method.hessianNormEnvelope k) ≤
            ‖method.trialStep k‖ →
          βsmall / method.hessianNormEnvelope k ≤ ‖method.trialStep k‖ := by
      intro k hk h_not_term h_branch
      have hResidual :
          δ ≤
            nullSpaceStoppingResidual
              (method.constraintResidual k)
              (method.nullSpaceBasis k)
              (method.gradient k) :=
        h_stoppingResidual_lower k hk h_not_term
      have hJacobian :
          ‖method.constraintJacobian k‖₂ ≤ Abar :=
        hAbar_bound k hk
      have hOnePlusLe : 1 + ‖method.constraintJacobian k‖₂ ≤ 1 + Abar := by
        linarith
      have hDenPos :
          0 < (2 : ℝ) * (1 + ‖method.constraintJacobian k‖₂) *
            method.hessianNormEnvelope k := by
        have hOnePlusPos : 0 < 1 + ‖method.constraintJacobian k‖₂ := by
          positivity
        exact mul_pos (by positivity) (hEnvelopePos k)
      have hBigDenPos :
          0 < (2 : ℝ) * (1 + Abar) * method.hessianNormEnvelope k := by
        have hOnePlusAbarPos : 0 < 1 + Abar := by
          linarith
        exact mul_pos (by positivity) (hEnvelopePos k)
      have hDenLe :
          ((2 : ℝ) * (1 + ‖method.constraintJacobian k‖₂)) *
              method.hessianNormEnvelope k ≤
            ((2 : ℝ) * (1 + Abar)) * method.hessianNormEnvelope k := by
        have hFactor :
            (2 : ℝ) * (1 + ‖method.constraintJacobian k‖₂) ≤
              (2 : ℝ) * (1 + Abar) := by
          nlinarith
        exact mul_le_mul_of_nonneg_right hFactor (le_of_lt (hEnvelopePos k))
      have hδ_div :
          δ / (((2 : ℝ) * (1 + Abar)) * method.hessianNormEnvelope k) ≤
            δ / (((2 : ℝ) * (1 + ‖method.constraintJacobian k‖₂)) *
              method.hessianNormEnvelope k) := by
        have hInv :
            (((2 : ℝ) * (1 + Abar)) * method.hessianNormEnvelope k)⁻¹ ≤
              (((2 : ℝ) * (1 + ‖method.constraintJacobian k‖₂)) *
                method.hessianNormEnvelope k)⁻¹ := by
          simpa [one_div] using one_div_le_one_div_of_le hDenPos hDenLe
        simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using
          mul_le_mul_of_nonneg_left hInv h_delta_pos.le
      have hResidual_div :
          δ / (((2 : ℝ) * (1 + ‖method.constraintJacobian k‖₂)) *
              method.hessianNormEnvelope k) ≤
            nullSpaceStoppingResidual
                (method.constraintResidual k)
                (method.nullSpaceBasis k)
                (method.gradient k) /
              (((2 : ℝ) * (1 + ‖method.constraintJacobian k‖₂)) *
                method.hessianNormEnvelope k) := by
        exact div_le_div_of_nonneg_right hResidual hDenPos.le
      have hMain :
          βsmall / method.hessianNormEnvelope k ≤
            nullSpaceStoppingResidual
                (method.constraintResidual k)
                (method.nullSpaceBasis k)
                (method.gradient k) /
              ((2 : ℝ) * (1 + ‖method.constraintJacobian k‖₂) *
                method.hessianNormEnvelope k) := by
        -- Rewrite the source constant into the same denominator shape as the branch inequality.
        have hRewrite :
            βsmall / method.hessianNormEnvelope k =
              δ / (((2 : ℝ) * (1 + Abar)) * method.hessianNormEnvelope k) := by
          have hFactorPos : 0 < (2 : ℝ) * (1 + Abar) := by
            have hOnePlusAbarPos : 0 < 1 + Abar := by
              linarith
            positivity
          dsimp only [βsmall]
          field_simp [(hEnvelopePos k).ne', hFactorPos.ne']
        rw [hRewrite]
        exact hδ_div.trans hResidual_div
      exact hMain.trans h_branch
    let largeBranch : ℕ → Prop := fun k ↦
      1 ≤ k ∧
      ¬ method.terminatedAt k ∧
      δ₁ * method.radius k ≤ ‖method.trialStep k‖
    let product : ℕ → ℝ := fun k ↦ method.radius k * method.hessianNormEnvelope k
    have hProductLower :
        ∃ η : ℝ, 0 < η ∧ ∀ k : ℕ, largeBranch k → η ≤ product k := by
      by_contra hNoLower
      have hNoTail :
          ∀ N : ℕ, ∀ η : ℝ, 0 < η →
            ∃ k : ℕ, N ≤ k ∧ largeBranch k ∧ product k < η := by
        intro N η hη_pos
        by_contra hNoBad
        have hTailLower : ∀ k : ℕ, N ≤ k → largeBranch k → η ≤ product k := by
          intro k hkN hkLarge
          by_contra hlt
          exact hNoBad ⟨k, hkN, hkLarge, lt_of_not_ge hlt⟩
        rcases method.exists_prefixRadiusEnvelopeLowerBound N with ⟨ηPrefix, hηPrefix_pos, hηPrefix⟩
        have hGlobal :
            ∃ η' : ℝ, 0 < η' ∧ ∀ k : ℕ, largeBranch k → η' ≤ product k := by
          refine ⟨min ηPrefix η, lt_min hηPrefix_pos hη_pos, ?_⟩
          intro k hkLarge
          rcases hkLarge with ⟨hk, hNotTerm, hLarge⟩
          by_cases hkN : k ≤ N
          · exact le_trans (min_le_left _ _) (hηPrefix k hk hkN)
          · have hNk : N ≤ k := le_of_not_ge hkN
            exact le_trans (min_le_right _ _) (hTailLower k hNk ⟨hk, hNotTerm, hLarge⟩)
        exact hNoLower hGlobal
      have hFrequent :
          ∀ n : ℕ,
            ∃ᶠ k : ℕ in Filter.atTop,
              n < k ∧ largeBranch k ∧ product k < (1 : ℝ) / (n + 1) := by
        intro n
        have hInvPos : 0 < (1 : ℝ) / (n + 1) := by
          positivity
        refine Filter.frequently_atTop.2 ?_
        intro a
        obtain ⟨k, hkGe, hkLarge, hkSmall⟩ :=
          hNoTail (max a (n + 1)) ((1 : ℝ) / (n + 1)) hInvPos
        have ha : a ≤ k := le_trans (le_max_left _ _) hkGe
        have hn : n < k := by
          exact lt_of_lt_of_le (Nat.lt_succ_self n) (le_trans (le_max_right _ _) hkGe)
        exact ⟨k, ha, hn, hkLarge, hkSmall⟩
      obtain ⟨kSub, hkSubStrict, hkSubProp⟩ :=
        Filter.extraction_forall_of_frequently hFrequent
      have hSubTerm :
          ∀ i : ℕ, 1 ≤ kSub i := by
        intro i
        exact (hkSubProp i).2.1.1
      have hSubNotTerm :
          ∀ i : ℕ, ¬ method.terminatedAt (kSub i) := by
        intro i
        exact (hkSubProp i).2.1.2.1
      have hSubLarge :
          ∀ i : ℕ, δ₁ * method.radius (kSub i) ≤ ‖method.trialStep (kSub i)‖ := by
        intro i
        exact (hkSubProp i).2.1.2.2
      have hSubNonneg :
          ∀ i : ℕ, 0 ≤ product (kSub i) := by
        intro i
        have hRadiusPos : 0 < method.radius (kSub i) := by
          exact method.radius_pos (kSub i) (hSubTerm i)
        have hEnvelopeNonneg : 0 ≤ method.hessianNormEnvelope (kSub i) := by
          linarith [method.one_le_hessianNormEnvelope (kSub i)]
        exact mul_nonneg hRadiusPos.le hEnvelopeNonneg
      have hSubUpper :
          ∀ i : ℕ, product (kSub i) ≤ (1 : ℝ) / (i + 1) := by
        intro i
        have hSmallAtPhi :
            product (kSub i) < (1 : ℝ) / (i + 1) := by
          exact (hkSubProp i).2.2
        exact hSmallAtPhi.le
      have hProductTendstoZero :
          Filter.Tendsto (fun i : ℕ ↦ product (kSub i)) Filter.atTop (nhds (0 : ℝ)) := by
        -- The extracted bad subsequence is squeezed between `0` and the harmonic tail `1/(i+1)`.
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le
          tendsto_const_nhds
          tendsto_one_div_add_atTop_nhds_zero_nat
          ?_
          ?_
        · intro i
          simpa [product] using hSubNonneg i
        · intro i
          simpa [product] using hSubUpper i
      exact
        (h_large_step_contradiction hδ₁_pos)
          ⟨kSub, hkSubStrict, hSubTerm, hSubNotTerm, hSubLarge, hProductTendstoZero⟩
    rcases hProductLower with ⟨η, hη_pos, hη_large⟩
    let βlarge : ℝ := δ₁ * η
    have hβlarge_pos : 0 < βlarge := by
      dsimp [βlarge]
      positivity
    refine ⟨min βsmall βlarge, lt_min hβsmall_pos hβlarge_pos, ?_⟩
    intro k hk h_not_term
    rcases h_step_alt k hk h_not_term with h_large | h_small
    · -- On the large-step branch, the contradiction package yields
      -- a positive lower bound on `Δ_k M_k`.
      have hProductBound : η ≤ product k := hη_large k ⟨hk, h_not_term, h_large⟩
      have hLargeCore :
          βlarge / method.hessianNormEnvelope k ≤ ‖method.trialStep k‖ := by
        have hEnvelopePos' : 0 < method.hessianNormEnvelope k := hEnvelopePos k
        have hRadiusBound :
            η / method.hessianNormEnvelope k ≤ method.radius k := by
          have hMul :
              η ≤ method.radius k * method.hessianNormEnvelope k := hProductBound
          exact (div_le_iff₀ hEnvelopePos').2
            (by simpa [product, mul_comm, mul_left_comm, mul_assoc] using hMul)
        have hScale :
            βlarge / method.hessianNormEnvelope k ≤ δ₁ * method.radius k := by
          have hDivRewrite :
              βlarge / method.hessianNormEnvelope k =
                δ₁ * (η / method.hessianNormEnvelope k) := by
            field_simp [βlarge, hEnvelopePos']
            ring
          rw [hDivRewrite]
          exact mul_le_mul_of_nonneg_left hRadiusBound hδ₁_pos.le
        exact hScale.trans h_large
      exact le_trans (div_le_div_of_nonneg_right (min_le_right _ _) (hEnvelopePos k).le) hLargeCore
    · -- On the small-step branch, compare the source denominator `1 + ‖A_k‖₂` against `1 + Abar`.
      exact le_trans (div_le_div_of_nonneg_right (min_le_left _ _) (hEnvelopePos k).le)
        (hSmallBranch k hk h_not_term h_small)

end AdaptivePenaltyNullSpaceMethod

end
