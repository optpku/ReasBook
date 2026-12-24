/-
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@27b1884b425e21534fa998f6ea571f578671cc34:ReasBook/Books/ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017/README.md (Contributors).
-/

import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap03.Theorem_3_16_2
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap11.Example_11_2
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap12.Corollary_12_31
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap12.Definition_12_16
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap12.Example_12_25
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap12.ProximityOperator
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap13.Example_13_3
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap14.Remark_14_4
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap16.Example_16_15

open scoped InnerProductSpace Pointwise

namespace ERealFunction

noncomputable section

section ClosedInterval

variable {Ω : Set ℝ}

open scoped Classical in
/-- The soft thresholder on a nonempty closed interval `Ω ⊆ ℝ`, formula `(24.65)`: it sends `η` to
`η - inf Ω` if `η < inf Ω`, to `0` if `η ∈ Ω`, and to `η - sup Ω` if `η > sup Ω`. The interval may
be unbounded, so `inf Ω` and `sup Ω` are taken in `[-∞, +∞]`; whenever one of them is subtracted it
is a real number. -/
def softThresholder (Ω : Set ℝ) : ℝ → ℝ :=
  fun η ↦
    if (η : EReal) < sInf ((fun ω : ℝ ↦ (ω : EReal)) '' Ω) then
      η - (sInf ((fun ω : ℝ ↦ (ω : EReal)) '' Ω)).toReal
    else if η ∈ Ω then 0
    else η - (sSup ((fun ω : ℝ ↦ (ω : EReal)) '' Ω)).toReal

/-- Helper for Example 24.34: the least element of `Ω` is `inf Ω`, computed in `[-∞, +∞]`. -/
private theorem sInf_coe_image_eq_of_isLeast {m : ℝ} (hm : IsLeast Ω m) :
    sInf ((fun ω : ℝ ↦ (ω : EReal)) '' Ω) = (m : EReal) :=
  (EReal.coe_strictMono.monotone.map_isLeast hm).isGLB.sInf_eq

/-- Helper for Example 24.34: the greatest element of `Ω` is `sup Ω`, computed in `[-∞, +∞]`. -/
private theorem sSup_coe_image_eq_of_isGreatest {M : ℝ} (hM : IsGreatest Ω M) :
    sSup ((fun ω : ℝ ↦ (ω : EReal)) '' Ω) = (M : EReal) :=
  (EReal.coe_strictMono.monotone.map_isGreatest hM).isLUB.sSup_eq

/-- Helper for Example 24.34: a real number lies in the nonempty closed interval `Ω`, strictly
below its least element, or strictly above its greatest element. -/
private theorem mem_or_lt_isLeast_or_isGreatest_lt
    (hne : Ω.Nonempty) (hcl : IsClosed Ω) (hconv : Convex ℝ Ω) (ξ : ℝ) :
    ξ ∈ Ω ∨ (∃ m, IsLeast Ω m ∧ ξ < m) ∨ ∃ M, IsGreatest Ω M ∧ M < ξ := by
  by_cases hξ : ξ ∈ Ω
  · exact Or.inl hξ
  refine Or.inr ?_
  by_cases hlow : ξ ∈ lowerBounds Ω
  · -- `Ω` lies to the right of `ξ`, so it is bounded below and attains its infimum.
    have hleast : IsLeast Ω (sInf Ω) := ⟨hcl.csInf_mem hne ⟨ξ, hlow⟩, fun ω hω ↦
      csInf_le ⟨ξ, hlow⟩ hω⟩
    exact Or.inl ⟨sInf Ω, hleast,
      lt_of_le_of_ne (hlow hleast.1) fun h ↦ hξ (h ▸ hleast.1)⟩
  · -- Some point of `Ω` lies to the left of `ξ`, hence by convexity all of them do.
    obtain ⟨ω, hω, hωξ⟩ : ∃ ω ∈ Ω, ω < ξ := by
      simpa [mem_lowerBounds] using hlow
    have hup : ξ ∈ upperBounds Ω := by
      intro η hη
      by_contra hlt
      exact hξ (hconv.ordConnected.out hω hη ⟨hωξ.le, (not_le.1 hlt).le⟩)
    have hgreatest : IsGreatest Ω (sSup Ω) := ⟨hcl.csSup_mem hne ⟨ξ, hup⟩, fun ω hω ↦
      le_csSup ⟨ξ, hup⟩ hω⟩
    exact Or.inr ⟨sSup Ω, hgreatest,
      lt_of_le_of_ne (hup hgreatest.1) fun h ↦ hξ (h ▸ hgreatest.1)⟩

open scoped Classical in
/-- Example 24.34 (i), second equality: the projection onto a nonempty closed interval `Ω ⊆ ℝ`
sends `ξ` to `inf Ω` if `ξ < inf Ω`, to `ξ` if `ξ ∈ Ω`, and to `sup Ω` if `ξ > sup Ω`. -/
theorem projectionPoint_closedInterval_eq_piecewise
    (hne : Ω.Nonempty) (hcl : IsClosed Ω) (hconv : Convex ℝ Ω) (ξ : ℝ) :
    P[Ω, isChebyshev_of_nonempty_isClosed_convex hne hcl hconv] ξ =
      if (ξ : EReal) < sInf ((fun ω : ℝ ↦ (ω : EReal)) '' Ω) then
        (sInf ((fun ω : ℝ ↦ (ω : EReal)) '' Ω)).toReal
      else if ξ ∈ Ω then ξ
      else (sSup ((fun ω : ℝ ↦ (ω : EReal)) '' Ω)).toReal := by
  have hinner : ∀ u v : ℝ, ⟪u, v⟫_ℝ = u * v := fun u v ↦ by simp [mul_comm]
  -- In each of the three cases check the variational inequality that characterizes `P_Ω ξ`.
  refine ((eq_projectionPoint_iff_mem_and_inner_sub_right_nonpos_of_nonempty_isClosed_convex
    hne hcl hconv).2 ?_).symm
  rcases mem_or_lt_isLeast_or_isGreatest_lt hne hcl hconv ξ with hξ | ⟨m, hm, hξm⟩ | ⟨M, hM, hMξ⟩
  · have hnot : ¬ (ξ : EReal) < sInf ((fun ω : ℝ ↦ (ω : EReal)) '' Ω) :=
      not_lt.2 (sInf_le ⟨ξ, hξ, rfl⟩)
    rw [if_neg hnot, if_pos hξ]
    exact ⟨hξ, fun y _ ↦ by simp⟩
  · rw [sInf_coe_image_eq_of_isLeast hm, if_pos (EReal.coe_lt_coe_iff.2 hξm), EReal.toReal_coe]
    refine ⟨hm.1, fun y hy ↦ ?_⟩
    rw [hinner]
    exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 (hm.2 hy)) (sub_nonpos.2 hξm.le)
  · have hnot : ¬ (ξ : EReal) < sInf ((fun ω : ℝ ↦ (ω : EReal)) '' Ω) :=
      not_lt.2 ((sInf_le (Set.mem_image_of_mem _ hM.1)).trans (EReal.coe_le_coe_iff.2 hMξ.le))
    rw [if_neg hnot, if_neg fun h ↦ hMξ.not_ge (hM.2 h), sSup_coe_image_eq_of_isGreatest hM,
      EReal.toReal_coe]
    refine ⟨hM.1, fun y hy ↦ ?_⟩
    rw [hinner]
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 (hM.2 hy)) (sub_nonneg.2 hMξ.le)

/-- The soft thresholder on a nonempty closed interval is the residual `Id - P_Ω`. -/
theorem softThresholder_eq_sub_projectionPoint
    (hne : Ω.Nonempty) (hcl : IsClosed Ω) (hconv : Convex ℝ Ω) (ξ : ℝ) :
    softThresholder Ω ξ =
      ξ - P[Ω, isChebyshev_of_nonempty_isClosed_convex hne hcl hconv] ξ := by
  rw [projectionPoint_closedInterval_eq_piecewise hne hcl hconv, softThresholder]
  split_ifs <;> simp

open scoped Classical in
/-- Example 24.34 (i): for a nonempty closed interval `Ω ⊆ ℝ`, bounded or not, the proximity
operator of the indicator of `Ω` is the projection onto `Ω`, which sends `ξ` to `inf Ω` if
`ξ < inf Ω`, to `ξ` if `ξ ∈ Ω`, and to `sup Ω` if `ξ > sup Ω`. -/
theorem example_24_34_1_proximityOperator_indicator_closedInterval
    (hne : Ω.Nonempty) (hcl : IsClosed Ω) (hconv : Convex ℝ Ω) (ξ : ℝ) :
    Prox[ι[Ω], indicator_mem_gammaZero_of_nonempty_isClosed_convex hne hcl hconv] ξ =
        P[Ω, isChebyshev_of_nonempty_isClosed_convex hne hcl hconv] ξ ∧
      P[Ω, isChebyshev_of_nonempty_isClosed_convex hne hcl hconv] ξ =
        if (ξ : EReal) < sInf ((fun ω : ℝ ↦ (ω : EReal)) '' Ω) then
          (sInf ((fun ω : ℝ ↦ (ω : EReal)) '' Ω)).toReal
        else if ξ ∈ Ω then ξ
        else (sSup ((fun ω : ℝ ↦ (ω : EReal)) '' Ω)).toReal :=
  ⟨congrFun (proximityOperator_indicator_eq_projectionPoint_of_nonempty_isClosed_convex
      hne hcl hconv) ξ,
    projectionPoint_closedInterval_eq_piecewise hne hcl hconv ξ⟩

/-- Example 24.34 (ii): for a nonempty closed interval `Ω ⊆ ℝ`, bounded or not, the proximity
operator of the support function `σ_Ω` is the soft thresholder on `Ω` from formula `(24.65)`. -/
theorem example_24_34_2_proximityOperator_supportFunction_closedInterval
    (hne : Ω.Nonempty) (hcl : IsClosed Ω) (hconv : Convex ℝ Ω) :
    Prox[
      properIoi (σ[Ω]) (isProper_supportFunction_of_nonempty Ω hne),
      example_11_2_2_supportFunction_mem_gammaZero Ω hne
    ] = softThresholder Ω := by
  have hιΩ : ι[Ω] ∈ Γ₀(ℝ) :=
    -- The interval indicator is a `Γ₀` function by closed-convex packaging.
    indicator_mem_gammaZero_of_nonempty_isClosed_convex hne hcl hconv
  have hconj :
      ι[Ω]∗[hιΩ] =
        properIoi (σ[Ω])
          (isProper_supportFunction_of_nonempty Ω hne) := by
    -- Identify the conjugate of the indicator with the support function.
    funext ξ
    apply Subtype.ext
    rw [gammaZeroConjugate_apply, conjugate_indicator_eq_supportFunction]
  have hproxConj :
      Prox⋆[ι[Ω], hιΩ] =
        Prox[
          properIoi (σ[Ω])
            (isProper_supportFunction_of_nonempty Ω hne),
          example_11_2_2_supportFunction_mem_gammaZero Ω hne
        ] := by
    -- Transport the conjugate proximal operator through the identified support-function witness.
    funext ξ
    apply eq_proximityOperator_of_isProxPoint
      (properIoi (σ[Ω]) (isProper_supportFunction_of_nonempty Ω hne))
      (hasUniqueProxPoint_of_mem_gammaZero
        (properIoi (σ[Ω]) (isProper_supportFunction_of_nonempty Ω hne))
        (example_11_2_2_supportFunction_mem_gammaZero Ω hne))
    rw [← hconj]
    exact proximityOperator_isProxPoint
      (ι[Ω]∗[hιΩ])
      (hasUniqueProxPoint_of_mem_gammaZero
        (ι[Ω]∗[hιΩ])
        (gammaZeroConjugate_mem_gammaZero hιΩ))
      ξ
  calc
    Prox[
        properIoi (σ[Ω]) (isProper_supportFunction_of_nonempty Ω hne),
        example_11_2_2_supportFunction_mem_gammaZero Ω hne
      ] = Prox⋆[ι[Ω], hιΩ] := by
        rw [hproxConj]
    _ = fun ξ : ℝ ↦ ξ - Prox[ι[Ω], hιΩ] ξ := by
        -- Moreau's decomposition at parameter `1` gives the projection residual.
        funext ξ
        exact conjugate_proximityOperator_eq_sub_proximityOperator (ι[Ω]) hιΩ ξ
    _ = softThresholder Ω := by
        funext ξ
        rw [softThresholder_eq_sub_projectionPoint hne hcl hconv]
        exact congrArg (ξ - ·)
          (example_24_34_1_proximityOperator_indicator_closedInterval hne hcl hconv ξ).1

end ClosedInterval

section RealInterval

variable {a b : ℝ}

local notation "Ω" => Set.Icc a b

/-- The soft thresholder on the bounded interval `[a,b] ⊆ ℝ`, formula `(24.65)` with
`inf Ω = a` and `sup Ω = b`. -/
def intervalSoftThresholder (a b : ℝ) : ℝ → ℝ :=
  fun η ↦ if η < a then η - a else if η ∈ Set.Icc a b then 0 else η - b

/-- The metric projection onto `[a,b]` viewed as an `ℝ → ℝ` clamp map. -/
def projIccReal (h : a ≤ b) : ℝ → ℝ :=
  fun ξ ↦ Set.projIcc a b h ξ

/-- `projIccReal` is the scalar-valued coercion of the canonical projection `Set.projIcc`. -/
@[simp] theorem projIccReal_apply (h : a ≤ b) (ξ : ℝ) :
    projIccReal h ξ = ((Set.projIcc a b h ξ : Ω) : ℝ) := rfl

/-- Helper for Example 24.34: a point of `C` whose distance is bounded by every distance to `C`
realizes `Metric.infDist x C`. -/
private theorem dist_eq_infDist_of_forall_le {X : Type*} [MetricSpace X] {C : Set X} {x p : X}
    (hp : p ∈ C) (hmin : ∀ q ∈ C, dist x p ≤ dist x q) :
    dist x p = Metric.infDist x C := by
  -- Convert the pointwise minimizing property into the defining infimum formula.
  apply le_antisymm
  · rw [Metric.le_infDist ⟨p, hp⟩]
    intro q hq
    exact hmin q hq
  · exact Metric.infDist_le_dist_of_mem hp

/-- Helper for Example 24.34: projection onto `[a,b]` minimizes the scalar distance to every
point of the interval. -/
private theorem abs_sub_projIccReal_le_abs_sub_of_mem_Icc (h : a ≤ b) (ξ η : ℝ)
    (hη : η ∈ Ω) :
    |ξ - projIccReal h ξ| ≤ |ξ - η| := by
  rcases hη with ⟨hη_left, hη_right⟩
  -- Split according to whether `ξ` lies to the left, inside, or to the right of the interval.
  by_cases hξ_left : ξ ≤ a
  · rw [projIccReal, Set.projIcc_of_le_left h hξ_left]
    have hξa_nonpos : ξ - a ≤ 0 := by
      linarith
    have hξη_nonpos : ξ - η ≤ 0 := by
      linarith
    rw [abs_of_nonpos hξa_nonpos, abs_of_nonpos hξη_nonpos]
    linarith
  · by_cases hξ_right : b ≤ ξ
    · rw [projIccReal, Set.projIcc_of_right_le h hξ_right]
      have hξb_nonneg : 0 ≤ ξ - b := by
        linarith
      have hξη_nonneg : 0 ≤ ξ - η := by
        linarith
      rw [abs_of_nonneg hξb_nonneg, abs_of_nonneg hξη_nonneg]
      linarith
    · have hξ_mem : ξ ∈ Ω := by
        constructor <;> linarith
      rw [projIccReal, Set.projIcc_of_mem h hξ_mem]
      simp

/-- Helper for Example 24.34: the interval clamp `projIccReal h ξ` is the best approximation to
`ξ` from `Ω = Set.Icc a b`. -/
private theorem isBestApproximation_projIccReal (h : a ≤ b) (ξ : ℝ) :
    IsBestApproximation ξ Ω (projIccReal h ξ) := by
  refine (isBestApproximation_iff_mem_and_dist_eq_infDist ξ Ω (projIccReal h ξ)).2 ?_
  refine ⟨?_, ?_⟩
  · -- The scalar clamp lands in the interval by construction.
    change ((Set.projIcc a b h ξ : Ω) : ℝ) ∈ Ω
    exact (Set.projIcc a b h ξ).2
  · -- The clamp minimizes the distance to every interval point, hence realizes `Metric.infDist`.
    apply dist_eq_infDist_of_forall_le
    · change ((Set.projIcc a b h ξ : Ω) : ℝ) ∈ Ω
      exact (Set.projIcc a b h ξ).2
    · intro η hη
      simpa [Real.dist_eq] using
        abs_sub_projIccReal_le_abs_sub_of_mem_Icc h ξ η hη

/-- The projection onto the closed interval `[a,b]` is the usual clamp map. -/
theorem projIcc_eq_piecewise (h : a ≤ b) :
    projIccReal h =
      fun ξ ↦ if ξ < a then a else if ξ ∈ Ω then ξ else b := by
  funext ξ
  -- Split by the same three branches as the textbook clamp formula.
  by_cases hξ_left : ξ < a
  · simp [projIccReal, hξ_left, Set.projIcc_of_le_left, hξ_left.le]
  · by_cases hξ_mem : ξ ∈ Ω
    · simp [projIccReal, hξ_left, Set.projIcc_of_mem, hξ_mem]
    · have hξ_right : b ≤ ξ := by
        by_contra hξ_right
        exact hξ_mem ⟨le_of_not_gt hξ_left, le_of_not_ge hξ_right⟩
      simp [projIccReal, hξ_left, hξ_mem, Set.projIcc_of_right_le, hξ_right]

/-- The interval soft thresholder is the residual `Id - P_[a,b]`. -/
theorem intervalSoftThresholder_eq_sub_projIcc (h : a ≤ b) :
    intervalSoftThresholder a b =
      fun ξ ↦ ξ - projIccReal h ξ := by
  funext ξ
  -- Rewrite the projection by the clamp formula and check the same three scalar branches.
  rw [projIcc_eq_piecewise h]
  by_cases hξ_left : ξ < a
  · simp [intervalSoftThresholder, hξ_left]
  · by_cases hξ_mem : ξ ∈ Ω
    · simp [intervalSoftThresholder, hξ_left, hξ_mem]
    · simp [intervalSoftThresholder, hξ_left, hξ_mem]

/-- Example 24.34 (i) for a bounded interval: for `Ω = [a,b]` with `a ≤ b`, the proximity operator
of the indicator of `Ω` is the metric projection onto `Ω`. -/
theorem example_24_34_1_proximityOperator_indicator_Icc_eq_projIcc (h : a ≤ b) :
    proximityOperator (ι[Ω])
      (hasUniqueProxPoint_indicator_of_nonempty_isClosed_convex
        (Set.nonempty_Icc.2 h)
        isClosed_Icc
        (convex_Icc a b)) =
      projIccReal h := by
  funext ξ
  -- Promote the scalar best-approximation statement to a proximal-point statement.
  have hprox : IsProxPoint (ι[Ω]) ξ (projIccReal h ξ) := by
    have hnonempty : Set.Nonempty Ω := Set.nonempty_Icc.2 h
    exact (isProxPoint_indicator_iff_isBestApproximation hnonempty ξ (projIccReal h ξ)).2
      (isBestApproximation_projIccReal h ξ)
  -- Uniqueness of proximal points for the indicator identifies the proximal operator value.
  exact
    (eq_proximityOperator_of_isProxPoint
      (ι[Ω])
      (hasUniqueProxPoint_indicator_of_nonempty_isClosed_convex
        (Set.nonempty_Icc.2 h)
        isClosed_Icc
        (convex_Icc a b))
      hprox).symm

/-- On a bounded interval `[a,b]` with `a ≤ b`, the soft thresholder of formula `(24.65)` is
`intervalSoftThresholder a b`. -/
theorem softThresholder_Icc_eq_intervalSoftThresholder (h : a ≤ b) :
    softThresholder Ω = intervalSoftThresholder a b := by
  funext η
  rw [softThresholder, sInf_coe_image_eq_of_isLeast (isLeast_Icc h),
    sSup_coe_image_eq_of_isGreatest (isGreatest_Icc h), intervalSoftThresholder]
  simp only [EReal.coe_lt_coe_iff, EReal.toReal_coe]

/-- Example 24.34 (ii) for a bounded interval: for `Ω = [a,b]` with `a ≤ b`, the proximity operator
of the support function `σ_Ω` is the interval soft thresholder. -/
theorem example_24_34_2_proximityOperator_supportFunction_Icc_eq_intervalSoftThresholder
    (h : a ≤ b) :
    Prox[
      properIoi (σ[Ω])
        (isProper_supportFunction_of_nonempty Ω (Set.nonempty_Icc.2 h)),
      example_11_2_2_supportFunction_mem_gammaZero Ω
        (Set.nonempty_Icc.2 h)
    ] = intervalSoftThresholder a b :=
  (example_24_34_2_proximityOperator_supportFunction_closedInterval
    (Set.nonempty_Icc.2 h) isClosed_Icc (convex_Icc a b)).trans
      (softThresholder_Icc_eq_intervalSoftThresholder h)

end RealInterval

section RealSoftThreshold

/-- Helper for Example 24.34: the scaled absolute-value kernel `ξ ↦ ω |ξ|` is the support
function of the symmetric interval `[-ω, ω]`. -/
private theorem scaledNormKernelOfPos_eq_supportFunction_Icc_neg_self_self (ω : PosReal) :
    scaledNormKernelOfPos ω =
      properIoi (σ[Set.Icc (-(ω : ℝ)) (ω : ℝ)])
        (isProper_supportFunction_of_nonempty
          (Set.Icc (-(ω : ℝ)) (ω : ℝ))
          (Set.nonempty_Icc.2 (by linarith [ω.2]))) := by
  funext ξ
  apply Subtype.ext
  have habs :
      σ[Set.Icc (-1 : ℝ) 1] ξ = ((|ξ| : ℝ) : EReal) := by
    simpa [Function.asEReal_apply] using
      congrFun supportFunction_Icc_neg_one_one_eq_abs ξ
  have hIcc :
      ((ω : ℝ) • Set.Icc (-1 : ℝ) 1) = Set.Icc (-(ω : ℝ)) (ω : ℝ) := by
    ext u
    constructor
    · intro hu
      rcases Set.mem_smul_set.mp hu with ⟨t, ht, rfl⟩
      constructor
      · change -(ω : ℝ) ≤ (ω : ℝ) * t
        nlinarith [ht.1, ω.2]
      · change (ω : ℝ) * t ≤ (ω : ℝ)
        nlinarith [ht.2, ω.2]
    · intro hu
      refine Set.mem_smul_set.mpr ?_
      refine ⟨u / (ω : ℝ), ?_, ?_⟩
      · constructor
        · rw [le_div_iff₀ ω.2]
          simpa using hu.1
        · rw [div_le_iff₀ ω.2]
          simpa using hu.2
      · change (ω : ℝ) * (u / (ω : ℝ)) = u
        field_simp [ω.2.ne']
  -- Scale the unit interval support function and identify the scaled set.
  calc
    ((scaledNormKernelOfPos ω ξ : Set.Ioi (⊥ : EReal)) : EReal) =
        (((ω : ℝ) * ‖ξ‖ : ℝ) : EReal) := scaledNormKernelOfPos_apply ω ξ
    _ = (((ω : ℝ) * |ξ| : ℝ) : EReal) := by simp [Real.norm_eq_abs]
    _ = ((ω : ℝ) : EReal) * σ[Set.Icc (-1 : ℝ) 1] ξ := by
          rw [habs]
          exact (EReal.coe_mul (ω : ℝ) |ξ|).symm
    _ = (σ[Set.Icc (-1 : ℝ) 1] ∘ fun u : ℝ ↦ (ω : ℝ) • u) ξ :=
          (congrFun
            (supportFunction_comp_pos_smul_eq_mul_supportFunction
              (Set.Icc (-1 : ℝ) 1) ω.2)
            ξ).symm
    _ = σ[((ω : ℝ) • Set.Icc (-1 : ℝ) 1)] ξ :=
          congrFun
            (supportFunction_comp_smul_eq_supportFunction_smul_set
              (Set.Icc (-1 : ℝ) 1) (ω : ℝ))
            ξ
    _ = σ[Set.Icc (-(ω : ℝ)) (ω : ℝ)] ξ := by rw [hIcc]

/-- Helper for Example 24.34: the symmetric interval soft thresholder is the usual real
soft-threshold formula. -/
private theorem intervalSoftThresholder_eq_sign_mul_max (ω : PosReal) :
    intervalSoftThresholder (-(ω : ℝ)) (ω : ℝ) =
      fun ξ : ℝ ↦ Real.sign ξ * max (|ξ| - (ω : ℝ)) 0 := by
  funext ξ
  -- Split according to the three scalar regions in formula `(24.66)`.
  by_cases hξ_left : ξ < -(ω : ℝ)
  · have hξ_neg : ξ < 0 := lt_trans hξ_left (by linarith [ω.2])
    have hω_lt_negξ : (ω : ℝ) < -ξ := by
      linarith
    have hsoft :
        intervalSoftThresholder (-(ω : ℝ)) (ω : ℝ) ξ = ξ + (ω : ℝ) := by
      simp [intervalSoftThresholder, hξ_left]
    rw [hsoft]
    rw [Real.sign_of_neg hξ_neg, abs_of_neg hξ_neg,
      max_eq_left (sub_nonneg.mpr hω_lt_negξ.le)]
    ring
  · by_cases hξ_mid : ξ ≤ (ω : ℝ)
    · have hnegω_le_ξ : -(ω : ℝ) ≤ ξ := le_of_not_gt hξ_left
      have habs_le : |ξ| ≤ (ω : ℝ) := abs_le.mpr ⟨by linarith, hξ_mid⟩
      have hξ_mem : ξ ∈ Set.Icc (-(ω : ℝ)) (ω : ℝ) := ⟨hnegω_le_ξ, hξ_mid⟩
      simp [intervalSoftThresholder, hξ_left, hξ_mem, habs_le]
    · have hω_lt_ξ : (ω : ℝ) < ξ := lt_of_not_ge hξ_mid
      have hξ_pos : 0 < ξ := lt_trans ω.2 hω_lt_ξ
      have hξ_mem : ξ ∉ Set.Icc (-(ω : ℝ)) (ω : ℝ) := by
        intro hmem
        exact hξ_mid hmem.2
      have hsoft :
          intervalSoftThresholder (-(ω : ℝ)) (ω : ℝ) ξ = ξ - (ω : ℝ) := by
        simp [intervalSoftThresholder, hξ_left, hξ_mem]
      rw [hsoft]
      rw [Real.sign_of_pos hξ_pos, abs_of_pos hξ_pos,
        max_eq_left (sub_nonneg.mpr hω_lt_ξ.le)]
      ring

/-- Part (iii) of Example 24.34: for `ω ∈ ℝ_{++}`, the proximity operator of `ξ ↦ ω |ξ|` on `ℝ`
is the soft-threshold map `ξ ↦ sign(ξ) max {|ξ| - ω, 0}`. -/
theorem example_24_34_3_proximityOperator_scaledNorm_real_eq_sign_mul_max
    (ω : PosReal) :
    Prox[scaledNormKernelOfPos ω, scaledNormKernelOfPos_mem_gammaZero ω] =
      fun ξ : ℝ ↦ Real.sign ξ * max (|ξ| - (ω : ℝ)) 0 := by
  funext ξ
  let σω : ℝ → Set.Ioi (⊥ : EReal) :=
    properIoi (σ[Set.Icc (-(ω : ℝ)) (ω : ℝ)])
      (isProper_supportFunction_of_nonempty
        (Set.Icc (-(ω : ℝ)) (ω : ℝ))
        (Set.nonempty_Icc.2 (by linarith [ω.2])))
  have hscaled : scaledNormKernelOfPos ω = σω := by
    simpa [σω] using scaledNormKernelOfPos_eq_supportFunction_Icc_neg_self_self ω
  have hproxσ :
      IsProxPoint σω ξ (intervalSoftThresholder (-(ω : ℝ)) (ω : ℝ) ξ) := by
    have hEq :
        Prox[σω,
          example_11_2_2_supportFunction_mem_gammaZero
            (Set.Icc (-(ω : ℝ)) (ω : ℝ))
            (Set.nonempty_Icc.2 (by linarith [ω.2]))] =
          intervalSoftThresholder (-(ω : ℝ)) (ω : ℝ) := by
      simpa [σω] using
        example_24_34_2_proximityOperator_supportFunction_Icc_eq_intervalSoftThresholder
          (show -(ω : ℝ) ≤ (ω : ℝ) by linarith [ω.2])
    -- Read the interval-soft-threshold formula as the support-function proximal point.
    simpa [hEq] using
      proximityOperator_isProxPoint σω
        (hasUniqueProxPoint_of_mem_gammaZero σω
          (example_11_2_2_supportFunction_mem_gammaZero
            (Set.Icc (-(ω : ℝ)) (ω : ℝ))
            (Set.nonempty_Icc.2 (by linarith [ω.2]))))
        ξ
  have hproxScaled :
      IsProxPoint (scaledNormKernelOfPos ω) ξ
        (intervalSoftThresholder (-(ω : ℝ)) (ω : ℝ) ξ) := by
    -- Transport the proximal-point statement across the support-function identification.
    simpa [hscaled] using hproxσ
  calc
    Prox[scaledNormKernelOfPos ω, scaledNormKernelOfPos_mem_gammaZero ω] ξ =
        intervalSoftThresholder (-(ω : ℝ)) (ω : ℝ) ξ := by
          simpa using
            (eq_proximityOperator_of_isProxPoint
              (scaledNormKernelOfPos ω)
              (hasUniqueProxPoint_of_mem_gammaZero
                (scaledNormKernelOfPos ω)
                (scaledNormKernelOfPos_mem_gammaZero ω))
              hproxScaled).symm
    _ = Real.sign ξ * max (|ξ| - (ω : ℝ)) 0 := by
          rw [intervalSoftThresholder_eq_sign_mul_max]

end RealSoftThreshold

end

end ERealFunction
