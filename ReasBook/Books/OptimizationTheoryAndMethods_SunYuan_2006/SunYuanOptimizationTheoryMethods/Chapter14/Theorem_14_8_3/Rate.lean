/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter14.Theorem_14_8_3.Neighborhood

noncomputable section

open Filter
open scoped GeneralizedJacobian

section Chapter14Theorem1483

variable {n : ℕ}

private abbrev Point (n : ℕ) := EuclideanSpace ℝ (Fin n)
private abbrev JacobianMap (n : ℕ) := Point n →L[ℝ] Point n

/-- `SemismoothNewtonHasEventualRpowErrorEstimateOnClosedBall F xStar p r` means
that the semismooth Newton method `(14.8.18)` is well-defined on `Metric.closedBall xStar r`
and every semismooth Newton method for `F` whose initial point lies there satisfies the textbook
eventual estimate `‖x_(k + 1) - xStar‖ ≤ C * ‖x_k - xStar‖^(1 + p)` on a tail. This is the
source-facing local-rate owner for Theorem 14.8.3. -/
class SemismoothNewtonHasEventualRpowErrorEstimateOnClosedBall
    (F : Point n → Point n) (xStar : Point n) (p r : ℝ) : Prop where
  /-- The semismooth Newton method is well-defined on `Metric.closedBall xStar r`. -/
  wellDefined :
    SemismoothNewtonWellDefinedOnClosedBall F xStar r
  /-- Every semismooth Newton method for `F` started in `Metric.closedBall xStar r` satisfies
  the eventual error estimate
  `‖x_(k + 1) - xStar‖ ≤ C * ‖x_k - xStar‖^(1 + p)` on a tail. -/
  hasEventualRpowErrorEstimateTo_of_method (method : NonsmoothNewtonMethod n)
      (_ : method.map = F)
      (_ : method.initialPoint ∈ Metric.closedBall xStar r) :
      ∃ C ∈ Set.Ioi (0 : ℝ),
        ∀ᶠ k in atTop,
          ‖method.iterate (k + 1) - xStar‖ ≤
            C * Real.rpow ‖method.iterate k - xStar‖ (1 + p)

/-- `SemismoothNewtonHasEventualRpowErrorEstimateOnClosedBall F xStar p r` holds
exactly when the semismooth Newton method `(14.8.18)` is well-defined on
`Metric.closedBall xStar r` and every semismooth Newton method for `F` whose initial point lies
there satisfies the textbook eventual estimate
`‖x_(k + 1) - xStar‖ ≤ C * ‖x_k - xStar‖^(1 + p)` on a tail. -/
theorem semismoothNewtonHasEventualRpowErrorEstimateOnClosedBall_iff
    (F : Point n → Point n) (xStar : Point n) (p r : ℝ) :
    SemismoothNewtonHasEventualRpowErrorEstimateOnClosedBall F xStar p r ↔
      SemismoothNewtonWellDefinedOnClosedBall F xStar r ∧
      (∀ method : NonsmoothNewtonMethod n,
        method.map = F →
        method.initialPoint ∈ Metric.closedBall xStar r →
          ∃ C ∈ Set.Ioi (0 : ℝ),
            ∀ᶠ k in atTop,
              ‖method.iterate (k + 1) - xStar‖ ≤
                C * Real.rpow ‖method.iterate k - xStar‖ (1 + p)) := by
  constructor
  · intro h
    exact ⟨h.wellDefined, h.hasEventualRpowErrorEstimateTo_of_method⟩
  · rintro ⟨hWellDefined, hEstimate⟩
    exact
      { wellDefined := hWellDefined
        hasEventualRpowErrorEstimateTo_of_method := hEstimate }

/-- `SemismoothNewtonHasQOrderConvergenceOnClosedBall F xStar p r` is the canonical Chapter 1
strengthening of the source-facing eventual-error-estimate owner: every admissible semismooth
Newton method on the closed ball has `Q`-order convergence of order `1 + p` relative to
`xStar`, and therefore satisfies the textbook eventual estimate by the Chapter 1 bridge theorem
`HasQOrderConvergenceTo.hasEventualRpowErrorEstimateTo`. -/
class SemismoothNewtonHasQOrderConvergenceOnClosedBall
    (F : Point n → Point n) (xStar : Point n) (p r : ℝ) : Prop where
  /-- The semismooth Newton method is well-defined on `Metric.closedBall xStar r`. -/
  wellDefined :
    SemismoothNewtonWellDefinedOnClosedBall F xStar r
  /-- Every semismooth Newton method for `F` started in `Metric.closedBall xStar r` has the
  canonical Chapter 1 `Q`-order convergence of order `1 + p` relative to `xStar`. -/
  hasQOrderConvergenceTo_of_method (method : NonsmoothNewtonMethod n)
      (_ : method.map = F)
      (_ : method.initialPoint ∈ Metric.closedBall xStar r) :
      ∃ β : ℝ, HasQOrderConvergenceTo method.iterate xStar (1 + p) β

/-- `SemismoothNewtonHasQOrderConvergenceOnClosedBall F xStar p r` holds
exactly when the semismooth Newton method `(14.8.18)` is well-defined on
`Metric.closedBall xStar r` and every semismooth Newton method for `F` whose initial point lies
there has the canonical Chapter 1 `Q`-order convergence of order `1 + p` relative to `xStar`. -/
theorem semismoothNewtonHasQOrderConvergenceOnClosedBall_iff
    (F : Point n → Point n) (xStar : Point n) (p r : ℝ) :
    SemismoothNewtonHasQOrderConvergenceOnClosedBall F xStar p r ↔
      SemismoothNewtonWellDefinedOnClosedBall F xStar r ∧
      (∀ method : NonsmoothNewtonMethod n,
        method.map = F →
        method.initialPoint ∈ Metric.closedBall xStar r →
          ∃ β : ℝ, HasQOrderConvergenceTo method.iterate xStar (1 + p) β) := by
  constructor
  · intro h
    exact ⟨h.wellDefined, h.hasQOrderConvergenceTo_of_method⟩
  · rintro ⟨hWellDefined, hQOrder⟩
    exact
      { wellDefined := hWellDefined
        hasQOrderConvergenceTo_of_method := hQOrder }

/-- The canonical Chapter 1 `Q`-order basin refines to the source-facing eventual error estimate
basin on the same closed ball. -/
instance
    semismoothNewtonHasEventualRpowErrorEstimateOnClosedBall_of_hasQOrderConvergenceOnClosedBall
    {F : Point n → Point n} {xStar : Point n} {p r : ℝ}
    [h : SemismoothNewtonHasQOrderConvergenceOnClosedBall F xStar p r] :
    SemismoothNewtonHasEventualRpowErrorEstimateOnClosedBall F xStar p r where
  wellDefined := h.wellDefined
  hasEventualRpowErrorEstimateTo_of_method method h_map h_initial := by
    rcases h.hasQOrderConvergenceTo_of_method method h_map h_initial with ⟨β, hβ⟩
    exact hβ.hasEventualRpowErrorEstimateTo

/-- Helper for Chapter14 Theorem 14.8.3: a uniform one-step
`‖x⁺ - xStar‖ ≤ C * ‖x - xStar‖^(1 + p)` estimate on the closed ball packages directly into the
source-facing eventual `rpow` error estimate owner. -/
lemma semismoothNewtonHasEventualRpowErrorEstimateOnClosedBall_of_stepEstimate
    (F : Point n → Point n) (xStar : Point n) (p r C : ℝ)
    (hWellDefined : SemismoothNewtonWellDefinedOnClosedBall F xStar r)
    (hStepEstimate :
      ∀ ⦃x : Point n⦄, (hx : x ∈ Metric.closedBall xStar r) →
        ∀ ⦃V : JacobianMap n⦄, (hV : V ∈ (∂ F) x) →
          ‖generalizedNewtonStep F x V (hWellDefined.selectedOperator_isInvertible hx hV) - xStar‖ ≤
            C * Real.rpow ‖x - xStar‖ (1 + p))
    (hC : C ∈ Set.Ioi (0 : ℝ)) :
    SemismoothNewtonHasEventualRpowErrorEstimateOnClosedBall F xStar p r := by
  refine
    { wellDefined := hWellDefined
      hasEventualRpowErrorEstimateTo_of_method := ?_ }
  intro method hMap hInitial
  refine ⟨C, hC, ?_⟩
  have hIterateMem :
      ∀ k : ℕ, method.iterate k ∈ Metric.closedBall xStar r :=
    iterate_mem_closedBall_of_semismoothNewtonWellDefined hWellDefined method hMap hInitial
  refine Filter.Eventually.of_forall ?_
  intro k
  have hSelected :
      method.selectedOperator k ∈ (∂ F) (method.iterate k) := by
    simpa [hMap] using method.selectedOperator_mem_at k
  have hStep :
      ‖generalizedNewtonStep F (method.iterate k) (method.selectedOperator k)
          (method.selectedOperator_isInvertible_at k) - xStar‖ ≤
        C * Real.rpow ‖method.iterate k - xStar‖ (1 + p) := by
    simpa [hMap] using hStepEstimate (hIterateMem k) hSelected
  simpa [hMap, method.iterate_succ_eq_generalizedNewtonStep] using hStep

/-- Helper for Chapter14 Theorem 14.8.3: a one-step order estimate on a larger closed ball
restricts directly to any smaller concentric closed ball. -/
lemma stepEstimate_mono_closedBall
    (F : Point n → Point n) (xStar : Point n) (p rSmall rLarge C : ℝ)
    (hr : rSmall ≤ rLarge)
    (hStepEstimate :
      ∀ ⦃x : Point n⦄, (hx : x ∈ Metric.closedBall xStar rLarge) →
        ∀ ⦃V : JacobianMap n⦄, (hV : V ∈ (∂ F) x) →
          ∀ (hVInv : V.IsInvertible),
            ‖generalizedNewtonStep F x V hVInv - xStar‖ ≤
              C * Real.rpow ‖x - xStar‖ (1 + p)) :
    ∀ ⦃x : Point n⦄, (hx : x ∈ Metric.closedBall xStar rSmall) →
      ∀ ⦃V : JacobianMap n⦄, (hV : V ∈ (∂ F) x) →
        ∀ (hVInv : V.IsInvertible),
          ‖generalizedNewtonStep F x V hVInv - xStar‖ ≤
            C * Real.rpow ‖x - xStar‖ (1 + p) := by
  intro x hx V hV hVInv
  exact hStepEstimate (Metric.closedBall_subset_closedBall hr hx) hV hVInv

/-- Helper for Chapter14 Theorem 14.8.3: the `IsBigO` remainder already stored in
`OrderSemismoothAt F xStar p` yields a uniform closed-ball estimate for
`‖V (x - xStar) - oneSidedDirectionalDeriv F xStar (x - xStar)‖`. -/
lemma orderSemismoothRemainderBoundOnClosedBall
    (F : Point n → Point n) (xStar : Point n) (p : ℝ)
    (h_order : OrderSemismoothAt F xStar p) :
    ∃ r > 0, ∃ C ∈ Set.Ioi (0 : ℝ),
      ∀ ⦃x : Point n⦄, x ∈ Metric.closedBall xStar r →
        ∀ ⦃V : JacobianMap n⦄, V ∈ (∂ F) x →
          ‖V (x - xStar) - oneSidedDirectionalDeriv F xStar (x - xStar)‖ ≤
            C * Real.rpow ‖x - xStar‖ (1 + p) := by
  have hBigO := h_order.isBigO_remainder
  rw [Asymptotics.isBigO_iff'] at hBigO
  rcases hBigO with ⟨C, hC, hCbound⟩
  let ownerSet : Set (JacobianMap n × Point n) :=
    {q : JacobianMap n × Point n | q.1 ∈ (∂ F) (xStar + q.2)}
  let targetSet : Set (JacobianMap n × Point n) :=
    {q : JacobianMap n × Point n |
      ‖semismoothRemainder F xStar q‖ ≤ C * Real.rpow ‖q.2‖ (1 + p)}
  have hTarget : targetSet ∈ semismoothRemainderFilter F xStar := by
    -- First remove the scalar norm on the right-hand side of the `IsBigO` bound.
    refine hCbound.mono ?_
    intro q hq
    simpa [targetSet, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)] using hq
  rw [semismoothRemainderFilter] at hTarget
  rcases (Filter.mem_inf_iff_superset.mp hTarget) with ⟨u, hu, v, hv, huv⟩
  have huOwner : ownerSet ⊆ u := by
    simpa [ownerSet, Filter.mem_principal] using hu
  rcases Filter.mem_comap.mp hv with ⟨w, hw, hwsub⟩
  rcases Metric.mem_nhds_iff.mp hw with ⟨δ, hδ, hδsub⟩
  refine ⟨δ / 2, by linarith, C, hC, ?_⟩
  intro x hx V hV
  let q : JacobianMap n × Point n := (V, x - xStar)
  have hxBall : x - xStar ∈ Metric.ball (0 : Point n) δ := by
    refine Metric.mem_ball.2 ?_
    calc
      dist (x - xStar) (0 : Point n) = ‖x - xStar‖ := by simp
      _ ≤ δ / 2 := by
        simpa [Metric.mem_closedBall, dist_eq_norm] using hx
      _ < δ := by linarith
  have hxw : x - xStar ∈ w := hδsub hxBall
  have hqv : q ∈ v := hwsub (by simpa [q] using hxw)
  have hqOwner : q ∈ ownerSet := by
    have hxEq : xStar + (x - xStar) = x := by abel
    simpa [q, ownerSet, hxEq] using hV
  have hqTarget : q ∈ targetSet := huv ⟨huOwner hqOwner, hqv⟩
  simpa [q, targetSet, semismoothRemainder_apply] using hqTarget

/-- Helper for Chapter14 Theorem 14.8.3: a nonnegative step of length `s` along a unit direction
has distance exactly `s` from the base point. This keeps the ray geometry out of the main
order-semismoothness proof. -/
lemma dist_add_smul_eq_of_unit_of_nonneg
    (xStar u : Point n) (hu : ‖u‖ = 1) {s : ℝ} (hs : 0 ≤ s) :
    dist (xStar + s • u) xStar = s := by
  -- Collapse the translated distance to the norm of the ray increment.
  calc
    dist (xStar + s • u) xStar = ‖(xStar + s • u) - xStar‖ := by
      simp [dist_eq_norm]
    _ = ‖s • u‖ := by
      abel_nf
    _ = |s| * ‖u‖ := by
      rw [norm_smul, Real.norm_eq_abs]
    _ = s := by
      rw [abs_of_nonneg hs, hu, mul_one]

/-- Helper for Chapter14 Theorem 14.8.3: every point on a short unit-speed ray segment stays in
the corresponding closed ball around the base point. -/
lemma add_smul_mem_closedBall_of_unit_of_nonneg
    (xStar u : Point n) (hu : ‖u‖ = 1) {s r : ℝ}
    (hs : 0 ≤ s) (hsr : s ≤ r) :
    xStar + s • u ∈ Metric.closedBall xStar r := by
  -- Read closed-ball membership directly from the exact ray distance.
  rw [Metric.mem_closedBall]
  exact (dist_add_smul_eq_of_unit_of_nonneg xStar u hu hs).le.trans hsr

/-- Internal bridge for Chapter14 Theorem 14.8.3: the source owner
`OrderSemismoothAt F xStar p` first yields an order-`p` bound for the normalized directional
defect `A u - F'(xStar; u)` along every short fixed ray. -/
lemma fixedRayDirectionalRemainderBoundOnSegment
    (F : Point n → Point n) (xStar : Point n) (p : ℝ)
    (h_order : OrderSemismoothAt F xStar p) :
    ∃ r > 0, ∃ C ∈ Set.Ioi (0 : ℝ),
      ∀ ⦃u : Point n⦄, ‖u‖ = 1 →
        ∀ ⦃t s : ℝ⦄, 0 < s → s ≤ t → t ≤ r →
          ∀ ⦃A : JacobianMap n⦄, A ∈ (∂ F) (xStar + s • u) →
            ‖A u - oneSidedDirectionalDeriv F xStar u‖ ≤
              C * Real.rpow t p := by
  rcases orderSemismoothRemainderBoundOnClosedBall F xStar p h_order with
    ⟨r, hr, C, hC, hRem⟩
  refine ⟨r, hr, C, hC, ?_⟩
  intro u hu t s hs_pos hs_lt ht_le A hA
  have hxBall : xStar + s • u ∈ Metric.closedBall xStar r := by
    -- The short fixed-ray segment stays inside the same closed ball as its endpoint bound `t`.
    exact
      add_smul_mem_closedBall_of_unit_of_nonneg
        xStar u hu hs_pos.le (le_trans hs_lt ht_le)
  have hRay :
      ‖A (s • u) - oneSidedDirectionalDeriv F xStar (s • u)‖ ≤
        C * Real.rpow s (1 + p) := by
    -- Evaluate the closed-ball remainder estimate at the ray point `xStar + s • u`.
    have hShift :
        (xStar + s • u) - xStar = s • u := by
      abel_nf
    simpa [hShift, norm_smul, Real.norm_eq_abs, abs_of_pos hs_pos, hu] using hRem hxBall hA
  have hDirSmul :
      oneSidedDirectionalDeriv F xStar (s • u) =
        s • oneSidedDirectionalDeriv F xStar u := by
    -- Positive homogeneity transports the directional derivative from `u` to `s • u`.
    simpa using
      oneSidedDirectionalDeriv_smul_pos
        (F := F) (xStar := xStar) (h := u) (t := s) hs_pos
        (h_order.hasOneSidedDirectionalDerivAt u)
  have hNormEq :
      ‖A (s • u) - oneSidedDirectionalDeriv F xStar (s • u)‖ =
        s * ‖A u - oneSidedDirectionalDeriv F xStar u‖ := by
    -- Rewrite the fixed-ray defect as one positive scalar multiple.
    calc
      ‖A (s • u) - oneSidedDirectionalDeriv F xStar (s • u)‖
          = ‖s • (A u - oneSidedDirectionalDeriv F xStar u)‖ := by
              rw [map_smul, hDirSmul, smul_sub]
      _ = s * ‖A u - oneSidedDirectionalDeriv F xStar u‖ := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs_pos]
  have hsPow :
      Real.rpow s (1 + p) = s * Real.rpow s p := by
    -- Split off one power of the positive ray parameter `s`.
    calc
      Real.rpow s (1 + p) = Real.rpow s (p + 1) := by ring_nf
      _ = Real.rpow s p * Real.rpow s 1 := by
            exact Real.rpow_add hs_pos p 1
      _ = s * Real.rpow s p := by
            simpa [Real.rpow_one, mul_comm, mul_left_comm, mul_assoc]
  have hBaseAtS :
      ‖A u - oneSidedDirectionalDeriv F xStar u‖ ≤
        C * Real.rpow s p := by
    -- Divide the order-`1 + p` remainder bound by the positive scalar `s`.
    have hScaledBound :
        s * ‖A u - oneSidedDirectionalDeriv F xStar u‖ ≤
          C * (s * Real.rpow s p) := by
      calc
        s * ‖A u - oneSidedDirectionalDeriv F xStar u‖
            = ‖A (s • u) - oneSidedDirectionalDeriv F xStar (s • u)‖ := by
                rw [hNormEq]
        _ ≤ C * Real.rpow s (1 + p) := hRay
        _ = C * (s * Real.rpow s p) := by
              rw [hsPow]
    have hScaled :
        (s * ‖A u - oneSidedDirectionalDeriv F xStar u‖) / s ≤
          C * Real.rpow s p := by
      refine (div_le_iff₀ hs_pos).2 ?_
      simpa [mul_assoc, mul_left_comm, mul_comm] using hScaledBound
    simpa [hs_pos.ne', mul_assoc, mul_left_comm, mul_comm] using hScaled
  have hMono :
      Real.rpow s p ≤ Real.rpow t p :=
    Real.rpow_le_rpow hs_pos.le hs_lt h_order.zero_lt_order.le
  -- Monotonicity upgrades the bound from the intermediate time `s` to the endpoint time `t`.
  calc
    ‖A u - oneSidedDirectionalDeriv F xStar u‖ ≤
        C * Real.rpow s p := hBaseAtS
    _ ≤ C * Real.rpow t p := by
      exact mul_le_mul_of_nonneg_left hMono hC.le

/-- Internal bridge for Chapter14 Theorem 14.8.3: the source owner
`OrderSemismoothAt F xStar p` supplies the secant remainder estimate `(14.8.14)` on a small
closed ball around `xStar`. This estimate stays internal to the local-rate proof and is not an
extra public textbook hypothesis. -/
lemma orderSemismoothSecantEstimateOnClosedBall
    (F : Point n → Point n) (xStar : Point n) (p : ℝ)
    (h_order : OrderSemismoothAt F xStar p) :
    ∃ r > 0, ∃ C ∈ Set.Ioi (0 : ℝ),
      ∀ ⦃x : Point n⦄, x ∈ Metric.closedBall xStar r →
        ‖F x - F xStar - oneSidedDirectionalDeriv F xStar (x - xStar)‖ ≤
          C * Real.rpow ‖x - xStar‖ (1 + p) := by
  rcases fixedRayDirectionalRemainderBoundOnSegment F xStar p h_order with
    ⟨rDir, hrDir, C, hC, hRay⟩
  rcases locallyLipschitzAt_iff.mp h_order.toSemismoothAt.toLocallyLipschitzAt with
    ⟨rLip, hrLip, K, hLip⟩
  let r : ℝ := min rDir (rLip / 2)
  refine ⟨r, lt_min hrDir (half_pos hrLip), C, hC, ?_⟩
  intro x hx
  by_cases hxEq : x = xStar
  · -- The base-point defect vanishes exactly.
    subst hxEq
    have hZeroDir : oneSidedDirectionalDeriv F x (0 : Point n) = 0 := by
      have hConst :
          HasOneSidedDirectionalDerivAt F (0 : Point n) x (0 : Point n) := by
        rw [HasOneSidedDirectionalDerivAt]
        simpa using
          (hasDerivWithinAt_const (x := (0 : ℝ)) (c := F x) (s := Set.Ici (0 : ℝ)))
      exact hConst.oneSidedDirectionalDeriv_eq
    have hp1_ne : 1 + p ≠ 0 := by
      linarith [h_order.zero_lt_order]
    simp [hZeroDir, hp1_ne]
  · let h : Point n := x - xStar
    let t : ℝ := ‖h‖
    let u : Point n := (‖h‖)⁻¹ • h
    have hh_ne : h ≠ 0 := by
      dsimp [h]
      exact sub_ne_zero.mpr hxEq
    have ht_pos : 0 < t := by
      dsimp [t, h]
      exact norm_pos_iff.mpr hh_ne
    have ht_le : t ≤ r := by
      dsimp [t, h]
      simpa [Metric.mem_closedBall, dist_eq_norm] using hx
    have ht_le_dir : t ≤ rDir := by
      exact le_trans ht_le (min_le_left _ _)
    have ht_lt_lip : t < rLip :=
      (ht_le.trans (min_le_right _ _)).trans_lt (half_lt_self hrLip)
    have hu_norm : ‖u‖ = 1 := by
      have huSphere : u ∈ Metric.sphere (0 : Point n) 1 := by
        simpa [u, h] using invNorm_smul_mem_sphere_zero_one hh_ne
      simpa [Metric.sphere, dist_eq_norm] using huSphere
    have hQuot :
        ‖semismoothDifferenceQuotient F xStar (u, t) -
            oneSidedDirectionalDeriv F xStar u‖ ≤
          C * Real.rpow t p := by
      have hmem (a : ℝ) (ha : a ∈ Set.Icc 0 t) :
          xStar + a • u ∈ interior (Metric.closedBall xStar rLip) := by
        apply interior_maximal Metric.ball_subset_closedBall Metric.isOpen_ball
        rw [Metric.mem_ball, dist_add_smul_eq_of_unit_of_nonneg xStar u hu_norm ha.1]
        exact ha.2.trans_lt ht_lt_lip
      have he := hLip.norm_sub_segment_le_of_generalizedJacobian
        (w := oneSidedDirectionalDeriv F xStar u) ht_pos
        (mul_nonneg hC.le (Real.rpow_nonneg ht_pos.le p)) hmem
        (fun a ha A hA => hRay hu_norm ha.1 ha.2 ht_le_dir hA)
      rw [semismoothDifferenceQuotient_apply, one_div,
        ← show t⁻¹ • (t • oneSidedDirectionalDeriv F xStar u) = oneSidedDirectionalDeriv F xStar u
            from inv_smul_smul₀ ht_pos.ne' _, ← smul_sub, norm_smul, Real.norm_eq_abs,
        abs_inv, abs_of_pos ht_pos, inv_mul_le_iff₀ ht_pos]
      exact he
    have hDirAtU :
        HasOneSidedDirectionalDerivAt F
          (oneSidedDirectionalDeriv F xStar u) xStar u :=
      h_order.hasOneSidedDirectionalDerivAt u
    have hSecantEq :
        F x - F xStar - oneSidedDirectionalDeriv F xStar (x - xStar) =
          t •
            (semismoothDifferenceQuotient F xStar (u, t) -
              oneSidedDirectionalDeriv F xStar u) := by
      -- Normalize the secant defect by factoring out the step length `t = ‖x - xStar‖`.
      have hxRepr : xStar + h = x := by
        dsimp [h]
        abel
      simpa [h, t, u, hxRepr] using
        secantDefect_eq_norm_smul_differenceQuotient
          (F := F) (xStar := xStar) (h := h) hh_ne hDirAtU
    have htPow :
        Real.rpow t (1 + p) = t * Real.rpow t p := by
      -- Split off the one explicit factor of `t` that comes from the normalized secant identity.
      calc
        Real.rpow t (1 + p) = Real.rpow t (p + 1) := by ring_nf
        _ = Real.rpow t p * Real.rpow t 1 := by
              exact Real.rpow_add ht_pos p 1
        _ = t * Real.rpow t p := by
              simpa [Real.rpow_one, mul_comm, mul_left_comm, mul_assoc]
    calc
      ‖F x - F xStar - oneSidedDirectionalDeriv F xStar (x - xStar)‖
          = ‖t •
              (semismoothDifferenceQuotient F xStar (u, t) -
                oneSidedDirectionalDeriv F xStar u)‖ := by
              rw [hSecantEq]
      _ = t * ‖semismoothDifferenceQuotient F xStar (u, t) -
            oneSidedDirectionalDeriv F xStar u‖ := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos]
      _ ≤ t * (C * Real.rpow t p) := by
            gcongr
      _ = C * Real.rpow t (1 + p) := by
            rw [htPow]
            ring
      _ = C * Real.rpow ‖x - xStar‖ (1 + p) := by
            simp [t, h]

/-- Helper for Chapter14 Theorem 14.8.3: under the existing `OrderSemismoothAt F xStar p`
owner, the rate clause is the existence of a uniform closed-ball one-step estimate of order
`1 + p` for admissible semismooth Newton steps. -/
lemma orderSemismoothNewtonStepEstimateOnClosedBall
    (F : Point n → Point n) (xStar : Point n) (p : ℝ)
    (h_assumptions : HasSemismoothNewtonLocalConvergenceAssumptions F xStar)
    (h_order : OrderSemismoothAt F xStar p) :
    ∃ r > 0, ∃ C ∈ Set.Ioi (0 : ℝ),
      (∀ ⦃x : Point n⦄, x ∈ Metric.closedBall xStar r → ((∂ F) x).Nonempty) ∧
      (∀ ⦃x : Point n⦄, x ∈ Metric.closedBall xStar r →
        ∀ ⦃V : JacobianMap n⦄, V ∈ (∂ F) x → V.IsInvertible) ∧
      (∀ ⦃x : Point n⦄, (hx : x ∈ Metric.closedBall xStar r) →
        ∀ ⦃V : JacobianMap n⦄, (hV : V ∈ (∂ F) x) →
          ∀ (hVInv : V.IsInvertible),
            ‖generalizedNewtonStep F x V hVInv - xStar‖ ≤
              C * Real.rpow ‖x - xStar‖ (1 + p)) := by
  -- First extract the three local ingredients used in the Newton-step defect decomposition.
  rcases existsInverseControlClosedBall F xStar h_assumptions with
    ⟨rInv, hrInv, β, hβ_nonneg, hInverseControl⟩
  rcases orderSemismoothRemainderBoundOnClosedBall F xStar p h_order with
    ⟨rRem, hrRem, CRem, hCRem, hRem⟩
  rcases orderSemismoothSecantEstimateOnClosedBall F xStar p h_order with
    ⟨rSec, hrSec, CSec, hCSec, hSec⟩
  let r : ℝ := min rInv (min rRem rSec)
  let C : ℝ := (β + 1) * (CRem + CSec)
  have hC : C ∈ Set.Ioi (0 : ℝ) := by
    -- The inverse control is only nonnegative, so absorb it into the strictly positive factor
    -- `β + 1`.
    dsimp [C]
    have hβ' : 0 < β + 1 := by linarith
    have hSum : 0 < CRem + CSec := add_pos hCRem hCSec
    exact mul_pos hβ' hSum
  refine ⟨r, lt_min hrInv (lt_min hrRem hrSec), C, hC, ?_, ?_, ?_⟩
  · intro x hx
    have hxInv : x ∈ Metric.closedBall xStar rInv := by
      exact Metric.closedBall_subset_closedBall (min_le_left _ _) hx
    exact (hInverseControl hxInv).1
  · intro x hx V hV
    have hxInv : x ∈ Metric.closedBall xStar rInv := by
      exact Metric.closedBall_subset_closedBall (min_le_left _ _) hx
    exact ((hInverseControl hxInv).2 hV).1
  · intro x hx V hV hVInv
    have hxInv : x ∈ Metric.closedBall xStar rInv := by
      exact Metric.closedBall_subset_closedBall (min_le_left _ _) hx
    have hxRem : x ∈ Metric.closedBall xStar rRem := by
      exact
        Metric.closedBall_subset_closedBall
          (le_trans (min_le_right _ _) (min_le_left _ _)) hx
    have hxSec : x ∈ Metric.closedBall xStar rSec := by
      exact
        Metric.closedBall_subset_closedBall
          (le_trans (min_le_right _ _) (min_le_right _ _)) hx
    have hInvBound : ‖V.inverse‖ ≤ β := ((hInverseControl hxInv).2 hV).2
    have hRemainder :
        ‖V (x - xStar) - oneSidedDirectionalDeriv F xStar (x - xStar)‖ ≤
          CRem * Real.rpow ‖x - xStar‖ (1 + p) :=
      hRem hxRem hV
    have hSecant :
        ‖F x - F xStar - oneSidedDirectionalDeriv F xStar (x - xStar)‖ ≤
          CSec * Real.rpow ‖x - xStar‖ (1 + p) :=
      hSec hxSec
    -- Rewrite the Newton step as the inverse applied to the combined secant-plus-remainder
    -- defect from the source proof.
    have hStepEq :
        generalizedNewtonStep F x V hVInv - xStar =
          V.inverse (V (x - xStar) - (F x - F xStar)) := by
      calc
        generalizedNewtonStep F x V hVInv - xStar
            = (x - xStar) - V.inverse (F x) := by
                simp [generalizedNewtonStep_eq, sub_eq_add_neg, add_assoc, add_left_comm,
                  add_comm]
        _ = V.inverse (V (x - xStar)) - V.inverse (F x) := by
              rw [hVInv.inverse_apply_self]
        _ = V.inverse (V (x - xStar) - F x) := by
              simp [map_sub]
        _ = V.inverse (V (x - xStar) - (F x - F xStar)) := by
              simp [h_assumptions.map_eq_zero]
    have hDefectEq :
        V (x - xStar) - (F x - F xStar) =
          (V (x - xStar) - oneSidedDirectionalDeriv F xStar (x - xStar)) -
            (F x - F xStar - oneSidedDirectionalDeriv F xStar (x - xStar)) := by
      abel
    have hDefectBound :
        ‖V (x - xStar) - (F x - F xStar)‖ ≤
          (CRem + CSec) * Real.rpow ‖x - xStar‖ (1 + p) := by
      calc
        ‖V (x - xStar) - (F x - F xStar)‖
            = ‖(V (x - xStar) - oneSidedDirectionalDeriv F xStar (x - xStar)) -
                (F x - F xStar - oneSidedDirectionalDeriv F xStar (x - xStar))‖ := by
                rw [hDefectEq]
        _ ≤ ‖V (x - xStar) - oneSidedDirectionalDeriv F xStar (x - xStar)‖ +
              ‖F x - F xStar - oneSidedDirectionalDeriv F xStar (x - xStar)‖ :=
              norm_sub_le _ _
        _ ≤ CRem * Real.rpow ‖x - xStar‖ (1 + p) +
              CSec * Real.rpow ‖x - xStar‖ (1 + p) :=
              add_le_add hRemainder hSecant
        _ = (CRem + CSec) * Real.rpow ‖x - xStar‖ (1 + p) := by ring
    have hScale :
        β * ((CRem + CSec) * Real.rpow ‖x - xStar‖ (1 + p)) ≤
          C * Real.rpow ‖x - xStar‖ (1 + p) := by
      have hβ_le : β ≤ β + 1 := by linarith
      have hNonnegCore : 0 ≤ (CRem + CSec) * Real.rpow ‖x - xStar‖ (1 + p) := by
        refine mul_nonneg ?_ (Real.rpow_nonneg (norm_nonneg _) _)
        exact add_nonneg hCRem.le hCSec.le
      calc
        β * ((CRem + CSec) * Real.rpow ‖x - xStar‖ (1 + p)) ≤
            (β + 1) * ((CRem + CSec) * Real.rpow ‖x - xStar‖ (1 + p)) :=
          mul_le_mul_of_nonneg_right hβ_le hNonnegCore
        _ = C * Real.rpow ‖x - xStar‖ (1 + p) := by
          dsimp [C]
          ring
    calc
      ‖generalizedNewtonStep F x V hVInv - xStar‖
          = ‖V.inverse (V (x - xStar) - (F x - F xStar))‖ := by
              rw [hStepEq]
      _ ≤ ‖V.inverse‖ * ‖V (x - xStar) - (F x - F xStar)‖ :=
        ContinuousLinearMap.le_opNorm _ _
      _ ≤ β * ‖V (x - xStar) - (F x - F xStar)‖ :=
        mul_le_mul_of_nonneg_right hInvBound (norm_nonneg _)
      _ ≤ β * ((CRem + CSec) * Real.rpow ‖x - xStar‖ (1 + p)) :=
        mul_le_mul_of_nonneg_left hDefectBound hβ_nonneg
      _ ≤ C * Real.rpow ‖x - xStar‖ (1 + p) :=
        hScale

end Chapter14Theorem1483
