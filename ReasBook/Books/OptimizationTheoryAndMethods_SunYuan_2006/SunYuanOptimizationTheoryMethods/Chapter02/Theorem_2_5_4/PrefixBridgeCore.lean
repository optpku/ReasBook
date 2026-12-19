/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter02.Theorem_2_5_4.GoldsteinRayCore
import SunYuanOptimizationTheoryMethods.Chapter02.Theorem_2_5_4.SecantSlopeCore

open Filter Convex

section Theorem254

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {f : E → ℝ}
variable {g : E → E}

/-- Helper for Chapter02 Theorem 2.5.4: every scalar time strictly below the supremum of a
downward-closed good-prefix family already belongs to one previously verified prefix. -/
lemma goodPrefixMemOfLtCsSup
    (x0 : E)
    (ray : ℝ → E)
    (Good : ℝ → Prop)
    (hGood_nonempty : ∃ β : ℝ, Good β)
    (hGood_prefix :
      ∀ ⦃β s : ℝ⦄, Good β → s ∈ Set.Icc (0 : ℝ) β → ray s ∈ initialSublevelSet f x0)
    {s : ℝ}
    (hs_nonneg : 0 ≤ s)
    (hs_lt : s < sSup {β : ℝ | Good β}) :
    ray s ∈ initialSublevelSet f x0 := by
  let S : Set ℝ := {β : ℝ | Good β}
  have hS_nonempty : S.Nonempty := by
    rcases hGood_nonempty with ⟨β, hβ⟩
    exact ⟨β, by simpa [S] using hβ⟩
  rcases exists_lt_of_lt_csSup hS_nonempty (by simpa [S] using hs_lt) with ⟨β, hβS, hsβ⟩
  -- Pick a previously verified good prefix extending past `s` and read off membership there.
  exact hGood_prefix (by simpa [S] using hβS) ⟨hs_nonneg, hsβ.le⟩

/-- Helper for Chapter02 Theorem 2.5.4: once a good-prefix family admits a bridge radius wide
enough to cross the remaining scalar gap to `a`, the `sSup` barrier is impossible. -/
lemma goodPrefixSup_contradictsBridgeRadius
    {x0 : E}
    (ray : ℝ → E)
    (Good : ℝ → Prop)
    {β τ a δbridge : ℝ}
    (hS_nonempty : ({γ : ℝ | Good γ} : Set ℝ).Nonempty)
    (hS_bdd : BddAbove {γ : ℝ | Good γ})
    (hτ_eq : τ = sSup {γ : ℝ | Good γ})
    (hGood_bounds : ∀ ⦃γ : ℝ⦄, Good γ → γ ∈ Set.Icc (0 : ℝ) β)
    (hGood_prefix :
      ∀ ⦃γ s : ℝ⦄, Good γ → s ∈ Set.Icc (0 : ℝ) γ → ray s ∈ initialSublevelSet f x0)
    (hmkGood :
      ∀ {γ : ℝ},
        γ ∈ Set.Icc (0 : ℝ) β →
        (∀ s ∈ Set.Icc (0 : ℝ) γ, ray s ∈ initialSublevelSet f x0) →
        Good γ)
    (hbridge :
      ∀ ⦃γ s : ℝ⦄, Good γ →
        s ∈ Set.Ioc γ (min β (γ + δbridge)) →
        ray s ∈ initialSublevelSet f x0)
    (ha : a ∈ Set.Icc (0 : ℝ) β)
    (hgap : τ < a)
    (hgap_bridge : a - δbridge / 2 < τ) :
    False := by
  let S : Set ℝ := {γ : ℝ | Good γ}
  have hδbridge_pos : 0 < δbridge := by
    linarith
  obtain ⟨γ, hγS, hclose⟩ :=
    exists_lt_of_lt_csSup hS_nonempty (by simpa [S, hτ_eq] using hgap_bridge)
  have hγ : Good γ := by
    simpa [S] using hγS
  have hγ_leτ : γ ≤ τ := by
    rw [hτ_eq]
    exact le_csSup hS_bdd (by simpa [S] using hγ)
  have ha_lt_bridge : a < γ + δbridge := by
    linarith
  have ha_good : Good a := by
    refine hmkGood ha ?_
    intro s hs
    by_cases hs_le_γ : s ≤ γ
    · -- The old good prefix already covers the left part up to `γ`.
      exact hGood_prefix hγ ⟨hs.1, hs_le_γ⟩
    · -- The prescribed bridge radius covers the remaining interval from `γ` up to `a`.
      have hs_gt_γ : γ < s := lt_of_not_ge hs_le_γ
      have hs_bridge : s ∈ Set.Ioc γ (min β (γ + δbridge)) := by
        refine ⟨hs_gt_γ, ?_⟩
        exact le_min (le_trans hs.2 ha.2) (le_of_lt (lt_of_le_of_lt hs.2 ha_lt_bridge))
      exact hbridge hγ hs_bridge
  have ha_leτ : a ≤ τ := by
    rw [hτ_eq]
    exact le_csSup hS_bdd (by simpa [S] using ha_good)
  exact (not_lt_of_ge ha_leτ hgap).elim

/-- Helper for Chapter02 Theorem 2.5.4: once a verified prefix and a verified bridge interval
reach a capped endpoint, that endpoint becomes a new good prefix. -/
lemma goodPrefixExtendToCap
    {x0 : E}
    (ray : ℝ → E)
    (Good : ℝ → Prop)
    {β γ b : ℝ}
    (hGood_prefix :
      ∀ ⦃γ s : ℝ⦄, Good γ → s ∈ Set.Icc (0 : ℝ) γ → ray s ∈ initialSublevelSet f x0)
    (hmkGood :
      ∀ {γ : ℝ},
        γ ∈ Set.Icc (0 : ℝ) β →
        (∀ s ∈ Set.Icc (0 : ℝ) γ, ray s ∈ initialSublevelSet f x0) →
        Good γ)
    (hγ : Good γ)
    (hb : b ∈ Set.Icc (0 : ℝ) β)
    (hγ_le_b : γ ≤ b)
    (hbridge :
      ∀ s ∈ Set.Ioc γ b, ray s ∈ initialSublevelSet f x0) :
    Good b := by
  -- Assemble the old prefix on `[0, γ]` with the new bridge interval `(γ, b]`.
  refine hmkGood hb ?_
  intro s hs
  by_cases hs_le_γ : s ≤ γ
  · exact hGood_prefix hγ ⟨hs.1, hs_le_γ⟩
  · have hs_gt_γ : γ < s := lt_of_not_ge hs_le_γ
    exact hbridge s ⟨hs_gt_γ, hs.2⟩

/-- Helper for Chapter02 Theorem 2.5.4: a fixed local bridge radius below the strict suffix
start contradicts maximality of the good-prefix `sSup`. -/
lemma goodPrefixSup_contradictsLocalBridge
    {x0 : E}
    (ray : ℝ → E)
    (Good : ℝ → Prop)
    {β τ a δloc : ℝ}
    (hS_nonempty : ({γ : ℝ | Good γ} : Set ℝ).Nonempty)
    (hS_bdd : BddAbove {γ : ℝ | Good γ})
    (hτ_eq : τ = sSup {γ : ℝ | Good γ})
    (hGood_bounds : ∀ ⦃γ : ℝ⦄, Good γ → γ ∈ Set.Icc (0 : ℝ) β)
    (hGood_prefix :
      ∀ ⦃γ s : ℝ⦄, Good γ → s ∈ Set.Icc (0 : ℝ) γ → ray s ∈ initialSublevelSet f x0)
    (hmkGood :
      ∀ {γ : ℝ},
        γ ∈ Set.Icc (0 : ℝ) β →
        (∀ s ∈ Set.Icc (0 : ℝ) γ, ray s ∈ initialSublevelSet f x0) →
        Good γ)
    (hbridge :
      ∀ ⦃γ s : ℝ⦄, Good γ → γ < a →
        s ∈ Set.Ioc γ (min a (γ + δloc)) →
        ray s ∈ initialSublevelSet f x0)
    (hδloc_pos : 0 < δloc)
    (ha : a ∈ Set.Icc (0 : ℝ) β)
    (hgap : τ < a) :
    False := by
  let S : Set ℝ := {γ : ℝ | Good γ}
  have hhalf_pos : 0 < δloc / 2 := by positivity
  have hbelow_sup : τ - δloc / 2 < sSup S := by
    rw [← hτ_eq]
    exact sub_lt_self τ hhalf_pos
  obtain ⟨γ, hγS, _hγ_close⟩ :=
    exists_lt_of_lt_csSup hS_nonempty (by simpa [S] using hbelow_sup)
  have hγ : Good γ := by
    simpa [S] using hγS
  have hγ_leτ : γ ≤ τ := by
    rw [hτ_eq]
    exact le_csSup hS_bdd (by simpa [S] using hγ)
  have hγ_lt_a : γ < a := lt_of_le_of_lt hγ_leτ hgap
  let b : ℝ := min a (γ + δloc / 2)
  have hb : b ∈ Set.Icc (0 : ℝ) β := by
    refine ⟨?_, ?_⟩
    · have hγ_nonneg : 0 ≤ γ := (hGood_bounds hγ).1
      have hγ_half_nonneg : 0 ≤ γ + δloc / 2 := by linarith
      dsimp [b]
      exact le_min ha.1 hγ_half_nonneg
    · exact le_trans (min_le_left _ _) ha.2
  have hγ_le_b : γ ≤ b := by
    -- The chosen cap stays strictly to the right of `γ`.
    dsimp [b]
    refine le_min ?_ ?_
    · exact le_trans hγ_leτ hgap.le
    · linarith
  have hτ_lt_b : τ < b := by
    -- Choosing `γ` within `δloc / 2` of `τ` lets the local bridge step past `τ`.
    dsimp [b]
    refine lt_min hgap ?_
    linarith
  have hb_le_bridge :
      b ≤ min a (γ + δloc) := by
    dsimp [b]
    apply min_le_min
    · rfl
    · linarith
  have hb_good : Good b := by
    -- Extend the old prefix at `γ` across the local bridge interval up to `b`.
    refine goodPrefixExtendToCap ray Good hGood_prefix hmkGood hγ hb hγ_le_b ?_
    intro s hs
    have hs_bridge : s ∈ Set.Ioc γ (min a (γ + δloc)) := by
      exact ⟨hs.1, le_trans hs.2 hb_le_bridge⟩
    exact hbridge hγ hγ_lt_a hs_bridge
  have hb_leτ : b ≤ τ := by
    rw [hτ_eq]
    exact le_csSup hS_bdd (by simpa [S] using hb_good)
  exact (not_lt_of_ge hb_leτ hτ_lt_b).elim

/-- Helper for Chapter02 Theorem 2.5.4: once the shifted good-prefix family reaches a strict-left
seed `β`, a fixed bridge on `(β, min c (β + δloc / 2)]` contradicts maximality of the shifted
`sSup`. -/
lemma shiftedGoodPrefixExtendPastSup
    {x0 : E}
    (ray : ℝ → E)
    (Good : ℝ → Prop)
    {c τ β δloc : ℝ}
    (hS_bdd : BddAbove {ρ : ℝ | Good ρ})
    (hτ_eq : τ = sSup {ρ : ℝ | Good ρ})
    (hGood_prefix :
      ∀ ⦃ρ s : ℝ⦄, Good ρ → s ∈ Set.Icc (0 : ℝ) ρ → ray s ∈ initialSublevelSet f x0)
    (hmkGood :
      ∀ {ρ : ℝ},
        ρ ∈ Set.Icc (0 : ℝ) c →
        (∀ s ∈ Set.Icc (0 : ℝ) ρ, ray s ∈ initialSublevelSet f x0) →
        Good ρ)
    (hβ_good : Good β)
    (hb : min c (β + δloc / 2) ∈ Set.Icc (0 : ℝ) c)
    (hβ_le_b : β ≤ min c (β + δloc / 2))
    (hbridge :
      ∀ s ∈ Set.Ioc β (min c (β + δloc / 2)), ray s ∈ initialSublevelSet f x0)
    (hτ_lt_b : τ < min c (β + δloc / 2)) :
    False := by
  have hb_good : Good (min c (β + δloc / 2)) := by
    -- Extend the shifted prefix from `β` across the fixed bridge and turn it into a new good cap.
    exact goodPrefixExtendToCap ray Good hGood_prefix hmkGood hβ_good hb hβ_le_b hbridge
  have hb_le_τ : min c (β + δloc / 2) ≤ τ := by
    rw [hτ_eq]
    exact le_csSup hS_bdd (by simpa using hb_good)
  exact (not_lt_of_ge hb_le_τ hτ_lt_b).elim

/-- Helper for Chapter02 Theorem 2.5.4: once a normalized ray point is already in the initial
sublevel set and the scalar derivative there is negative, the ray stays in that sublevel set on
a short right interval. -/
lemma normalizedRayExtendPastOfEndpointDerivNeg
    {x x0 u : E}
    {τ αbar : ℝ}
    (hτ_lt : τ < αbar)
    (hy : x + τ • u ∈ initialSublevelSet f x0)
    (hderiv : deriv (LineSearch.profile f x u) τ < 0) :
    ∃ η > 0, ∀ s ∈ Set.Ioc τ (min αbar (τ + η)),
      x + s • u ∈ initialSublevelSet f x0 := by
  let φ : ℝ → ℝ := LineSearch.profile f x u
  let h : ℝ → ℝ := fun s ↦ φ s - φ τ
  have hsign := by
    -- Apply the one-dimensional derivative test to the shifted scalar profile.
    have hhderiv : deriv h τ < 0 := by
      simpa [h, φ] using hderiv
    have hhzero : h τ = 0 := by
      simp [h]
    exact eventually_nhdsWithin_sign_eq_of_deriv_neg
      hhderiv
      hhzero
  have hgt_eventually :
      {s : ℝ | s ≤ αbar ∧ h s < 0} ∈ nhdsWithin τ (Set.Ioi τ) := by
    have hsign_gt :
        {s : ℝ | h s < 0} ∈ nhdsWithin τ (Set.Ioi τ) := by
      filter_upwards [hsign.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with s hs hτs
      have hsign_tau_sub : SignType.sign (τ - s) = -1 := by
        exact sign_eq_neg_one_iff.mpr (sub_neg.mpr (show τ < s from hτs))
      have hsign_h : SignType.sign (h s) = -1 := by
        rw [hsign_tau_sub] at hs
        exact hs
      exact sign_eq_neg_one_iff.mp hsign_h
    have hle_eventually :
        {s : ℝ | s ≤ αbar} ∈ nhdsWithin τ (Set.Ioi τ) := by
      exact mem_of_superset (Ioc_mem_nhdsGT hτ_lt) fun s hs ↦ hs.2
    exact inter_mem hle_eventually hsign_gt
  rcases (mem_nhdsGT_iff_exists_Ioc_subset.mp (by simpa using hgt_eventually)) with
    ⟨u', hu'_gt, hu'_subset⟩
  have hmin_gt : τ < min αbar u' := lt_min hτ_lt hu'_gt
  refine ⟨min αbar u' - τ, sub_pos.mpr hmin_gt, ?_⟩
  intro s hs
  have hs_bound : s ≤ min αbar u' := by
    have hsum : τ + (min αbar u' - τ) = min αbar u' := by ring_nf
    have hendpoint : min αbar (τ + (min αbar u' - τ)) = min αbar u' := by
      rw [hsum, min_eq_right (min_le_left _ _)]
    simpa [hendpoint] using hs.2
  have hs' : s ∈ Set.Ioc τ u' := ⟨hs.1, le_trans hs_bound (min_le_right _ _)⟩
  have hhs : h s < 0 := (hu'_subset hs').2
  have hphi_le : φ s ≤ f x0 := by
    have hphi_tau : φ τ ≤ f x0 := by
      simpa [φ, LineSearch.profile_apply] using mem_initialSublevelSet.mp hy
    have hphi_lt : φ s < φ τ := by
      simpa [h] using hhs
    exact le_trans (le_of_lt hphi_lt) hphi_tau
  -- Convert the negative shifted-value witness back to the ray-point sublevel inequality.
  simpa [φ, LineSearch.profile_apply] using hphi_le

/-- Helper for Chapter02 Theorem 2.5.4: every already-good interior point on a normalized
Goldstein ray extends to a short right interval inside the initial sublevel set. -/
lemma goldsteinGoodPointExtendsRight
    (A : InexactLineSearchMethod f g)
    (μ αbar ε : ℝ)
    (hε : A.ε = 0)
    (hRule : InexactLineSearchMethod.FixedAcceptanceRule A)
    (h_hasGradient :
      ∀ y ∈ initialSublevelSet f A.x0, HasGradientVectorAt f (g y) y)
    (hμ : 0 < μ)
    (h_angle :
      ∀ k : ℕ, g (A k) ≠ 0 →
        InnerProductGeometry.angle (A.d k) (-(g (A k))) ≤ Real.pi / 2 - μ)
    (hgrad_ne : ∀ k : ℕ, g (A k) ≠ 0)
    (hεpos : 0 < ε)
    (hαbar_spec :
      ∀ ⦃y z : E⦄,
        y ∈ initialSublevelSet f A.x0 →
        z ∈ initialSublevelSet f A.x0 →
        dist y z ≤ αbar →
        ‖g y - g z‖ ≤ (ε * Real.sin μ) / 2)
    {k : ℕ}
    (hkε : ε ≤ ‖g (A k)‖)
    {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) αbar)
    (hy : A k + t • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0)
    (ht_lt : t < αbar) :
    ∃ η > 0, ∀ s ∈ Set.Ioc t (min αbar (t + η)),
      A k + s • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0 := by
  have hmu_le_pi_div_two : μ ≤ Real.pi / 2 := by
    have hang_nonneg : 0 ≤ InnerProductGeometry.angle (A.d 0) (-(g (A 0))) :=
      InnerProductGeometry.angle_nonneg _ _
    have hang_le : InnerProductGeometry.angle (A.d 0) (-(g (A 0))) ≤ Real.pi / 2 - μ :=
      h_angle 0 (hgrad_ne 0)
    linarith
  have hmu_lt_pi : μ < Real.pi := by
    linarith [Real.pi_pos, hmu_le_pi_div_two]
  have hsin_pos : 0 < Real.sin μ :=
    Real.sin_pos_of_pos_of_lt_pi hμ hmu_lt_pi
  have hderiv_le :
      deriv (LineSearch.profile f (A k) ((‖A.d k‖)⁻¹ • A.d k)) t ≤
        -((ε * Real.sin μ) / 2) :=
    goldsteinNormalizedRayDerivLeNegHalfGap
      A μ αbar ε hε hRule h_hasGradient hμ h_angle hgrad_ne hαbar_spec hkε ht hy
  have hhalf_pos : 0 < (ε * Real.sin μ) / 2 := by
    positivity
  have hderiv_neg :
      deriv (LineSearch.profile f (A k) ((‖A.d k‖)⁻¹ • A.d k)) t < 0 := by
    linarith
  -- The derivative half-gap converts the current good point into a short right extension.
  simpa using
    (normalizedRayExtendPastOfEndpointDerivNeg ht_lt hy hderiv_neg)

/-- Helper for Chapter02 Theorem 2.5.4: shifting the normalized Goldstein ray to a verified
point preserves the same derivative half-gap at the new base point. -/
lemma shiftedNormalizedRayDerivLeNegHalfGap
    (A : InexactLineSearchMethod f g)
    (μ αbar ε : ℝ)
    (hε : A.ε = 0)
    (hRule : InexactLineSearchMethod.FixedAcceptanceRule A)
    (h_hasGradient :
      ∀ y ∈ initialSublevelSet f A.x0, HasGradientVectorAt f (g y) y)
    (hμ : 0 < μ)
    (h_angle :
      ∀ k : ℕ, g (A k) ≠ 0 →
        InnerProductGeometry.angle (A.d k) (-(g (A k))) ≤ Real.pi / 2 - μ)
    (hgrad_ne : ∀ k : ℕ, g (A k) ≠ 0)
    (hαbar_spec :
      ∀ ⦃y z : E⦄,
        y ∈ initialSublevelSet f A.x0 →
        z ∈ initialSublevelSet f A.x0 →
        dist y z ≤ αbar →
        ‖g y - g z‖ ≤ (ε * Real.sin μ) / 2)
    {k : ℕ}
    (hkε : ε ≤ ‖g (A k)‖)
    {γ : ℝ}
    (hγ : γ ∈ Set.Icc (0 : ℝ) αbar)
    (hy : A k + γ • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0) :
    deriv
        (LineSearch.profile
          f
          (A k + γ • ((‖A.d k‖)⁻¹ • A.d k))
          ((‖A.d k‖)⁻¹ • A.d k))
        0 ≤
      -((ε * Real.sin μ) / 2) := by
  let u : E := (‖A.d k‖)⁻¹ • A.d k
  let y : E := A k + γ • u
  have hGradAt : HasGradientVectorAt f (g y) y := h_hasGradient y hy
  have hshift :
      deriv (LineSearch.profile f y u) 0 = inner ℝ (g y) u := by
    -- Differentiate the shifted ray directly at its new base point.
    simpa [zero_smul] using
      (HasGradientVectorAt.deriv_lineSearchObjective_apply
        (x := y) (d := u) (g0 := g y) (t := 0)
        (by simpa [zero_smul] using hGradAt))
  have horig :
      deriv (LineSearch.profile f (A k) u) γ = inner ℝ (g y) u := by
    -- The original normalized ray has the same tangent vector at the shifted point.
    simpa [y] using
      (HasGradientVectorAt.deriv_lineSearchObjective_apply
        (x := A k) (d := u) (g0 := g y) (t := γ) hGradAt)
  have hbase :
      deriv (LineSearch.profile f (A k) u) γ ≤ -((ε * Real.sin μ) / 2) :=
    goldsteinNormalizedRayDerivLeNegHalfGap
      A μ αbar ε hε hRule h_hasGradient hμ h_angle hgrad_ne hαbar_spec hkε hγ hy
  -- Both line-search objectives differentiate to the same gradient pairing at the shifted point.
  calc
    deriv (LineSearch.profile f y u) 0 = inner ℝ (g y) u := hshift
    _ = deriv (LineSearch.profile f (A k) u) γ := horig.symm
    _ ≤ -((ε * Real.sin μ) / 2) := hbase

/-- Helper for Chapter02 Theorem 2.5.4: a verified normalized Goldstein ray point extends to the
right up to any smaller cap before `αbar`. -/
lemma goldsteinGoodPointExtendsRightBeforeCap
    (A : InexactLineSearchMethod f g)
    (μ αbar ε : ℝ)
    (hε : A.ε = 0)
    (hRule : InexactLineSearchMethod.FixedAcceptanceRule A)
    (h_hasGradient :
      ∀ y ∈ initialSublevelSet f A.x0, HasGradientVectorAt f (g y) y)
    (hμ : 0 < μ)
    (h_angle :
      ∀ k : ℕ, g (A k) ≠ 0 →
        InnerProductGeometry.angle (A.d k) (-(g (A k))) ≤ Real.pi / 2 - μ)
    (hgrad_ne : ∀ k : ℕ, g (A k) ≠ 0)
    (hεpos : 0 < ε)
    (hαbar_spec :
      ∀ ⦃y z : E⦄,
        y ∈ initialSublevelSet f A.x0 →
        z ∈ initialSublevelSet f A.x0 →
        dist y z ≤ αbar →
        ‖g y - g z‖ ≤ (ε * Real.sin μ) / 2)
    {k : ℕ}
    (hkε : ε ≤ ‖g (A k)‖)
    {γ a : ℝ}
    (hγ : γ ∈ Set.Icc (0 : ℝ) αbar)
    (hy : A k + γ • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0)
    (hγ_lt_a : γ < a)
    (ha_le : a ≤ αbar) :
    ∃ η > 0, ∀ s ∈ Set.Ioc γ (min a (γ + η)),
      A k + s • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0 := by
  obtain ⟨η, hη_pos, hη_extend⟩ :=
    goldsteinGoodPointExtendsRight
      A μ αbar ε hε hRule h_hasGradient hμ h_angle hgrad_ne hεpos hαbar_spec
      hkε hγ hy (lt_of_lt_of_le hγ_lt_a ha_le)
  refine ⟨η, hη_pos, ?_⟩
  intro s hs
  have hs_le_a : s ≤ a := le_trans hs.2 (min_le_left _ _)
  have hs_le_shift : s ≤ γ + η := le_trans hs.2 (min_le_right _ _)
  have hs_full : s ∈ Set.Ioc γ (min αbar (γ + η)) := by
    refine ⟨hs.1, le_min ?_ hs_le_shift⟩
    exact le_trans hs_le_a ha_le
  -- Restrict the existing right-extension witness from `αbar` down to the requested cap `a`.
  exact hη_extend s hs_full

/-- Helper for Chapter02 Theorem 2.5.4: on any normalized Goldstein ray interval already known
to stay inside the initial sublevel set, the scalar ray profile is strictly decreasing. -/
lemma normalizedRayStrictAntiOnGoodInterval
    (A : InexactLineSearchMethod f g)
    (μ αbar ε : ℝ)
    (hε : A.ε = 0)
    (hRule : InexactLineSearchMethod.FixedAcceptanceRule A)
    (h_hasGradient :
      ∀ y ∈ initialSublevelSet f A.x0, HasGradientVectorAt f (g y) y)
    (hμ : 0 < μ)
    (h_angle :
      ∀ k : ℕ, g (A k) ≠ 0 →
        InnerProductGeometry.angle (A.d k) (-(g (A k))) ≤ Real.pi / 2 - μ)
    (hgrad_ne : ∀ k : ℕ, g (A k) ≠ 0)
    (hεpos : 0 < ε)
    (hαbar_spec :
      ∀ ⦃y z : E⦄,
        y ∈ initialSublevelSet f A.x0 →
        z ∈ initialSublevelSet f A.x0 →
        dist y z ≤ αbar →
        ‖g y - g z‖ ≤ (ε * Real.sin μ) / 2)
    {k : ℕ}
    (hkε : ε ≤ ‖g (A k)‖)
    {γ b : ℝ}
    (hγ_nonneg : 0 ≤ γ)
    (hγb : γ < b)
    (hb_le : b ≤ αbar)
    (hgood :
      ∀ s ∈ Set.Icc γ b,
        A k + s • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0) :
    StrictAntiOn (fun s : ℝ ↦ f (A k + s • ((‖A.d k‖)⁻¹ • A.d k))) (Set.Icc γ b) := by
  -- Route correction: the remaining closure argument only needs scalar monotonicity on intervals
  -- that are already known good; this avoids asking one local extension witness to span a gap.
  refine strictAntiOn_of_deriv_neg (convex_Icc γ b) ?_ ?_
  · intro t ht
    -- Every point on the verified interval carries the ambient gradient witness, so the scalar
    -- ray profile is continuous there.
    have hGradAt :
        HasGradientVectorAt f (g (A k + t • ((‖A.d k‖)⁻¹ • A.d k)))
          (A k + t • ((‖A.d k‖)⁻¹ • A.d k)) :=
      h_hasGradient _ (hgood t ht)
    have hRayDiff :
        DifferentiableAt ℝ
          (fun s : ℝ ↦ A k + s • ((‖A.d k‖)⁻¹ • A.d k)) t := by
      exact
        (((hasDerivAt_id' t).smul_const ((‖A.d k‖)⁻¹ • A.d k)).const_add (A k)).differentiableAt
    have hCompDiff :
        DifferentiableAt ℝ
          (fun s : ℝ ↦ f (A k + s • ((‖A.d k‖)⁻¹ • A.d k))) t := by
      exact hGradAt.hasFDerivAt.differentiableAt.comp t hRayDiff
    exact hCompDiff.continuousAt.continuousWithinAt
  · intro t ht
    -- Inside the good interval, the derivative half-gap is uniformly negative.
    rw [interior_Icc] at ht
    have htIccγb : t ∈ Set.Icc γ b := ⟨ht.1.le, ht.2.le⟩
    have htIcc0αbar : t ∈ Set.Icc (0 : ℝ) αbar := by
      exact ⟨le_trans hγ_nonneg ht.1.le, le_trans ht.2.le hb_le⟩
    have hderiv_le :
        deriv (LineSearch.profile f (A k) ((‖A.d k‖)⁻¹ • A.d k)) t ≤
          -((ε * Real.sin μ) / 2) :=
      goldsteinNormalizedRayDerivLeNegHalfGap
        A μ αbar ε hε hRule h_hasGradient hμ h_angle hgrad_ne hαbar_spec
        hkε htIcc0αbar (hgood t htIccγb)
    have hmu_le_pi_div_two : μ ≤ Real.pi / 2 := by
      have hang_nonneg : 0 ≤ InnerProductGeometry.angle (A.d 0) (-(g (A 0))) :=
        InnerProductGeometry.angle_nonneg _ _
      have hang_le : InnerProductGeometry.angle (A.d 0) (-(g (A 0))) ≤ Real.pi / 2 - μ :=
        h_angle 0 (hgrad_ne 0)
      linarith
    have hmu_lt_pi : μ < Real.pi := by
      linarith [Real.pi_pos, hmu_le_pi_div_two]
    have hsin_pos : 0 < Real.sin μ :=
      Real.sin_pos_of_pos_of_lt_pi hμ hmu_lt_pi
    have hhalf_pos : 0 < (ε * Real.sin μ) / 2 := by
      positivity
    have hderiv_neg :
        deriv (LineSearch.profile f (A k) ((‖A.d k‖)⁻¹ • A.d k)) t < 0 := by
      linarith
    change deriv (LineSearch.profile f (A k) ((‖A.d k‖)⁻¹ • A.d k)) t < 0
    exact hderiv_neg

/-- Helper for Chapter02 Theorem 2.5.4: once a good interval starts at a point of the normalized
Goldstein ray, every strictly later point on that interval has objective value below the initial
objective level. -/
lemma normalizedRayValue_lt_initial_on_Ioc_goodInterval
    (A : InexactLineSearchMethod f g)
    (μ αbar ε : ℝ)
    (hε : A.ε = 0)
    (hRule : InexactLineSearchMethod.FixedAcceptanceRule A)
    (h_hasGradient :
      ∀ y ∈ initialSublevelSet f A.x0, HasGradientVectorAt f (g y) y)
    (hμ : 0 < μ)
    (h_angle :
      ∀ k : ℕ, g (A k) ≠ 0 →
        InnerProductGeometry.angle (A.d k) (-(g (A k))) ≤ Real.pi / 2 - μ)
    (hgrad_ne : ∀ k : ℕ, g (A k) ≠ 0)
    (hεpos : 0 < ε)
    (hαbar_spec :
      ∀ ⦃y z : E⦄,
        y ∈ initialSublevelSet f A.x0 →
        z ∈ initialSublevelSet f A.x0 →
        dist y z ≤ αbar →
        ‖g y - g z‖ ≤ (ε * Real.sin μ) / 2)
    {k : ℕ}
    (hkε : ε ≤ ‖g (A k)‖)
    {γ b : ℝ}
    (hγ_nonneg : 0 ≤ γ)
    (hγb : γ < b)
    (hb_le : b ≤ αbar)
    (hgood :
      ∀ s ∈ Set.Icc γ b,
        A k + s • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0) :
    ∀ s ∈ Set.Ioc γ b,
      f (A k + s • ((‖A.d k‖)⁻¹ • A.d k)) < f A.x0 := by
  let φ : ℝ → ℝ := fun s ↦ f (A k + s • ((‖A.d k‖)⁻¹ • A.d k))
  have hanti :
      StrictAntiOn φ (Set.Icc γ b) :=
    normalizedRayStrictAntiOnGoodInterval
      A μ αbar ε hε hRule h_hasGradient hμ h_angle hgrad_ne hεpos hαbar_spec
      hkε hγ_nonneg hγb hb_le hgood
  have hγ_mem :
      A k + γ • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0 :=
    hgood γ ⟨le_rfl, hγb.le⟩
  intro s hs
  -- The monotone ray profile turns the left endpoint sublevel inequality into strict slack at
  -- every strictly later scalar time.
  have hsIcc : s ∈ Set.Icc γ b := ⟨hs.1.le, hs.2⟩
  have hs_lt :
      φ s < φ γ :=
    hanti ⟨le_rfl, hγb.le⟩ hsIcc hs.1
  exact lt_of_lt_of_le hs_lt (mem_initialSublevelSet.mp hγ_mem)

/-- Helper for Chapter02 Theorem 2.5.4: once the whole normalized short ray is known to stay in
the initial sublevel set, any shorter accepted segment inherits the same membership. -/
lemma goldsteinAcceptedStepSegment_memInitialSublevelSet
    (A : InexactLineSearchMethod f g)
    {k : ℕ}
    {αbar : ℝ}
    (hshort :
      ∀ t ∈ Set.Icc (0 : ℝ) αbar,
        A k + t • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0)
    {β : ℝ}
    (hβ_le : β ≤ αbar) :
    ∀ s ∈ Set.Icc (0 : ℝ) β,
      A k + s • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0 := by
  intro s hs
  -- Restrict the verified short ray from `[0, αbar]` to the accepted segment `[0, β]`.
  exact hshort s ⟨hs.1, le_trans hs.2 hβ_le⟩

/-- Helper for Chapter02 Theorem 2.5.4: rewriting the accepted iterate update transfers the
known iterate membership to the concrete accepted endpoint on the normalized search ray. -/
lemma goldsteinAcceptedEndpoint_memInitialSublevelSet
    (A : InexactLineSearchMethod f g)
    {k : ℕ}
    {β : ℝ}
    (hmem : A (k + 1) ∈ initialSublevelSet f A.x0)
    (hstep_segment :
      A (k + 1) = A k + β • ((‖A.d k‖)⁻¹ • A.d k)) :
    A k + β • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0 := by
  -- The accepted endpoint is exactly the next iterate after rewriting the step update.
  simpa [hstep_segment] using hmem

/-- Helper for Chapter02 Theorem 2.5.4: once the accepted endpoint lies in
`initialSublevelSet f A.x0`, the scalar ray profile is continuous there. -/
lemma goldsteinAcceptedEndpointContinuousWithinAt
    (A : InexactLineSearchMethod f g)
    (h_hasGradient :
      ∀ y ∈ initialSublevelSet f A.x0, HasGradientVectorAt f (g y) y)
    {k : ℕ}
    {β : ℝ}
    (hendpoint :
      A k + β • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0) :
    ContinuousWithinAt
      (fun s : ℝ ↦ f (A k + s • ((‖A.d k‖)⁻¹ • A.d k)))
      (Set.Icc (0 : ℝ) β) β := by
  have hGradAt :
      HasGradientVectorAt f (g (A k + β • ((‖A.d k‖)⁻¹ • A.d k)))
        (A k + β • ((‖A.d k‖)⁻¹ • A.d k)) :=
    h_hasGradient _ hendpoint
  have hRayDiff :
      DifferentiableAt ℝ
        (fun s : ℝ ↦ A k + s • ((‖A.d k‖)⁻¹ • A.d k)) β := by
    -- The scalar affine ray is smooth at the accepted endpoint.
    exact
      (((hasDerivAt_id' β).smul_const ((‖A.d k‖)⁻¹ • A.d k)).const_add (A k)).differentiableAt
  have hCompDiff :
      DifferentiableAt ℝ
        (fun s : ℝ ↦ f (A k + s • ((‖A.d k‖)⁻¹ • A.d k))) β := by
    -- Compose the ambient differentiability witness with the scalar search ray.
    have hfdiff :
        DifferentiableAt ℝ f (A k + β • ((‖A.d k‖)⁻¹ • A.d k)) :=
      hGradAt.hasFDerivAt.differentiableAt
    exact hfdiff.comp β hRayDiff
  exact hCompDiff.continuousAt.continuousWithinAt

/-- Helper for Chapter02 Theorem 2.5.4: strict endpoint slack on the accepted segment and
continuity at that endpoint produce a left suffix where the scalar ray profile stays strictly
below the initial objective value. -/
lemma goldsteinAcceptedEndpointHasLeftStrictSuffix
    {x0 : E}
    (ray : ℝ → E)
    {β : ℝ}
    (hendpoint_lt : f (ray β) < f x0)
    (hcont : ContinuousWithinAt (fun s : ℝ ↦ f (ray s)) (Set.Icc (0 : ℝ) β) β) :
    ∃ δ > 0, ∀ s ∈ Set.Icc (max 0 (β - δ)) β, f (ray s) < f x0 := by
  let T : Set ℝ := Set.Iio (f x0)
  have hT_mem : T ∈ nhds (f (ray β)) := by
    -- The strict endpoint inequality places the endpoint value in an open scalar neighborhood.
    exact isOpen_Iio.mem_nhds hendpoint_lt
  have hpre :
      (fun s : ℝ ↦ f (ray s)) ⁻¹' T ∈ nhdsWithin β (Set.Icc (0 : ℝ) β) := by
    -- Pull the scalar neighborhood back along the continuous accepted-ray profile.
    exact hcont.preimage_mem_nhdsWithin hT_mem
  rcases Metric.mem_nhdsWithin_iff.mp hpre with ⟨ε, hε_pos, hε_subset⟩
  refine ⟨ε / 2, by positivity, ?_⟩
  intro s hs
  have hs_Icc : s ∈ Set.Icc (0 : ℝ) β := by
    exact ⟨le_trans (le_max_left _ _) hs.1, hs.2⟩
  have hs_ball : s ∈ Metric.ball β ε := by
    -- The halved suffix radius stays strictly inside the original metric neighborhood of `β`.
    rw [Metric.mem_ball, Real.dist_eq]
    have hs_nonpos : s - β ≤ 0 := sub_nonpos.mpr hs.2
    rw [abs_of_nonpos hs_nonpos]
    have hs_lower : β - ε / 2 ≤ s := by
      exact le_trans (le_max_right _ _) hs.1
    linarith
  have hs_memT : s ∈ (fun s : ℝ ↦ f (ray s)) ⁻¹' T := hε_subset ⟨hs_ball, hs_Icc⟩
  simpa [T] using hs_memT

/-- Helper for Chapter02 Theorem 2.5.4: the Goldstein upper inequality makes the accepted
endpoint lie strictly below the initial objective level once the current iterate is already in the
initial sublevel set. -/
lemma goldsteinAcceptedEndpoint_lt_initial
    (A : InexactLineSearchMethod f g)
    (ρ : ℝ)
    (hε : A.ε = 0)
    (hρ : GoldsteinParameters ρ)
    {k : ℕ}
    (hk : g (A k) ≠ 0)
    (hk_mem : A k ∈ initialSublevelSet f A.x0)
    (hα_pos : 0 < A.α k)
    (hUpper :
      f (A k + A.α k • A.d k) ≤
        f (A k) + ρ * A.α k * inner ℝ (g (A k)) (A.d k))
    {β : ℝ}
    (hstep_segment :
      A (k + 1) = A k + β • ((‖A.d k‖)⁻¹ • A.d k)) :
    f (A k + β • ((‖A.d k‖)⁻¹ • A.d k)) < f A.x0 := by
  have hcontinue : A.ε < ‖g (A k)‖ := by
    rw [hε]
    exact norm_pos_iff.mpr hk
  have hdesc : inner ℝ (g (A k)) (A.d k) < 0 :=
    A.descentDirection k hcontinue
  rcases goldsteinParameters_iff.mp hρ with ⟨hρ_pos, _⟩
  have hupdate : A (k + 1) = A k + A.α k • A.d k := by
    simpa [InexactLineSearchMethod.coe_apply] using A.update k hcontinue
  have hUpper_iter :
      f (A (k + 1)) ≤
        f (A k) + ρ * A.α k * inner ℝ (g (A k)) (A.d k) := by
    simpa [hupdate] using hUpper
  have hUpper_segment :
      f (A k + β • ((‖A.d k‖)⁻¹ • A.d k)) ≤
        f (A k) + ρ * A.α k * inner ℝ (g (A k)) (A.d k) := by
    simpa [hstep_segment] using hUpper_iter
  have hprod_neg :
      ρ * A.α k * inner ℝ (g (A k)) (A.d k) < 0 := by
    exact mul_neg_of_pos_of_neg (mul_pos hρ_pos hα_pos) hdesc
  have hbase_le : f (A k) ≤ f A.x0 := mem_initialSublevelSet.mp hk_mem
  -- The accepted endpoint is strictly lower than the current iterate, hence below `f A.x0`.
  exact lt_of_le_of_lt hUpper_segment <| by
    linarith

/-- Helper for Chapter02 Theorem 2.5.4: a good endpoint together with a short right extension
upgrades the verified normalized-ray prefix to a slightly larger good prefix. -/
lemma goldsteinGoodPrefix_extend
    (A : InexactLineSearchMethod f g)
    {k : ℕ}
    {αbar τ η : ℝ}
    (hτ_pos : 0 < τ)
    (hτ_lt : τ < αbar)
    (hη_pos : 0 < η)
    (hτ_mem :
      A k + τ • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0)
    (hleft :
      ∀ s ∈ Set.Icc (0 : ℝ) τ, s < τ →
        A k + s • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0)
    (hη_extend :
      ∀ s ∈ Set.Ioc τ (min αbar (τ + η)),
        A k + s • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0) :
    min αbar (τ + η / 2) ∈ Set.Icc (0 : ℝ) αbar ∧
      ∀ s ∈ Set.Icc (0 : ℝ) (min αbar (τ + η / 2)),
        A k + s • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0 := by
  have hβ_gt : τ < min αbar (τ + η / 2) := by
    -- The midpoint of the extension interval stays strictly to the right of `τ`.
    apply lt_min
    · exact hτ_lt
    · linarith
  have hβ_le : min αbar (τ + η / 2) ≤ αbar := by
    -- The enlarged prefix still respects the ambient short-ray bound.
    exact min_le_left _ _
  have hβ_nonneg : 0 ≤ min αbar (τ + η / 2) := le_of_lt (lt_trans hτ_pos hβ_gt)
  refine ⟨⟨hβ_nonneg, hβ_le⟩, ?_⟩
  intro s hs
  by_cases hs_le_τ : s ≤ τ
  · -- Points that stay to the left of `τ` are handled by the previous prefix plus the endpoint.
    rcases lt_or_eq_of_le hs_le_τ with hs_lt_τ | hs_eq_τ
    · exact hleft s ⟨hs.1, hs_le_τ⟩ hs_lt_τ
    · simpa [hs_eq_τ] using hτ_mem
  · -- Points beyond `τ` lie in the new right-extension interval.
    have hs_gt_τ : τ < s := lt_of_not_ge hs_le_τ
    have hβ_le_extend : min αbar (τ + η / 2) ≤ min αbar (τ + η) := by
      apply min_le_min
      · rfl
      · linarith
    have hs_extend : s ∈ Set.Ioc τ (min αbar (τ + η)) := by
      exact ⟨hs_gt_τ, le_trans hs.2 hβ_le_extend⟩
    exact hη_extend s hs_extend

/-- Helper for Chapter02 Theorem 2.5.4: once a shifted normalized-ray segment of length `b`
stays inside the initial sublevel set and `b` is below the quarter-gap uniform-continuity radius,
the corresponding secant slope is uniformly negative. -/
lemma shiftedNormalizedRaySecantSlope_le_negQuarterGap
    (A : InexactLineSearchMethod f g)
    (μ αbar ε δloc : ℝ)
    (hε : A.ε = 0)
    (hRule : InexactLineSearchMethod.FixedAcceptanceRule A)
    (h_hasGradient :
      ∀ y ∈ initialSublevelSet f A.x0, HasGradientVectorAt f (g y) y)
    (hμ : 0 < μ)
    (h_angle :
      ∀ k : ℕ, g (A k) ≠ 0 →
        InnerProductGeometry.angle (A.d k) (-(g (A k))) ≤ Real.pi / 2 - μ)
    (hgrad_ne : ∀ k : ℕ, g (A k) ≠ 0)
    (hαbar_spec :
      ∀ ⦃y z : E⦄,
        y ∈ initialSublevelSet f A.x0 →
        z ∈ initialSublevelSet f A.x0 →
        dist y z ≤ αbar →
        ‖g y - g z‖ ≤ (ε * Real.sin μ) / 2)
    (hδloc_spec :
      ∀ ⦃y z : E⦄,
        y ∈ initialSublevelSet f A.x0 →
        z ∈ initialSublevelSet f A.x0 →
        dist y z ≤ δloc →
        ‖g y - g z‖ ≤ (ε * Real.sin μ) / 4)
    {k : ℕ}
    (hkε : ε ≤ ‖g (A k)‖)
    {γ b : ℝ}
    (hγ : γ ∈ Set.Icc (0 : ℝ) αbar)
    (hy : A k + γ • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0)
    (hb_pos : 0 < b)
    (hb_lt : b < δloc)
    (hsegment :
      ∀ t ∈ Set.Icc (0 : ℝ) b,
        A k + (γ + t) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0) :
    ((f (A k + (γ + b) • ((‖A.d k‖)⁻¹ • A.d k)) -
          f (A k + γ • ((‖A.d k‖)⁻¹ • A.d k))) / b) ≤
      -((ε * Real.sin μ) / 4) := by
  let u : E := (‖A.d k‖)⁻¹ • A.d k
  let y0 : E := A k + γ • u
  have hcontinue : A.ε < ‖g (A k)‖ := by
    rw [hε]
    exact norm_pos_iff.mpr (hgrad_ne k)
  have hdesc : inner ℝ (g (A k)) (A.d k) < 0 :=
    A.descentDirection k hcontinue
  have hdk_ne : A.d k ≠ 0 := by
    intro hdk
    exact (lt_irrefl (0 : ℝ)) <| by simpa [hdk] using hdesc
  have hu_norm : ‖u‖ = 1 := by
    dsimp [u]
    rw [norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hdk_ne))]
    field_simp [norm_ne_zero_iff.mpr hdk_ne]
  have hshift_deriv :
      deriv (LineSearch.profile f y0 u) 0 ≤ -((ε * Real.sin μ) / 2) := by
    -- Move the derivative half-gap estimate from the original normalized ray to the shifted base
    -- point `y0`.
    simpa [u, y0] using
      shiftedNormalizedRayDerivLeNegHalfGap
        A μ αbar ε hε hRule h_hasGradient hμ h_angle hgrad_ne hαbar_spec
        hkε hγ hy
  have hGradAt : HasGradientVectorAt f (g y0) y0 := h_hasGradient y0 hy
  have hshift_inner :
      inner ℝ (g y0) u ≤ -((ε * Real.sin μ) / 2) := by
    have hderiv_eq :
        deriv (LineSearch.profile f y0 u) 0 = inner ℝ (g y0) u := by
      simpa [u, y0, zero_smul] using
        (HasGradientVectorAt.deriv_lineSearchObjective_apply
          (x := y0) (d := u) (g0 := g y0) (t := 0)
          (by simpa [zero_smul] using hGradAt))
    linarith
  have hsegment_shift :
      ∀ t ∈ Set.Icc (0 : ℝ) b, y0 + t • u ∈ initialSublevelSet f A.x0 := by
    intro t ht
    -- Rewrite the shifted segment back to the original normalized ray coordinates.
    simpa [u, y0, add_assoc, add_left_comm, add_comm, add_smul] using hsegment t ht
  have hshift_dist :
      ∀ t ∈ Set.Icc (0 : ℝ) b, dist (y0 + t • u) y0 ≤ δloc := by
    intro t ht
    -- Every point on the shifted short ray remains within the local quarter-gap radius.
    calc
      dist (y0 + t • u) y0 = ‖t • u‖ := by
        rw [dist_eq_norm, add_sub_cancel_left]
      _ = |t| * ‖u‖ := norm_smul t u
      _ = t := by
        rw [hu_norm, abs_of_nonneg ht.1, mul_one]
      _ ≤ b := ht.2
      _ ≤ δloc := hb_lt.le
  have hquarter_gap_grad :
      ∀ t ∈ Set.Icc (0 : ℝ) b, ‖g (y0 + t • u) - g y0‖ ≤ (ε * Real.sin μ) / 4 := by
    intro t ht
    -- The local modulus estimate applies pointwise along the shifted segment `[0, b]`.
    exact hδloc_spec (hsegment_shift t ht) hy (hshift_dist t ht)
  have hsecant_small :
      |((f (y0 + b • u) - f y0) / b) - inner ℝ (g y0) u| ≤
        (ε * Real.sin μ) / 4 := by
    -- Route correction: use the current direct secant-error theorem instead of the old interior
    -- witness API.
    calc
      |((f (y0 + b • u) - f y0) / b) - inner ℝ (g y0) u| ≤
          ((ε * Real.sin μ) / 4) * ‖u‖ := by
            exact
              shortRaySecantSlopeError_le_gradDiffNorm
                (f := f) (g := g) A.x0 h_hasGradient hb_pos hsegment_shift hquarter_gap_grad
      _ = (ε * Real.sin μ) / 4 := by rw [hu_norm, mul_one]
  have hsecant_upper :
      ((f (y0 + b • u) - f y0) / b) ≤
        inner ℝ (g y0) u + (ε * Real.sin μ) / 4 := by
    have hright := (abs_le.mp hsecant_small).2
    linarith
  -- Combine the shifted-base derivative half-gap with the secant-error quarter-gap.
  have hfinal :
      ((f (y0 + b • u) - f y0) / b) ≤ -((ε * Real.sin μ) / 4) := by
    linarith
  simpa [u, y0, add_assoc, add_left_comm, add_comm, add_smul] using hfinal

/-- Helper for Chapter02 Theorem 2.5.4: on every shifted good prefix shorter than the quarter-gap
uniform-continuity radius, the shifted normalized ray stays below the corresponding affine
barrier with slope `(ε * Real.sin μ) / 4`. -/
lemma shiftedNormalizedRayAffineBarrierOnGoodPrefix
    (A : InexactLineSearchMethod f g)
    (μ αbar ε δloc : ℝ)
    (hε : A.ε = 0)
    (hRule : InexactLineSearchMethod.FixedAcceptanceRule A)
    (h_hasGradient :
      ∀ y ∈ initialSublevelSet f A.x0, HasGradientVectorAt f (g y) y)
    (hμ : 0 < μ)
    (h_angle :
      ∀ k : ℕ, g (A k) ≠ 0 →
        InnerProductGeometry.angle (A.d k) (-(g (A k))) ≤ Real.pi / 2 - μ)
    (hgrad_ne : ∀ k : ℕ, g (A k) ≠ 0)
    (hαbar_spec :
      ∀ ⦃y z : E⦄,
        y ∈ initialSublevelSet f A.x0 →
        z ∈ initialSublevelSet f A.x0 →
        dist y z ≤ αbar →
        ‖g y - g z‖ ≤ (ε * Real.sin μ) / 2)
    (hδloc_spec :
      ∀ ⦃y z : E⦄,
        y ∈ initialSublevelSet f A.x0 →
        z ∈ initialSublevelSet f A.x0 →
        dist y z ≤ δloc →
        ‖g y - g z‖ ≤ (ε * Real.sin μ) / 4)
    {k : ℕ}
    (hkε : ε ≤ ‖g (A k)‖)
    {γ b : ℝ}
    (hγ : γ ∈ Set.Icc (0 : ℝ) αbar)
    (hy : A k + γ • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0)
    (hb_lt : b < δloc)
    (hsegment :
      ∀ t ∈ Set.Icc (0 : ℝ) b,
        A k + (γ + t) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0) :
    ∀ t ∈ Set.Icc (0 : ℝ) b,
      f (A k + (γ + t) • ((‖A.d k‖)⁻¹ • A.d k)) ≤
        f (A k + γ • ((‖A.d k‖)⁻¹ • A.d k)) - t * ((ε * Real.sin μ) / 4) := by
  intro t ht
  by_cases ht_zero : t = 0
  · -- The affine barrier is exact at the shifted base point.
    simp [ht_zero]
  · have ht_pos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht_zero)
    have ht_lt : t < δloc := lt_of_le_of_lt ht.2 hb_lt
    have hprefix :
        ∀ r ∈ Set.Icc (0 : ℝ) t,
          A k + (γ + r) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0 := by
      intro r hr
      exact hsegment r ⟨hr.1, le_trans hr.2 ht.2⟩
    have hsecant :
        ((f (A k + (γ + t) • ((‖A.d k‖)⁻¹ • A.d k)) -
              f (A k + γ • ((‖A.d k‖)⁻¹ • A.d k))) / t) ≤
          -((ε * Real.sin μ) / 4) := by
      -- Restrict the good shifted prefix from `[0, b]` down to `[0, t]`.
      exact shiftedNormalizedRaySecantSlope_le_negQuarterGap
        A μ αbar ε δloc hε hRule h_hasGradient hμ h_angle hgrad_ne hαbar_spec
        hδloc_spec hkε hγ hy ht_pos ht_lt hprefix
    have hscaled :
        f (A k + (γ + t) • ((‖A.d k‖)⁻¹ • A.d k)) -
            f (A k + γ • ((‖A.d k‖)⁻¹ • A.d k)) ≤
          t * (-((ε * Real.sin μ) / 4)) := by
      have ht_ne : t ≠ 0 := ne_of_gt ht_pos
      have hsecant' := hsecant
      field_simp [ht_ne] at hsecant'
      have hmul :
          (4 : ℝ) *
              (f (A k + (γ + t) • ((‖A.d k‖)⁻¹ • A.d k)) -
                f (A k + γ • ((‖A.d k‖)⁻¹ • A.d k))) ≤
            (4 : ℝ) * (t * (-((ε * Real.sin μ) / 4))) := by
        calc
          (4 : ℝ) *
              (f (A k + (γ + t) • ((‖A.d k‖)⁻¹ • A.d k)) -
                f (A k + γ • ((‖A.d k‖)⁻¹ • A.d k))) ≤
              -(ε * (t * Real.sin μ)) := by
                simpa [mul_assoc, mul_left_comm, mul_comm] using hsecant'
          _ = (4 : ℝ) * (t * (-((ε * Real.sin μ) / 4))) := by ring
      exact le_of_mul_le_mul_left hmul (show (0 : ℝ) < 4 by norm_num)
    -- Multiply the secant estimate by the positive time `t` and rearrange it as an affine drop.
    linarith

end Theorem254
