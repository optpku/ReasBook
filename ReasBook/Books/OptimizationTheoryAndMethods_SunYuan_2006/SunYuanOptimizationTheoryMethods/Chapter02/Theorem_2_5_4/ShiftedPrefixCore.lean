/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter02.Theorem_2_5_4.PrefixBridgeCore

open Filter Convex

section Theorem254

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {f : E → ℝ}
variable {g : E → E}

/-- Helper for Chapter02 Theorem 2.5.4: a shifted good-prefix family seeded near `0` has a
well-defined `sSup` endpoint, and every strict-left scalar below that endpoint is already covered
by an earlier verified prefix. -/
lemma shiftedGoodPrefixSupData
    {x0 : E}
    (ray : ℝ → E)
    {b : ℝ}
    (hzero : ray 0 ∈ initialSublevelSet f x0)
    (hb_pos : 0 < b)
    (hseed :
      ∃ η > 0, ∀ t ∈ Set.Ioc (0 : ℝ) (min b η), ray t ∈ initialSublevelSet f x0) :
    ∃ τ ∈ Set.Ioc (0 : ℝ) b,
      τ = sSup {β : ℝ | β ∈ Set.Icc (0 : ℝ) b ∧
        ∀ t ∈ Set.Icc (0 : ℝ) β, ray t ∈ initialSublevelSet f x0} ∧
      ∀ t ∈ Set.Icc (0 : ℝ) τ, t < τ → ray t ∈ initialSublevelSet f x0 := by
  let Good : ℝ → Prop := fun β ↦
    β ∈ Set.Icc (0 : ℝ) b ∧
      ∀ t ∈ Set.Icc (0 : ℝ) β, ray t ∈ initialSublevelSet f x0
  let S : Set ℝ := {β : ℝ | Good β}
  rcases hseed with ⟨η, hη_pos, hη⟩
  let δ : ℝ := min b (η / 2)
  have hδ_pos : 0 < δ := by
    dsimp [δ]
    exact lt_min hb_pos (by positivity)
  have hδ_good : Good δ := by
    refine ⟨⟨hδ_pos.le, min_le_left _ _⟩, ?_⟩
    intro t ht
    by_cases ht_zero : t = 0
    · -- The shifted base point itself is already known good.
      simpa [ht_zero] using hzero
    · -- Any positive time below `δ` stays inside the seeded right-neighborhood.
      have ht_pos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht_zero)
      have ht_le_seed : t ≤ min b η := by
        exact le_trans ht.2 <| by
          dsimp [δ]
          apply min_le_min_left
          linarith
      exact hη t ⟨ht_pos, ht_le_seed⟩
  have hGood_nonempty : ∃ β : ℝ, Good β := ⟨δ, hδ_good⟩
  have hS_nonempty : S.Nonempty := by
    exact ⟨δ, by simpa [S] using hδ_good⟩
  have hS_bdd : BddAbove S := by
    refine ⟨b, ?_⟩
    intro β hβS
    exact (show Good β from by simpa [S] using hβS).1.2
  let τ : ℝ := sSup S
  have hτ_pos : 0 < τ := by
    have hδ_le_τ : δ ≤ τ := by
      exact le_csSup hS_bdd (by simpa [S, τ] using hδ_good)
    exact lt_of_lt_of_le hδ_pos hδ_le_τ
  have hτ_le : τ ≤ b := by
    exact csSup_le hS_nonempty fun β hβS ↦ (show Good β from by simpa [S] using hβS).1.2
  have hGood_prefix :
      ∀ ⦃β t : ℝ⦄, Good β → t ∈ Set.Icc (0 : ℝ) β → ray t ∈ initialSublevelSet f x0 := by
    intro β t hβ ht
    exact hβ.2 t ht
  have hleft :
      ∀ t ∈ Set.Icc (0 : ℝ) τ, t < τ → ray t ∈ initialSublevelSet f x0 := by
    intro t ht ht_lt
    -- Every strict-left point is captured by one earlier good prefix below the `sSup`.
    exact goodPrefixMemOfLtCsSup x0 ray Good hGood_nonempty hGood_prefix ht.1 <| by
      simpa [S, τ] using ht_lt
  refine ⟨τ, ⟨hτ_pos, hτ_le⟩, ?_, hleft⟩
  change τ = sSup S
  rfl

/-- Helper for Chapter02 Theorem 2.5.4: if the shifted `sSup` endpoint were already strictly
below the initial level, the good prefix could be extended past that endpoint, contradicting the
choice of the supremum or the bad target itself. -/
lemma shiftedGoodPrefixEndpoint_not_lt_initial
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
    {γ a δloc s τ : ℝ}
    (hγ : γ ∈ Set.Icc (0 : ℝ) αbar)
    (hy : A k + γ • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0)
    (ha_le : a ≤ αbar)
    (hs : s ∈ Set.Ioc γ (min a (γ + δloc)))
    (hτ : τ ∈ Set.Ioc (0 : ℝ) (s - γ))
    (hτ_eq : τ = sSup {β : ℝ | β ∈ Set.Icc (0 : ℝ) (s - γ) ∧
      ∀ t ∈ Set.Icc (0 : ℝ) β,
        A k + (γ + t) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0})
    (hleft :
      ∀ t ∈ Set.Icc (0 : ℝ) τ, t < τ →
        A k + (γ + t) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0)
    (hs_bad :
      A k + s • ((‖A.d k‖)⁻¹ • A.d k) ∉ initialSublevelSet f A.x0) :
    ¬ f (A k + (γ + τ) • ((‖A.d k‖)⁻¹ • A.d k)) < f A.x0 := by
  let u : E := (‖A.d k‖)⁻¹ • A.d k
  let ray : ℝ → E := fun t ↦ A k + (γ + t) • u
  let Good : ℝ → Prop := fun β ↦
    β ∈ Set.Icc (0 : ℝ) (s - γ) ∧
      ∀ t ∈ Set.Icc (0 : ℝ) β, ray t ∈ initialSublevelSet f A.x0
  let S : Set ℝ := {β : ℝ | Good β}
  intro hτ_lt_initial
  have hτ_mem : ray τ ∈ initialSublevelSet f A.x0 := by
    exact mem_initialSublevelSet.mpr hτ_lt_initial.le
  have hS_bdd : BddAbove S := by
    refine ⟨s - γ, ?_⟩
    intro β hβS
    exact (show Good β from by simpa [S] using hβS).1.2
  rcases eq_or_lt_of_le hτ.2 with hτ_eq_target | hτ_lt_target
  · -- If the supremum already equals the bad target, strict slack makes the target good.
    have hγτ_eq_s : γ + τ = s := by
      linarith
    have hs_mem : A k + s • u ∈ initialSublevelSet f A.x0 := by
      simpa [ray, u, hγτ_eq_s] using hτ_mem
    exact hs_bad (by simpa [u] using hs_mem)
  · have hs_le_a : s ≤ a := le_trans hs.2 (min_le_left _ _)
    have hγτ : γ + τ ∈ Set.Icc (0 : ℝ) αbar := by
      refine ⟨add_nonneg hγ.1 hτ.1.le, ?_⟩
      have hγτ_le_s : γ + τ ≤ s := by linarith
      exact le_trans hγτ_le_s (le_trans hs_le_a ha_le)
    have hγτ_lt_a : γ + τ < a := by
      have hγτ_lt_s : γ + τ < s := by linarith
      exact lt_of_lt_of_le hγτ_lt_s hs_le_a
    obtain ⟨η, hη_pos, hη_extend⟩ :=
      goldsteinGoodPointExtendsRightBeforeCap
        A μ αbar ε hε hRule h_hasGradient hμ h_angle hgrad_ne hεpos hαbar_spec
        hkε hγτ hτ_mem hγτ_lt_a ha_le
    let β : ℝ := min (s - γ) (τ + η / 2)
    have hβ_gt : τ < β := by
      dsimp [β]
      refine lt_min hτ_lt_target ?_
      linarith
    have hβ_good : Good β := by
      refine ⟨⟨(lt_of_le_of_lt hτ.1.le hβ_gt).le, min_le_left _ _⟩, ?_⟩
      intro t ht
      by_cases ht_le_τ : t ≤ τ
      · rcases lt_or_eq_of_le ht_le_τ with ht_lt | ht_eq
        · exact hleft t ⟨ht.1, ht_le_τ⟩ ht_lt
        · simpa [ray, ht_eq] using hτ_mem
      · have ht_gt_τ : τ < t := lt_of_not_ge ht_le_τ
        have hβ_le_shift : β ≤ τ + η := by
          dsimp [β]
          exact le_trans (min_le_right _ _) <| by linarith
        have ht_shift :
            γ + t ∈ Set.Ioc (γ + τ) (min a (γ + τ + η)) := by
          refine ⟨by linarith, ?_⟩
          refine le_min ?_ ?_
          · have ht_le_s : γ + t ≤ s := by
              have ht_le_target : t ≤ s - γ := le_trans ht.2 (min_le_left _ _)
              linarith
            exact le_trans ht_le_s hs_le_a
          · have ht_le_shift : t ≤ τ + η := le_trans ht.2 hβ_le_shift
            linarith
        -- The pointwise extension at the strict endpoint pushes the prefix beyond `τ`.
        simpa [ray, u, add_assoc, add_left_comm, add_comm] using hη_extend (γ + t) ht_shift
    have hβ_le_τ : β ≤ τ := by
      rw [hτ_eq]
      exact le_csSup hS_bdd (by simpa [S, Good, ray] using hβ_good)
    exact (not_lt_of_ge hβ_le_τ hβ_gt).elim

/-- Helper for Chapter02 Theorem 2.5.4: every strict-left point below the shifted good-prefix
`sSup` already lies strictly below the initial objective level. -/
lemma shiftedPrefixStrictSlack_lt_initial
    (A : InexactLineSearchMethod f g)
    (μ αbar ε : ℝ)
    (hε : A.ε = 0)
    (hRule : InexactLineSearchMethod.FixedAcceptanceRule A)
    (h_hasGradient :
      ∀ y ∈ initialSublevelSet f A.x0, HasGradientVectorAt f (g y) y)
    (h_gradUniform : UniformContinuousOn g (initialSublevelSet f A.x0))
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
    {γ a δloc s τ : ℝ}
    (hδloc_spec :
      ∀ ⦃y z : E⦄,
        y ∈ initialSublevelSet f A.x0 →
        z ∈ initialSublevelSet f A.x0 →
        dist y z ≤ δloc →
        ‖g y - g z‖ ≤ (ε * Real.sin μ) / 4)
    (hγ : γ ∈ Set.Icc (0 : ℝ) αbar)
    (hy : A k + γ • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0)
    (ha_le : a ≤ αbar)
    (hs : s ∈ Set.Ioc γ (min a (γ + δloc)))
    (hτ : τ ∈ Set.Ioc (0 : ℝ) (s - γ))
    (hleft :
      ∀ t ∈ Set.Icc (0 : ℝ) τ, t < τ →
        A k + (γ + t) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0) :
    ∀ t ∈ Set.Ioo (0 : ℝ) τ,
      f (A k + (γ + t) • ((‖A.d k‖)⁻¹ • A.d k)) < f A.x0 := by
  have hmu_le_pi_div_two : μ ≤ Real.pi / 2 := by
    have hang_nonneg : 0 ≤ InnerProductGeometry.angle (A.d 0) (-(g (A 0))) :=
      InnerProductGeometry.angle_nonneg _ _
    have hang_le : InnerProductGeometry.angle (A.d 0) (-(g (A 0))) ≤ Real.pi / 2 - μ :=
      h_angle 0 (hgrad_ne 0)
    linarith
  have hmu_lt_pi : μ < Real.pi := by
    linarith [Real.pi_pos, hmu_le_pi_div_two]
  have hsin_pos : 0 < Real.sin μ := Real.sin_pos_of_pos_of_lt_pi hμ hmu_lt_pi
  intro t ht
  have ht_lt_delta : t < δloc := by
    have hs_le_shift : s ≤ γ + δloc := le_trans hs.2 (min_le_right a (γ + δloc))
    have hs_gap_le : s - γ ≤ δloc := by
      linarith
    have ht_lt_target : t < s - γ := lt_of_lt_of_le ht.2 hτ.2
    exact lt_of_lt_of_le ht_lt_target hs_gap_le
  have hsegment_t :
      ∀ r ∈ Set.Icc (0 : ℝ) t,
        A k + (γ + r) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0 := by
    intro r hr
    exact hleft r ⟨hr.1, le_trans hr.2 ht.2.le⟩ (lt_of_le_of_lt hr.2 ht.2)
  have hbarrier :
      f (A k + (γ + t) • ((‖A.d k‖)⁻¹ • A.d k)) ≤
        f (A k + γ • ((‖A.d k‖)⁻¹ • A.d k)) - t * ((ε * Real.sin μ) / 4) := by
    -- Restrict the shifted good prefix to the current strict-left time `t`.
    exact shiftedNormalizedRayAffineBarrierOnGoodPrefix
      A μ αbar ε δloc hε hRule h_hasGradient hμ h_angle hgrad_ne hαbar_spec hδloc_spec
      hkε hγ hy ht_lt_delta hsegment_t t ⟨ht.1.le, le_rfl⟩
  have hy_le : f (A k + γ • ((‖A.d k‖)⁻¹ • A.d k)) ≤ f A.x0 := mem_initialSublevelSet.mp hy
  have hquarter_pos : 0 < (ε * Real.sin μ) / 4 := by positivity
  have hdrop_pos : 0 < t * ((ε * Real.sin μ) / 4) := mul_pos ht.1 hquarter_pos
  -- The affine barrier gives a quantitative drop from the shifted base point, which is already
  -- below or equal to the initial level.
  have hstrict_rhs :
      f (A k + γ • ((‖A.d k‖)⁻¹ • A.d k)) - t * ((ε * Real.sin μ) / 4) < f A.x0 := by
    linarith
  exact lt_of_le_of_lt hbarrier hstrict_rhs

/-- Helper for Chapter02 Theorem 2.5.4: once a shifted normalized-ray point is already inside
the initial sublevel set and lies strictly below the initial objective level, continuity of the
scalar ray profile keeps a short right neighborhood inside the same sublevel set. -/
lemma shiftedStrictSlackRightNeighborhood
    (A : InexactLineSearchMethod f g)
    (h_hasGradient :
      ∀ y ∈ initialSublevelSet f A.x0, HasGradientVectorAt f (g y) y)
    {k : ℕ}
    {γ τ : ℝ}
    (hτ_mem :
      A k + (γ + τ) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0)
    (hτ_lt_initial :
      f (A k + (γ + τ) • ((‖A.d k‖)⁻¹ • A.d k)) < f A.x0) :
    ∃ η > 0, ∀ t ∈ Set.Icc τ (τ + η),
      A k + (γ + t) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0 := by
  let ray : ℝ → E := fun t ↦ A k + (γ + t) • ((‖A.d k‖)⁻¹ • A.d k)
  have hGradAt : HasGradientVectorAt f (g (ray τ)) (ray τ) := by
    simpa [ray] using h_hasGradient (ray τ) hτ_mem
  have hcont : ContinuousAt (fun t : ℝ ↦ f (ray t)) τ := by
    have hRayDiff : DifferentiableAt ℝ ray τ := by
      -- The shifted scalar ray is an affine map of the step parameter.
      dsimp [ray]
      exact
        ((((hasDerivAt_id' τ).const_add γ).smul_const ((‖A.d k‖)⁻¹ • A.d k)).const_add
          (A k)).differentiableAt
    have hfdiff : DifferentiableAt ℝ f (ray τ) := hGradAt.hasFDerivAt.differentiableAt
    -- Compose the ambient differentiability at the shifted endpoint with the scalar ray.
    exact (hfdiff.comp τ hRayDiff).continuousAt
  let T : Set ℝ := Set.Iio (f A.x0)
  have hT_mem : T ∈ nhds (f (ray τ)) := by
    -- The strict endpoint inequality puts the scalar value in an open sublevel neighborhood.
    simpa [ray, T] using isOpen_Iio.mem_nhds hτ_lt_initial
  have hpre : (fun t : ℝ ↦ f (ray t)) ⁻¹' T ∈ nhds τ := by
    -- Pull that open scalar neighborhood back along the continuous shifted ray profile.
    exact hcont.preimage_mem_nhds hT_mem
  rcases Metric.mem_nhds_iff.mp hpre with ⟨η, hη_pos, hη_subset⟩
  refine ⟨η / 2, by positivity, ?_⟩
  intro t ht
  have ht_ball : t ∈ Metric.ball τ η := by
    -- The halved interval stays inside the metric neighborhood produced by continuity.
    rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
    nlinarith [ht.1, ht.2, hη_pos]
  have ht_memT : t ∈ (fun t : ℝ ↦ f (ray t)) ⁻¹' T := hη_subset ht_ball
  -- Membership in the pulled-back open sublevel neighborhood gives the desired set inclusion.
  exact mem_initialSublevelSet.mpr <| le_of_lt <| by simpa [ray, T] using ht_memT

/-- Helper for Chapter02 Theorem 2.5.4: once a shifted prefix from a strict-good base point is
verified up to a positive endpoint shorter than the quarter-gap radius, the affine barrier keeps
that endpoint strictly below the initial objective level. -/
lemma shiftedGoodPrefixEndpoint_strictSlack_lt_initial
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
    (hεpos : 0 < ε)
    (hαbar_spec :
      ∀ ⦃y z : E⦄,
        y ∈ initialSublevelSet f A.x0 →
        z ∈ initialSublevelSet f A.x0 →
        dist y z ≤ αbar →
        ‖g y - g z‖ ≤ (ε * Real.sin μ) / 2)
    {k : ℕ}
    (hkε : ε ≤ ‖g (A k)‖)
    (hδloc_spec :
      ∀ ⦃y z : E⦄,
        y ∈ initialSublevelSet f A.x0 →
        z ∈ initialSublevelSet f A.x0 →
        dist y z ≤ δloc →
        ‖g y - g z‖ ≤ (ε * Real.sin μ) / 4)
    {γ b : ℝ}
    (hγ : γ ∈ Set.Icc (0 : ℝ) αbar)
    (hy :
      A k + γ • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0)
    (hy_lt_initial :
      f (A k + γ • ((‖A.d k‖)⁻¹ • A.d k)) < f A.x0)
    (hb : b ∈ Set.Ioo (0 : ℝ) δloc)
    (hsegment :
      ∀ t ∈ Set.Icc (0 : ℝ) b,
        A k + (γ + t) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0) :
    f (A k + (γ + b) • ((‖A.d k‖)⁻¹ • A.d k)) < f A.x0 := by
  have hbarrier :
      f (A k + (γ + b) • ((‖A.d k‖)⁻¹ • A.d k)) ≤
        f (A k + γ • ((‖A.d k‖)⁻¹ • A.d k)) - b * ((ε * Real.sin μ) / 4) := by
    -- Reuse the shifted affine barrier at the concrete endpoint `b`.
    exact shiftedNormalizedRayAffineBarrierOnGoodPrefix
      A μ αbar ε δloc hε hRule h_hasGradient hμ h_angle hgrad_ne hαbar_spec hδloc_spec
      hkε hγ hy hb.2 hsegment b ⟨hb.1.le, le_rfl⟩
  have hmu_le_pi_div_two : μ ≤ Real.pi / 2 := by
    have hang_nonneg : 0 ≤ InnerProductGeometry.angle (A.d 0) (-(g (A 0))) :=
      InnerProductGeometry.angle_nonneg _ _
    have hang_le : InnerProductGeometry.angle (A.d 0) (-(g (A 0))) ≤ Real.pi / 2 - μ :=
      h_angle 0 (hgrad_ne 0)
    linarith
  have hmu_lt_pi : μ < Real.pi := by
    linarith [Real.pi_pos, hmu_le_pi_div_two]
  have hsin_pos : 0 < Real.sin μ := Real.sin_pos_of_pos_of_lt_pi hμ hmu_lt_pi
  have hquarter_pos : 0 < (ε * Real.sin μ) / 4 := by
    positivity
  have hdrop_pos : 0 < b * ((ε * Real.sin μ) / 4) := by
    exact mul_pos hb.1 hquarter_pos
  -- The endpoint inherits the base strict slack together with the affine drop along the prefix.
  have hstrict_rhs :
      f (A k + γ • ((‖A.d k‖)⁻¹ • A.d k)) - b * ((ε * Real.sin μ) / 4) < f A.x0 := by
    linarith
  exact lt_of_le_of_lt hbarrier hstrict_rhs

/-- Helper for Chapter02 Theorem 2.5.4: any shifted good endpoint whose whole left prefix is
verified inherits strict endpoint slack, hence extends to a short right interval before a chosen
cap. -/
lemma shiftedStrictGoodPointExtendsRightBeforeCap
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
    (hεpos : 0 < ε)
    (hαbar_spec :
      ∀ ⦃y z : E⦄,
        y ∈ initialSublevelSet f A.x0 →
        z ∈ initialSublevelSet f A.x0 →
        dist y z ≤ αbar →
        ‖g y - g z‖ ≤ (ε * Real.sin μ) / 2)
    {k : ℕ}
    (hkε : ε ≤ ‖g (A k)‖)
    (hδloc_spec :
      ∀ ⦃y z : E⦄,
        y ∈ initialSublevelSet f A.x0 →
        z ∈ initialSublevelSet f A.x0 →
        dist y z ≤ δloc →
        ‖g y - g z‖ ≤ (ε * Real.sin μ) / 4)
    {γ b cap : ℝ}
    (hγ : γ ∈ Set.Icc (0 : ℝ) αbar)
    (hy :
      A k + γ • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0)
    (hy_lt_initial :
      f (A k + γ • ((‖A.d k‖)⁻¹ • A.d k)) < f A.x0)
    (hb : b ∈ Set.Icc (0 : ℝ) cap)
    (hb_lt_delta : b < δloc)
    (hsegment :
      ∀ t ∈ Set.Icc (0 : ℝ) b,
        A k + (γ + t) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0) :
    ∃ η > 0, ∀ t ∈ Set.Ioc b (min cap (b + η)),
      A k + (γ + t) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0 := by
  have hb_mem :
      A k + (γ + b) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0 := by
    exact hsegment b ⟨hb.1, le_rfl⟩
  have hb_lt_initial :
      f (A k + (γ + b) • ((‖A.d k‖)⁻¹ • A.d k)) < f A.x0 := by
    by_cases hb_zero : b = 0
    · -- At the left endpoint, reuse the seed strict slack directly.
      simpa [hb_zero] using hy_lt_initial
    · have hb_pos : 0 < b := lt_of_le_of_ne hb.1 (Ne.symm hb_zero)
      -- Away from the seed, the verified prefix gives the endpoint its own strict slack.
      exact shiftedGoodPrefixEndpoint_strictSlack_lt_initial
        A μ αbar ε δloc hε hRule h_hasGradient hμ h_angle hgrad_ne hεpos hαbar_spec
        hkε hδloc_spec hγ hy hy_lt_initial ⟨hb_pos, hb_lt_delta⟩ hsegment
  obtain ⟨η, hη_pos, hη_extend⟩ :=
    shiftedStrictSlackRightNeighborhood A h_hasGradient hb_mem hb_lt_initial
  refine ⟨η, hη_pos, ?_⟩
  intro t ht
  -- Intersect the local strict-right neighborhood with the external cap.
  exact hη_extend t ⟨ht.1.le, le_trans ht.2 (min_le_right _ _)⟩

/-- Helper for Chapter02 Theorem 2.5.4: translate the strict-good seed extension from the
absolute coordinate interval `(γ, min a (γ + η)]` to the local shifted ray interval
`(0, min (s - γ) η]`. -/
lemma strictGoodSeedNeighborhoodToLocalSeed
    (A : InexactLineSearchMethod f g)
    {k : ℕ}
    {γ a η s δloc : ℝ}
    (hη_extend :
      ∀ s' ∈ Set.Ioc γ (min a (γ + η)),
        A k + s' • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0)
    (hs : s ∈ Set.Ioc γ (min a (γ + δloc / 2))) :
    ∀ r ∈ Set.Ioc (0 : ℝ) (min (s - γ) η),
      A k + (γ + r) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0 := by
  intro r hr
  have hs_le_a : s ≤ a := le_trans hs.2 (min_le_left _ _)
  have hr_abs :
      γ + r ∈ Set.Ioc γ (min a (γ + η)) := by
    refine ⟨by simpa using add_lt_add_left hr.1 γ, le_min ?_ ?_⟩
    · have hr_le_s : r ≤ s - γ := le_trans hr.2 (min_le_left _ _)
      linarith
    · have hr_le_η : r ≤ η := le_trans hr.2 (min_le_right _ _)
      linarith
  -- Re-express the local shifted parameter `r` in the absolute coordinate system at `γ`.
  simpa [add_assoc, add_left_comm, add_comm] using hη_extend (γ + r) hr_abs

/-- Helper for Chapter02 Theorem 2.5.4: after reseeding the shifted ray at a strict-good point
`γ + β`, the remaining cap-reaching step is to show that the seeded right neighborhood propagates
all the way to each target inside the fixed half-radius cap `(0, min (c - β) (δloc / 2)]`. -/
lemma strictGoodSeedMidpointData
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
    {γ c β δloc : ℝ}
    (hδloc_pos : 0 < δloc)
    (hδloc_spec :
      ∀ ⦃y z : E⦄,
        y ∈ initialSublevelSet f A.x0 →
        z ∈ initialSublevelSet f A.x0 →
        dist y z ≤ δloc →
        ‖g y - g z‖ ≤ (ε * Real.sin μ) / 4)
    (hγc_le : γ + c ≤ αbar)
    (hγβ : γ + β ∈ Set.Icc (0 : ℝ) αbar)
    (hseed_mem :
      A k + (γ + β) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0)
    (hseed_lt_initial :
      f (A k + (γ + β) • ((‖A.d k‖)⁻¹ • A.d k)) < f A.x0)
    (hβc : β ∈ Set.Ioo (0 : ℝ) c)
    (hseed_local :
      ∃ ηβ > 0, ∀ r ∈ Set.Ioc (0 : ℝ) (min (c - β) ηβ),
        A k + ((γ + β) + r) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0)
    {r : ℝ}
    (hr : r ∈ Set.Ioc (0 : ℝ) (min (c - β) (δloc / 2)))
    (hs_bad :
      A k + ((γ + β) + r) • ((‖A.d k‖)⁻¹ • A.d k) ∉ initialSublevelSet f A.x0) :
    ∃ τ βmid,
      τ ∈ Set.Ioc (0 : ℝ) r ∧
      τ = sSup {ρ : ℝ | ρ ∈ Set.Icc (0 : ℝ) r ∧
        ∀ t ∈ Set.Icc (0 : ℝ) ρ,
          A k + ((γ + β) + t) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0} ∧
      (∀ t ∈ Set.Icc (0 : ℝ) τ, t < τ →
        A k + ((γ + β) + t) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0) ∧
      ¬ f (A k + ((γ + β) + τ) • ((‖A.d k‖)⁻¹ • A.d k)) < f A.x0 ∧
      βmid ∈ Set.Ioo (max (τ / 2) (τ - δloc / 2)) τ ∧
      (∀ t ∈ Set.Icc (0 : ℝ) βmid,
        A k + ((γ + β) + t) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0) ∧
      f (A k + ((γ + β) + βmid) • ((‖A.d k‖)⁻¹ • A.d k)) < f A.x0 ∧
      ∃ ηmid > 0, ∀ t ∈ Set.Ioc βmid (min r (βmid + ηmid)),
        A k + ((γ + β) + t) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0 := by
  let u : E := (‖A.d k‖)⁻¹ • A.d k
  let ray0 : ℝ → E := fun t ↦ A k + ((γ + β) + t) • u
  have hr_le_gap : r ≤ c - β := le_trans hr.2 (min_le_left _ _)
  have hr_le_half : r ≤ δloc / 2 := le_trans hr.2 (min_le_right _ _)
  have hseed_local_r :
      ∃ η0 > 0, ∀ t ∈ Set.Ioc (0 : ℝ) (min r η0), ray0 t ∈ initialSublevelSet f A.x0 := by
    rcases hseed_local with ⟨η0, hη0_pos, hη0_local⟩
    refine ⟨η0, hη0_pos, ?_⟩
    intro t ht
    have ht' : t ∈ Set.Ioc (0 : ℝ) (min (c - β) η0) := by
      refine ⟨ht.1, le_min ?_ ?_⟩
      · exact le_trans (le_trans ht.2 (min_le_left _ _)) hr_le_gap
      · exact le_trans ht.2 (min_le_right _ _)
    exact hη0_local t ht'
  have hzero : ray0 0 ∈ initialSublevelSet f A.x0 := by
    -- The reseeded local ray starts at the strict-good seed `γ + β`.
    simpa [ray0, u] using hseed_mem
  rcases shiftedGoodPrefixSupData (f := f) (x0 := A.x0) ray0 hzero hr.1 hseed_local_r with
    ⟨τ, hτ, hτ_eq, hleft⟩
  have htarget_abs :
      γ + β + r ∈ Set.Ioc (γ + β) (min (γ + c) (γ + β + δloc)) := by
    refine ⟨by linarith [hr.1], le_min ?_ ?_⟩
    · linarith
    · linarith
  have htarget_gap : γ + β + r - (γ + β) = r := by
    ring
  have hτ_abs : τ ∈ Set.Ioc (0 : ℝ) (γ + β + r - (γ + β)) := by
    simpa [htarget_gap] using hτ
  have hτ_eq_abs :
      τ = sSup {ρ : ℝ | ρ ∈ Set.Icc (0 : ℝ) (γ + β + r - (γ + β)) ∧
        ∀ t ∈ Set.Icc (0 : ℝ) ρ,
          A k + (γ + β + t) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0} := by
    simpa [htarget_gap, ray0, u, add_assoc, add_left_comm, add_comm] using hτ_eq
  have hτ_not_lt_initial :
      ¬ f (ray0 τ) < f A.x0 := by
    -- The assumed bad target prevents the first-bad-time endpoint from already having strict slack.
    simpa [ray0, u, add_assoc, add_left_comm, add_comm] using
      shiftedGoodPrefixEndpoint_not_lt_initial
        A μ αbar ε hε hRule h_hasGradient hμ h_angle hgrad_ne hεpos hαbar_spec
        hkε hγβ hseed_mem hγc_le htarget_abs hτ_abs hτ_eq_abs
        (by
          intro t ht ht_lt
          simpa [ray0, u, add_assoc, add_left_comm, add_comm] using hleft t ht ht_lt)
        hs_bad
  let βcut : ℝ := max (τ / 2) (τ - δloc / 2)
  have hβcut_lt_τ : βcut < τ := by
    -- Choose a midpoint that is both left of `τ` and within the half-radius window.
    dsimp [βcut]
    rw [max_lt_iff]
    constructor
    · nlinarith [hτ.1]
    · linarith [hδloc_pos]
  obtain ⟨βmid, hβcut_lt, hβmid_lt_τ⟩ := exists_between hβcut_lt_τ
  have hβmid_pos : 0 < βmid := by
    have hτ_half_lt_βmid : τ / 2 < βmid := lt_of_le_of_lt (le_max_left _ _) hβcut_lt
    linarith [hτ.1]
  have hβmid_lt_delta : βmid < δloc := by
    linarith [hβmid_lt_τ, hτ.2, hr_le_half]
  have hβ_prefix :
      ∀ t ∈ Set.Icc (0 : ℝ) βmid, ray0 t ∈ initialSublevelSet f A.x0 := by
    intro t ht
    exact hleft t ⟨ht.1, le_trans ht.2 hβmid_lt_τ.le⟩ (lt_of_le_of_lt ht.2 hβmid_lt_τ)
  have hβ_lt_initial :
      f (ray0 βmid) < f A.x0 := by
    -- The midpoint inherits strict slack from the original strict-good seed across the short prefix.
    simpa [ray0, u, add_assoc, add_left_comm, add_comm] using
      shiftedGoodPrefixEndpoint_strictSlack_lt_initial
        A μ αbar ε δloc hε hRule h_hasGradient hμ h_angle hgrad_ne hεpos hαbar_spec
        hkε hδloc_spec hγβ hseed_mem hseed_lt_initial ⟨hβmid_pos, hβmid_lt_delta⟩
        (by
          intro t ht
          simpa [ray0, u, add_assoc, add_left_comm, add_comm] using hβ_prefix t ht)
  obtain ⟨ηmid, hηmid_pos, hηmid_extend⟩ :=
    shiftedStrictGoodPointExtendsRightBeforeCap
      A μ αbar ε δloc hε hRule h_hasGradient hμ h_angle hgrad_ne hεpos hαbar_spec
      hkε hδloc_spec hγβ hseed_mem hseed_lt_initial
      ⟨hβmid_pos.le, le_trans hβmid_lt_τ.le hτ.2⟩ hβmid_lt_delta
      (by
        intro t ht
        simpa [ray0, u, add_assoc, add_left_comm, add_comm] using hβ_prefix t ht)
  refine ⟨τ, βmid, hτ, hτ_eq, ?_, hτ_not_lt_initial, ?_, ?_, hβ_lt_initial, ?_⟩
  · intro t ht ht_lt
    simpa [ray0, u, add_assoc, add_left_comm, add_comm] using hleft t ht ht_lt
  · exact ⟨hβcut_lt, hβmid_lt_τ⟩
  · intro t ht
    simpa [ray0, u, add_assoc, add_left_comm, add_comm] using hβ_prefix t ht
  · refine ⟨ηmid, hηmid_pos, ?_⟩
    intro t ht
    simpa [ray0, u, add_assoc, add_left_comm, add_comm] using hηmid_extend t ht

/-- Helper for Chapter02 Theorem 2.5.4: translate the midpoint-seeded right neighborhood from
the original shifted coordinate `t` to the post-midpoint local coordinate `q`. -/
lemma postMidpointNeighborhoodToLocalSeed
    (A : InexactLineSearchMethod f g)
    {k : ℕ}
    {γ β τ βmid cap ηmid : ℝ}
    (hτ_le_cap : τ ≤ cap)
    (hηmid_extend :
      ∀ t ∈ Set.Ioc βmid (min cap (βmid + ηmid)),
        A k + ((γ + β) + t) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0) :
    ∀ q ∈ Set.Ioc (0 : ℝ) (min (τ - βmid) ηmid),
      A k + (((γ + β) + βmid) + q) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0 := by
  intro q hq
  have hq_abs : βmid + q ∈ Set.Ioc βmid (min cap (βmid + ηmid)) := by
    refine ⟨by linarith [hq.1], le_min ?_ ?_⟩
    · have hq_le_gap : q ≤ τ - βmid := le_trans hq.2 (min_le_left _ _)
      linarith
    · have hq_le_eta : q ≤ ηmid := le_trans hq.2 (min_le_right _ _)
      linarith
  -- Re-express the post-midpoint local coordinate as an absolute shifted parameter on the
  -- original reseeded ray.
  simpa [add_assoc, add_left_comm, add_comm] using hηmid_extend (βmid + q) hq_abs

end Theorem254
