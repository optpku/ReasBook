/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter02.Theorem_2_5_4.FoundationCore

open Filter Convex

section Theorem254

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {f : E → ℝ}
variable {g : E → E}

lemma seededPrefixFirstBadTimeData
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
    {seedAbs gap δloc : ℝ}
    (hδloc_pos : 0 < δloc)
    (hδloc_spec :
      ∀ ⦃y z : E⦄,
        y ∈ initialSublevelSet f A.x0 →
        z ∈ initialSublevelSet f A.x0 →
        dist y z ≤ δloc →
        ‖g y - g z‖ ≤ (ε * Real.sin μ) / 4)
    (hseedAbs : seedAbs ∈ Set.Icc (0 : ℝ) αbar)
    (hcap_le_alpha : seedAbs + gap ≤ αbar)
    (hseed_mem :
      A k + seedAbs • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0)
    (hseed_lt_initial :
      f (A k + seedAbs • ((‖A.d k‖)⁻¹ • A.d k)) < f A.x0)
    (hgap : gap ∈ Set.Ioc (0 : ℝ) (δloc / 2))
    (hseed_local :
      ∃ η > 0, ∀ q ∈ Set.Ioc (0 : ℝ) (min gap η),
        A k + (seedAbs + q) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0)
    (hgap_bad :
      A k + (seedAbs + gap) • ((‖A.d k‖)⁻¹ • A.d k) ∉ initialSublevelSet f A.x0) :
    ∃ τ βmid,
      τ ∈ Set.Ioc (0 : ℝ) gap ∧
      τ = sSup {ρ : ℝ | ρ ∈ Set.Icc (0 : ℝ) gap ∧
        ∀ t ∈ Set.Icc (0 : ℝ) ρ,
          A k + (seedAbs + t) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0} ∧
      (∀ t ∈ Set.Icc (0 : ℝ) τ, t < τ →
        A k + (seedAbs + t) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0) ∧
      ¬ f (A k + (seedAbs + τ) • ((‖A.d k‖)⁻¹ • A.d k)) < f A.x0 ∧
      βmid ∈ Set.Ioo (max (τ / 2) (τ - δloc / 2)) τ ∧
      (∀ t ∈ Set.Icc (0 : ℝ) βmid,
        A k + (seedAbs + t) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0) ∧
      f (A k + (seedAbs + βmid) • ((‖A.d k‖)⁻¹ • A.d k)) < f A.x0 ∧
      ∃ ηmid > 0, ∀ t ∈ Set.Ioc βmid (min gap (βmid + ηmid)),
        A k + (seedAbs + t) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0 := by
  let u : E := (‖A.d k‖)⁻¹ • A.d k
  let ray0 : ℝ → E := fun t ↦ A k + (seedAbs + t) • u
  have hzero : ray0 0 ∈ initialSublevelSet f A.x0 := by
    -- The local ray starts at the given strict-good seed.
    simpa [ray0, u] using hseed_mem
  rcases shiftedGoodPrefixSupData (f := f) (x0 := A.x0) ray0 hzero hgap.1 hseed_local with
    ⟨τ, hτ, hτ_eq, hleft⟩
  have htarget_abs :
      seedAbs + gap ∈ Set.Ioc seedAbs (min αbar (seedAbs + δloc)) := by
    constructor
    · linarith [hgap.1]
    · refine le_min hcap_le_alpha ?_
      linarith [hgap.2]
  have htarget_gap : seedAbs + gap - seedAbs = gap := by
    ring
  have hτ_abs : τ ∈ Set.Ioc (0 : ℝ) (seedAbs + gap - seedAbs) := by
    -- Rewrite the first-bad-time cap in the absolute-coordinate form expected by the endpoint
    -- obstruction lemma.
    simpa [htarget_gap] using hτ
  have hτ_not_lt_initial :
      ¬ f (ray0 τ) < f A.x0 := by
    -- The bad cap prevents the first-bad-time endpoint from already having strict slack.
    simpa [ray0, u, add_assoc, add_left_comm, add_comm] using
      shiftedGoodPrefixEndpoint_not_lt_initial
        A μ αbar ε hε hRule h_hasGradient hμ h_angle hgrad_ne hεpos hαbar_spec
        hkε hseedAbs hseed_mem (le_rfl : αbar ≤ αbar) htarget_abs hτ_abs
        (by simpa [ray0, u, add_assoc, add_left_comm, add_comm] using hτ_eq)
        (by
          intro t ht ht_lt
          simpa [ray0, u, add_assoc, add_left_comm, add_comm] using hleft t ht ht_lt)
        hgap_bad
  let βcut : ℝ := max (τ / 2) (τ - δloc / 2)
  have hβcut_lt_τ : βcut < τ := by
    -- Choose a midpoint left of `τ` but within the half-radius window.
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
    linarith [hβmid_lt_τ, hτ.2, hgap.2]
  have hβmid_prefix :
      ∀ t ∈ Set.Icc (0 : ℝ) βmid, ray0 t ∈ initialSublevelSet f A.x0 := by
    intro t ht
    exact hleft t ⟨ht.1, le_trans ht.2 hβmid_lt_τ.le⟩ (lt_of_le_of_lt ht.2 hβmid_lt_τ)
  have hβmid_lt_initial :
      f (ray0 βmid) < f A.x0 := by
    -- The original strict-good seed transfers strict slack to the midpoint endpoint.
    simpa [ray0, u, add_assoc, add_left_comm, add_comm] using
      shiftedGoodPrefixEndpoint_strictSlack_lt_initial
        A μ αbar ε δloc hε hRule h_hasGradient hμ h_angle hgrad_ne hεpos hαbar_spec
        hkε hδloc_spec hseedAbs hseed_mem hseed_lt_initial ⟨hβmid_pos, hβmid_lt_delta⟩
        (by
          intro t ht
          simpa [ray0, u, add_assoc, add_left_comm, add_comm] using hβmid_prefix t ht)
  obtain ⟨ηmid, hηmid_pos, hηmid_extend⟩ :=
    shiftedStrictGoodPointExtendsRightBeforeCap
      A μ αbar ε δloc hε hRule h_hasGradient hμ h_angle hgrad_ne hεpos hαbar_spec
      hkε hδloc_spec hseedAbs hseed_mem hseed_lt_initial
      ⟨hβmid_pos.le, le_trans hβmid_lt_τ.le hτ.2⟩ hβmid_lt_delta
      (by
        intro t ht
        simpa [ray0, u, add_assoc, add_left_comm, add_comm] using hβmid_prefix t ht)
  refine ⟨τ, βmid, hτ, ?_, ?_, hτ_not_lt_initial, ⟨hβcut_lt, hβmid_lt_τ⟩, ?_,
    hβmid_lt_initial, ηmid, hηmid_pos, ?_⟩
  · simpa [ray0, u, add_assoc, add_left_comm, add_comm] using hτ_eq
  · intro t ht ht_lt
    simpa [ray0, u, add_assoc, add_left_comm, add_comm] using hleft t ht ht_lt
  · intro t ht
    simpa [ray0, u, add_assoc, add_left_comm, add_comm] using hβmid_prefix t ht
  · intro t ht
    simpa [ray0, u, add_assoc, add_left_comm, add_comm] using hηmid_extend t ht

/-- Helper for Chapter02 Theorem 2.5.4: midpoint data in the standard interval
`Set.Ioo (max (τ / 2) (τ - δloc / 2)) τ` forces the residual span `τ - βmid`
to lie in the strict short half-radius cap `Set.Ioo (0 : ℝ) (δloc / 2)`. -/
lemma midpointResidualGap_mem_shortCap
    {τ βmid δloc : ℝ}
    (hβmid : βmid ∈ Set.Ioo (max (τ / 2) (τ - δloc / 2)) τ) :
    τ - βmid ∈ Set.Ioo (0 : ℝ) (δloc / 2) := by
  constructor
  · -- The midpoint sits strictly to the left of `τ`, so the residual span is positive.
    linarith [hβmid.2]
  · -- The midpoint also lies to the right of `τ - δloc / 2`, forcing the residual span to
    -- stay below the half-radius cap.
    have hτ_minus_lt_beta : τ - δloc / 2 < βmid :=
      lt_of_le_of_lt (le_max_right _ _) hβmid.1
    linarith

/-- Helper for Chapter02 Theorem 2.5.4: a strict-good local seed together with a seeded right
neighborhood should force the whole remaining half-radius cap point back into the initial
sublevel set. This is the primitive local cap-reaching owner. -/
lemma secondPackageGap_mem_halfRadiusCap
    {seedMid gap τ₂ βmid₂ δloc : ℝ}
    (hτ₂_eq_cap : τ₂ = gap)
    (hβmid₂ : βmid₂ ∈ Set.Ioo (max (τ₂ / 2) (τ₂ - δloc / 2)) τ₂) :
    gap ∈ Set.Ioc βmid₂
      (min ((seedMid + gap) - seedMid) (βmid₂ + δloc / 2)) := by
  have hs_sub : (seedMid + gap) - seedMid = gap := by ring
  have hβmid₂_lt_gap : βmid₂ < gap := by
    -- The equality branch identifies the second bad-time endpoint with the cap `gap`.
    simpa [hτ₂_eq_cap] using hβmid₂.2
  refine ⟨hβmid₂_lt_gap, ?_⟩
  refine le_min ?_ ?_
  · simpa [hs_sub]
  · have hgap_minus_lt_beta : gap - δloc / 2 < βmid₂ := by
      -- The midpoint lies to the right of the half-radius cutoff `gap - δloc / 2`.
      have hτ₂_minus_lt_beta : τ₂ - δloc / 2 < βmid₂ :=
        lt_of_le_of_lt (le_max_right _ _) hβmid₂.1
      simpa [hτ₂_eq_cap] using hτ₂_minus_lt_beta
    linarith

/-- Helper for Chapter02 Theorem 2.5.4: when the second first-bad-time package reaches the full
residual cap `gap`, reseeding at the midpoint `seedMid + βmid₂` turns the equality branch into a
strictly smaller bad-cap package with the same bad endpoint. -/
lemma reseededBadCapDataOfEqCapCase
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
    {seedMid gap δloc τ₂ βmid₂ η₂ : ℝ}
    (hδloc_pos : 0 < δloc)
    (hδloc_spec :
      ∀ ⦃y z : E⦄,
        y ∈ initialSublevelSet f A.x0 →
        z ∈ initialSublevelSet f A.x0 →
        dist y z ≤ δloc →
        ‖g y - g z‖ ≤ (ε * Real.sin μ) / 4)
    (hseedMid : seedMid ∈ Set.Icc (0 : ℝ) αbar)
    (hseedMid_cap_le_alpha : seedMid + gap ≤ αbar)
    (hseedMid_mem :
      A k + seedMid • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0)
    (hseedMid_lt_initial :
      f (A k + seedMid • ((‖A.d k‖)⁻¹ • A.d k)) < f A.x0)
    (hgap : gap ∈ Set.Ioc (0 : ℝ) (δloc / 2))
    (hτ₂ : τ₂ ∈ Set.Ioc (0 : ℝ) gap)
    (hτ₂_eq_cap : τ₂ = gap)
    (hβmid₂ : βmid₂ ∈ Set.Ioo (max (τ₂ / 2) (τ₂ - δloc / 2)) τ₂)
    (hβmid₂_prefix :
      ∀ t ∈ Set.Icc (0 : ℝ) βmid₂,
        A k + (seedMid + t) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0)
    (hβmid₂_lt_initial :
      f (A k + (seedMid + βmid₂) • ((‖A.d k‖)⁻¹ • A.d k)) < f A.x0)
    (hη₂_pos : 0 < η₂)
    (hη₂_extend :
      ∀ t ∈ Set.Ioc βmid₂ (min gap (βmid₂ + η₂)),
        A k + (seedMid + t) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0)
    (hendpoint_bad :
      A k + (seedMid + gap) • ((‖A.d k‖)⁻¹ • A.d k) ∉ initialSublevelSet f A.x0) :
    seedMid + βmid₂ ∈ Set.Icc (0 : ℝ) αbar ∧
      (seedMid + βmid₂) + (gap - βmid₂) ≤ αbar ∧
      A k + (seedMid + βmid₂) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0 ∧
      f (A k + (seedMid + βmid₂) • ((‖A.d k‖)⁻¹ • A.d k)) < f A.x0 ∧
      gap - βmid₂ ∈ Set.Ioc (0 : ℝ) (δloc / 2) ∧
      (∃ η > 0, ∀ q ∈ Set.Ioc (0 : ℝ) (min (gap - βmid₂) η),
        A k + ((seedMid + βmid₂) + q) • ((‖A.d k‖)⁻¹ • A.d k) ∈
          initialSublevelSet f A.x0) ∧
      A k + ((seedMid + βmid₂) + (gap - βmid₂)) • ((‖A.d k‖)⁻¹ • A.d k) ∉
        initialSublevelSet f A.x0 := by
  let u : E := (‖A.d k‖)⁻¹ • A.d k
  have hβmid₂_pos : 0 < βmid₂ := by
    -- The midpoint sits strictly to the right of `τ₂ / 2`, hence in particular it is positive.
    have hτ₂_half_lt_beta : τ₂ / 2 < βmid₂ := lt_of_le_of_lt (le_max_left _ _) hβmid₂.1
    linarith [hτ₂.1]
  have hβmid₂_lt_gap : βmid₂ < gap := by
    -- The equality branch identifies the second bad-time endpoint with the cap `gap`.
    simpa [hτ₂_eq_cap] using hβmid₂.2
  have hseedMid_beta_mem : seedMid + βmid₂ ∈ Set.Icc (0 : ℝ) αbar := by
    -- The reseeded midpoint stays inside the same admissible `αbar`-segment.
    refine ⟨add_nonneg hseedMid.1 hβmid₂_pos.le, ?_⟩
    linarith [hseedMid_cap_le_alpha, hβmid₂_lt_gap.le]
  have hresidual_gap :
      gap - βmid₂ ∈ Set.Ioc (0 : ℝ) (δloc / 2) := by
    -- The midpoint residual span is the smaller half-radius cap produced by the equality branch.
    have hshort : τ₂ - βmid₂ ∈ Set.Ioo (0 : ℝ) (δloc / 2) :=
      midpointResidualGap_mem_shortCap hβmid₂
    refine ⟨?_, ?_⟩
    · simpa [hτ₂_eq_cap] using hshort.1
    · simpa [hτ₂_eq_cap] using hshort.2.le
  have hseedMid_beta_cap_le_alpha : (seedMid + βmid₂) + (gap - βmid₂) ≤ αbar := by
    -- The reseeded cap still lands at the original absolute endpoint `seedMid + gap`.
    have hrewrite : (seedMid + βmid₂) + (gap - βmid₂) = seedMid + gap := by
      ring
    rw [hrewrite]
    exact hseedMid_cap_le_alpha
  have hη₂_extend0 :
      ∀ t ∈ Set.Ioc βmid₂ (min gap (βmid₂ + η₂)),
        A k + ((seedMid + 0) + t) • u ∈ initialSublevelSet f A.x0 := by
    intro t ht
    simpa [u, add_assoc, add_left_comm, add_comm] using hη₂_extend t ht
  have hreseeded_local :
      ∃ η > 0, ∀ q ∈ Set.Ioc (0 : ℝ) (min (gap - βmid₂) η),
        A k + ((seedMid + βmid₂) + q) • u ∈ initialSublevelSet f A.x0 := by
    -- Translate the midpoint-seeded neighborhood to the reseeded local coordinate at `βmid₂`.
    refine ⟨η₂, hη₂_pos, ?_⟩
    intro q hq
    simpa [u, add_assoc, add_left_comm, add_comm] using
      postMidpointNeighborhoodToLocalSeed
        (A := A) (k := k) (γ := seedMid) (β := 0) (τ := gap) (βmid := βmid₂)
        (cap := gap) (ηmid := η₂) (le_rfl : gap ≤ gap) hη₂_extend0 q hq
  have hendpoint_bad_reseeded :
      A k + ((seedMid + βmid₂) + (gap - βmid₂)) • u ∉ initialSublevelSet f A.x0 := by
    -- The bad absolute endpoint is unchanged after the reseeding rewrite.
    have hrewrite : (seedMid + βmid₂) + (gap - βmid₂) = seedMid + gap := by
      ring
    simpa [u, hrewrite, add_assoc, add_left_comm, add_comm] using hendpoint_bad
  refine ⟨hseedMid_beta_mem, hseedMid_beta_cap_le_alpha, ?_, ?_, hresidual_gap,
    hreseeded_local, hendpoint_bad_reseeded⟩
  · -- The midpoint package already certifies the reseeded base point itself.
    simpa [u, add_assoc, add_left_comm, add_comm] using hβmid₂_prefix βmid₂ ⟨hβmid₂_pos.le, le_rfl⟩
  · -- The midpoint strict slack becomes the strict slack of the reseeded seed.
    simpa [u, add_assoc, add_left_comm, add_comm] using hβmid₂_lt_initial

/-- Helper for Chapter02 Theorem 2.5.4: the equality branch reseeding can be repackaged as a
strictly smaller bad-cap package with the same bad absolute endpoint. -/
lemma strictSlackEqCapCreatesSmallerBadCapPackage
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
    {seedMid gap δloc τ₂ βmid₂ η₂ : ℝ}
    (hδloc_pos : 0 < δloc)
    (hδloc_spec :
      ∀ ⦃y z : E⦄,
        y ∈ initialSublevelSet f A.x0 →
        z ∈ initialSublevelSet f A.x0 →
        dist y z ≤ δloc →
        ‖g y - g z‖ ≤ (ε * Real.sin μ) / 4)
    (hseedMid : seedMid ∈ Set.Icc (0 : ℝ) αbar)
    (hseedMid_cap_le_alpha : seedMid + gap ≤ αbar)
    (hseedMid_mem :
      A k + seedMid • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0)
    (hseedMid_lt_initial :
      f (A k + seedMid • ((‖A.d k‖)⁻¹ • A.d k)) < f A.x0)
    (hgap : gap ∈ Set.Ioc (0 : ℝ) (δloc / 2))
    (hτ₂ : τ₂ ∈ Set.Ioc (0 : ℝ) gap)
    (hτ₂_eq_cap : τ₂ = gap)
    (hβmid₂ : βmid₂ ∈ Set.Ioo (max (τ₂ / 2) (τ₂ - δloc / 2)) τ₂)
    (hβmid₂_prefix :
      ∀ t ∈ Set.Icc (0 : ℝ) βmid₂,
        A k + (seedMid + t) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0)
    (hβmid₂_lt_initial :
      f (A k + (seedMid + βmid₂) • ((‖A.d k‖)⁻¹ • A.d k)) < f A.x0)
    (hη₂_pos : 0 < η₂)
    (hη₂_extend :
      ∀ t ∈ Set.Ioc βmid₂ (min gap (βmid₂ + η₂)),
        A k + (seedMid + t) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0)
    (hendpoint_bad :
      A k + (seedMid + gap) • ((‖A.d k‖)⁻¹ • A.d k) ∉ initialSublevelSet f A.x0) :
    ∃ seed' gap',
      seed' ∈ Set.Icc (0 : ℝ) αbar ∧
      seedMid < seed' ∧
      gap' < gap ∧
      seed' + gap' = seedMid + gap ∧
      seed' + gap' ≤ αbar ∧
      A k + seed' • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0 ∧
      f (A k + seed' • ((‖A.d k‖)⁻¹ • A.d k)) < f A.x0 ∧
      gap' ∈ Set.Ioc (0 : ℝ) (δloc / 2) ∧
      (∃ η > 0, ∀ q ∈ Set.Ioc (0 : ℝ) (min gap' η),
        A k + (seed' + q) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0) ∧
      A k + (seed' + gap') • ((‖A.d k‖)⁻¹ • A.d k) ∉ initialSublevelSet f A.x0 := by
  obtain ⟨hseedReseeded, hcapReseeded, hseedReseeded_mem, hseedReseeded_lt_initial,
      hgapReseeded, hseedReseeded_local, htargetBadReseeded⟩ :=
    reseededBadCapDataOfEqCapCase
      A μ αbar ε hε hRule h_hasGradient h_gradUniform hμ h_angle hgrad_ne hεpos
      hαbar_spec
      hkε hδloc_pos hδloc_spec hseedMid hseedMid_cap_le_alpha hseedMid_mem
      hseedMid_lt_initial hgap hτ₂ hτ₂_eq_cap hβmid₂ hβmid₂_prefix
      hβmid₂_lt_initial hη₂_pos hη₂_extend hendpoint_bad
  have hβmid₂_pos : 0 < βmid₂ := by
    -- The equality-branch midpoint remains strictly to the right of the reseeded base point.
    have hτ₂_half_lt_beta : τ₂ / 2 < βmid₂ := lt_of_le_of_lt (le_max_left _ _) hβmid₂.1
    linarith [hτ₂.1]
  refine ⟨seedMid + βmid₂, gap - βmid₂, hseedReseeded, ?_, ?_, ?_, hcapReseeded,
    hseedReseeded_mem, hseedReseeded_lt_initial, hgapReseeded, hseedReseeded_local,
    htargetBadReseeded⟩
  · -- The reseeded midpoint is strictly later than the original seed.
    linarith
  · -- The residual gap strictly shrinks after removing the positive midpoint offset.
    linarith
  · -- The absolute bad endpoint is unchanged by the reseeding arithmetic.
    ring

/-- Helper for Chapter02 Theorem 2.5.4: translate a seeded local neighborhood
`q ∈ Set.Ioc 0 (min gap η)` into the corresponding absolute-coordinate interval
`s' ∈ Set.Ioc seed (min (seed + gap) (seed + η))`. -/
lemma localSeedNeighborhoodToAbsoluteInterval
    (A : InexactLineSearchMethod f g)
    {k : ℕ}
    {seed gap η : ℝ}
    (hlocal :
      ∀ q ∈ Set.Ioc (0 : ℝ) (min gap η),
        A k + (seed + q) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0) :
    ∀ s' ∈ Set.Ioc seed (min (seed + gap) (seed + η)),
      A k + s' • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0 := by
  intro s' hs'
  have hq :
      s' - seed ∈ Set.Ioc (0 : ℝ) (min gap η) := by
    refine ⟨?_, ?_⟩
    · exact sub_pos.mpr hs'.1
    · refine le_min ?_ ?_
      · have hs'_gap : s' ≤ seed + gap := le_trans hs'.2 (min_le_left _ _)
        linarith
      · have hs'_eta : s' ≤ seed + η := le_trans hs'.2 (min_le_right _ _)
        linarith
  have hs'_rewrite : seed + (s' - seed) = s' := by
    ring
  -- Rewrite the local coordinate back into the requested absolute parameter.
  simpa [hs'_rewrite, add_assoc, add_left_comm, add_comm] using hlocal (s' - seed) hq

/-- Helper for Chapter02 Theorem 2.5.4: if a reseeded smaller bad-cap package has the same bad
absolute endpoint as an outer package, then any strict-left point of the smaller package is an
outer strict-left point after one affine change of coordinates. -/
lemma smallerBadCapPrefixFromOuterPrefix
    (A : InexactLineSearchMethod f g)
    {k : ℕ}
    {seed0 seed1 gap gap1 : ℝ}
    (hleft :
      ∀ q ∈ Set.Icc (0 : ℝ) gap, q < gap →
        A k + (seed0 + q) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0)
    (hseed : seed0 < seed1)
    (hendpoint : seed1 + gap1 = seed0 + gap) :
    ∀ q ∈ Set.Icc (0 : ℝ) gap1, q < gap1 →
      A k + (seed1 + q) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0 := by
  intro q hq hq_lt
  have hshift_nonneg : 0 ≤ seed1 - seed0 := sub_nonneg.mpr hseed.le
  have hshift_eq : seed1 - seed0 = gap - gap1 := by
    -- The shared bad endpoint rewrites the new seed shift as the drop in cap length.
    linarith
  have hq_shift_lt_gap : seed1 - seed0 + q < gap := by
    -- Any strict-left point of the smaller package still lies strictly before the outer cap.
    rw [hshift_eq]
    linarith
  have hq_shift : seed1 - seed0 + q ∈ Set.Icc (0 : ℝ) gap := by
    refine ⟨add_nonneg hshift_nonneg hq.1, hq_shift_lt_gap.le⟩
  have htransport :
      A k + (seed0 + (q + (seed1 - seed0))) • ((‖A.d k‖)⁻¹ • A.d k) ∈
        initialSublevelSet f A.x0 := by
    simpa [add_assoc, add_left_comm, add_comm] using
      hleft (seed1 - seed0 + q) hq_shift hq_shift_lt_gap
  have hrewrite : seed0 + (q + (seed1 - seed0)) = seed1 + q := by
    ring
  -- Transport the smaller strict-left point through the outer prefix and rewrite it back.
  simpa [hrewrite] using htransport

/-- Helper for Chapter02 Theorem 2.5.4: a fixed bad endpoint can be repackaged as one strict-good
seed together with its strict-left prefix, one seeded right neighborhood, and the shared bad
endpoint identity `seed + gap = endAbs`. -/
def badSeedPackage
    (A : InexactLineSearchMethod f g)
    {k : ℕ}
    (αbar δloc endAbs seed gap : ℝ) : Prop :=
  seed ∈ Set.Icc (0 : ℝ) αbar ∧
    gap ∈ Set.Ioc (0 : ℝ) (δloc / 2) ∧
    seed + gap = endAbs ∧
    A k + seed • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0 ∧
    f (A k + seed • ((‖A.d k‖)⁻¹ • A.d k)) < f A.x0 ∧
    (∀ q ∈ Set.Icc (0 : ℝ) gap, q < gap →
      A k + (seed + q) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0) ∧
    (∃ η > 0, ∀ q ∈ Set.Ioc (0 : ℝ) (min gap η),
      A k + (seed + q) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0) ∧
    A k + (seed + gap) • ((‖A.d k‖)⁻¹ • A.d k) ∉ initialSublevelSet f A.x0

/-- Helper for Chapter02 Theorem 2.5.4: one fixed-endpoint bad package can be advanced to a
later bad seed with the same endpoint and a strictly smaller residual gap. The strict-inner
first-bad-time branch is discharged immediately, so only the equality branch survives. -/
lemma fixedEndpointAdvanceBadSeedOfEqCapCase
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
    {endAbs δloc seed gap τ βmid ηmid : ℝ}
    (hδloc_pos : 0 < δloc)
    (hδloc_spec :
      ∀ ⦃y z : E⦄,
        y ∈ initialSublevelSet f A.x0 →
        z ∈ initialSublevelSet f A.x0 →
        dist y z ≤ δloc →
        ‖g y - g z‖ ≤ (ε * Real.sin μ) / 4)
    (hendAbs_le_alpha : endAbs ≤ αbar)
    (hseed : seed ∈ Set.Icc (0 : ℝ) αbar)
    (hgap : gap ∈ Set.Ioc (0 : ℝ) (δloc / 2))
    (hendpoint : seed + gap = endAbs)
    (hseed_mem :
      A k + seed • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0)
    (hseed_lt_initial :
      f (A k + seed • ((‖A.d k‖)⁻¹ • A.d k)) < f A.x0)
    (hleft :
      ∀ q ∈ Set.Icc (0 : ℝ) gap, q < gap →
        A k + (seed + q) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0)
    (hτ : τ ∈ Set.Ioc (0 : ℝ) gap)
    (hτ_eq_gap : τ = gap)
    (hβmid : βmid ∈ Set.Ioo (max (τ / 2) (τ - δloc / 2)) τ)
    (hβmid_prefix :
      ∀ t ∈ Set.Icc (0 : ℝ) βmid,
        A k + (seed + t) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0)
    (hβmid_lt_initial :
      f (A k + (seed + βmid) • ((‖A.d k‖)⁻¹ • A.d k)) < f A.x0)
    (hηmid_pos : 0 < ηmid)
    (hηmid_extend :
      ∀ t ∈ Set.Ioc βmid (min gap (βmid + ηmid)),
        A k + (seed + t) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0)
    (hendpoint_bad :
      A k + (seed + gap) • ((‖A.d k‖)⁻¹ • A.d k) ∉ initialSublevelSet f A.x0) :
    ∃ seed' gap',
      badSeedPackage (k := k) A αbar δloc endAbs seed' gap' ∧
      seed < seed' ∧
      gap' < gap ∧
      seed + gap / 2 < seed' := by
  have hgap_half_lt_beta : gap / 2 < βmid := by
    -- The equality-branch midpoint lies strictly to the right of the residual midpoint.
    simpa [hτ_eq_gap] using lt_of_le_of_lt (le_max_left _ _) hβmid.1
  have hβmid_pos : 0 < βmid := by
    linarith [hgap.1, hgap_half_lt_beta]
  obtain ⟨hseedReseeded, hcapReseeded, hseedReseeded_mem, hseedReseeded_lt_initial,
      hgapReseeded, hseedReseeded_local, htargetBadReseeded⟩ :=
    reseededBadCapDataOfEqCapCase
      A μ αbar ε hε hRule h_hasGradient h_gradUniform hμ h_angle hgrad_ne hεpos
      hαbar_spec
      hkε hδloc_pos hδloc_spec hseed
      (by simpa [hendpoint] using hendAbs_le_alpha) hseed_mem hseed_lt_initial hgap hτ
      hτ_eq_gap hβmid hβmid_prefix hβmid_lt_initial hηmid_pos hηmid_extend hendpoint_bad
  refine ⟨seed + βmid, gap - βmid, ?_, ?_, ?_, ?_⟩
  · refine ⟨hseedReseeded, hgapReseeded, ?_, hseedReseeded_mem, hseedReseeded_lt_initial, ?_,
      hseedReseeded_local, htargetBadReseeded⟩
    · -- The reseeded package preserves the same fixed bad endpoint.
      calc
        (seed + βmid) + (gap - βmid) = seed + gap := by ring
        _ = endAbs := hendpoint
    · -- Transport the outer strict-left prefix to the reseeded same-endpoint package.
      intro q hq hq_lt
      exact smallerBadCapPrefixFromOuterPrefix
        (A := A) (k := k) (seed0 := seed) (seed1 := seed + βmid) (gap := gap)
        (gap1 := gap - βmid) hleft (by linarith) (by ring) q hq hq_lt
  · -- The midpoint reseeding step advances the seed strictly to the right.
    linarith
  · -- The residual gap shrinks once the midpoint offset is removed.
    linarith
  · -- Quantitatively, the new seed lies strictly to the right of the remaining midpoint.
    linarith [hgap_half_lt_beta]

/-- Helper for Chapter02 Theorem 2.5.4: one fixed-endpoint bad package can be advanced to a
later bad seed with the same endpoint and a strictly smaller residual gap. The strict-inner
first-bad-time branch is discharged immediately, so only the equality branch survives. -/
lemma fixedEndpointAdvanceBadSeed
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
    {endAbs δloc seed gap : ℝ}
    (hδloc_pos : 0 < δloc)
    (hδloc_spec :
      ∀ ⦃y z : E⦄,
        y ∈ initialSublevelSet f A.x0 →
        z ∈ initialSublevelSet f A.x0 →
        dist y z ≤ δloc →
        ‖g y - g z‖ ≤ (ε * Real.sin μ) / 4)
    (hendAbs_le_alpha : endAbs ≤ αbar)
    (hpkg : badSeedPackage (k := k) A αbar δloc endAbs seed gap) :
    ∃ seed' gap',
      badSeedPackage (k := k) A αbar δloc endAbs seed' gap' ∧
      seed < seed' ∧
      gap' < gap ∧
      seed + gap / 2 < seed' := by
  rcases hpkg with ⟨hseed, hgap, hendpoint, hseed_mem, hseed_lt_initial, hleft, hseed_local,
    hendpoint_bad⟩
  obtain ⟨τ, βmid, hτ, hτ_eq, hleftτ, hτ_not_lt_initial, hβmid, hβmid_prefix,
      hβmid_lt_initial, ηmid, hηmid_pos, hηmid_extend⟩ :=
    seededPrefixFirstBadTimeData
      A μ αbar ε hε hRule h_hasGradient hμ h_angle hgrad_ne hεpos hαbar_spec
      hkε hδloc_pos hδloc_spec hseed (by
        -- The fixed endpoint stays on the admissible short ray.
        simpa [hendpoint] using hendAbs_le_alpha) hseed_mem hseed_lt_initial hgap hseed_local
      hendpoint_bad
  rcases eq_or_lt_of_le hτ.2 with hτ_eq_gap | hτ_lt_gap
  · -- Route correction: isolate the equality branch into its own declaration so the fixed-endpoint
    -- descent proof does not spend one declaration budget on both branches.
    exact fixedEndpointAdvanceBadSeedOfEqCapCase
      A μ αbar ε hε hRule h_hasGradient h_gradUniform hμ h_angle hgrad_ne hεpos
      hαbar_spec hkε hδloc_pos hδloc_spec hendAbs_le_alpha hseed hgap hendpoint
      hseed_mem hseed_lt_initial hleft hτ hτ_eq_gap hβmid hβmid_prefix
      hβmid_lt_initial hηmid_pos hηmid_extend hendpoint_bad
  · exfalso
    have hτ_prefix :
        ∀ t ∈ Set.Icc (0 : ℝ) τ,
          A k + (seed + t) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0 := by
      intro t ht
      -- Every point on the strict-inner branch still lies strictly before the bad cap `gap`.
      exact hleft t ⟨ht.1, le_trans ht.2 hτ_lt_gap.le⟩ (lt_of_le_of_lt ht.2 hτ_lt_gap)
    have hτ_lt_delta : τ < δloc := by
      -- The first-bad-time endpoint remains inside the quarter-gap radius.
      linarith [hτ.2, hgap.2]
    have hτ_lt_initial :
        f (A k + (seed + τ) • ((‖A.d k‖)⁻¹ • A.d k)) < f A.x0 := by
      -- The strict-inner branch would already force strict endpoint slack, contradicting the
      -- defining obstruction of the first-bad-time endpoint.
      exact shiftedGoodPrefixEndpoint_strictSlack_lt_initial
        A μ αbar ε δloc hε hRule h_hasGradient hμ h_angle hgrad_ne hεpos hαbar_spec
        hkε hδloc_spec hseed hseed_mem hseed_lt_initial ⟨hτ.1, hτ_lt_delta⟩ hτ_prefix
    exact hτ_not_lt_initial hτ_lt_initial

/-- Helper for Chapter02 Theorem 2.5.4: a bad-seed package contradicts any proof that its
endpoint already lies in the initial sublevel set. -/
lemma badSeedPackageFalseOfEndpointMem
    (A : InexactLineSearchMethod f g)
    {k : ℕ}
    {αbar δloc endAbs seed gap : ℝ}
    (hpkg : badSeedPackage (k := k) A αbar δloc endAbs seed gap)
    (hendpoint_mem :
      A k + (seed + gap) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0) :
    False := by
  rcases hpkg with ⟨_, _, _, _, _, _, _, hendpoint_nonmem⟩
  -- The package stores exactly the negation of the endpoint membership we are given here.
  exact hendpoint_nonmem hendpoint_mem

/-- Helper for Chapter02 Theorem 2.5.4: a fixed bad-endpoint package plus the ambient endpoint
bound packages exactly the strict-good local seed data needed by the primitive cap bridge. -/
lemma badSeedPackageLocalCapData
    (A : InexactLineSearchMethod f g)
    {k : ℕ}
    {αbar δloc endAbs seed gap : ℝ}
    (hendAbs_le_alpha : endAbs ≤ αbar)
    (hpkg : badSeedPackage (k := k) A αbar δloc endAbs seed gap) :
    seed ∈ Set.Icc (0 : ℝ) αbar ∧
      seed + gap ≤ αbar ∧
      A k + seed • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0 ∧
      f (A k + seed • ((‖A.d k‖)⁻¹ • A.d k)) < f A.x0 ∧
      gap ∈ Set.Ioc (0 : ℝ) (δloc / 2) ∧
      (∃ η > 0, ∀ q ∈ Set.Ioc (0 : ℝ) (min gap η),
        A k + (seed + q) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0) := by
  rcases hpkg with ⟨hseed, hgap, hendpoint, hseed_mem, hseed_lt_initial, _, hseed_local,
    _⟩
  refine ⟨hseed, ?_, hseed_mem, hseed_lt_initial, hgap, hseed_local⟩
  -- Rewrite the absolute endpoint bound back to the seeded short-cap bound.
  simpa [hendpoint] using hendAbs_le_alpha

/-- Helper for Chapter02 Theorem 2.5.4: a bad-seed package with an admissible absolute endpoint
already satisfies the absolute-coordinate setup needed to specialize any earlier fixed-target
half-radius bridge at `endAbs`. -/
lemma badSeedPackageEndpointBridgeSetup
    (A : InexactLineSearchMethod f g)
    {k : ℕ}
    {αbar δloc endAbs seed gap : ℝ}
    (hendAbs_le_alpha : endAbs ≤ αbar)
    (hpkg : badSeedPackage (k := k) A αbar δloc endAbs seed gap) :
    seed ∈ Set.Icc (0 : ℝ) αbar ∧
      seed + gap ≤ αbar ∧
      A k + seed • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0 ∧
      f (A k + seed • ((‖A.d k‖)⁻¹ • A.d k)) < f A.x0 ∧
      gap ∈ Set.Ioc (0 : ℝ) (δloc / 2) ∧
      (∃ η > 0, ∀ s' ∈ Set.Ioc seed (min endAbs (seed + η)),
        A k + s' • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0) ∧
      endAbs ∈ Set.Ioc seed (min endAbs (seed + δloc / 2)) := by
  rcases badSeedPackageLocalCapData (A := A) (k := k) hendAbs_le_alpha hpkg with
    ⟨hseed, hcap_le_alpha, hseed_mem, hseed_lt_initial, hgap, hseed_local⟩
  rcases hseed_local with ⟨η, hη_pos, hη_local⟩
  refine ⟨hseed, hcap_le_alpha, hseed_mem, hseed_lt_initial, hgap, ?_, ?_⟩
  · refine ⟨η, hη_pos, ?_⟩
    intro s' hs'
    rcases hpkg with ⟨_, _, hendpoint, _, _, _, _, _⟩
    have hs'_local : s' ∈ Set.Ioc seed (min (seed + gap) (seed + η)) := by
      simpa [hendpoint] using hs'
    -- Translate the packaged local `q`-neighborhood into absolute coordinates on the ray.
    simpa using
      localSeedNeighborhoodToAbsoluteInterval
        (A := A) (k := k) (seed := seed) (gap := gap) (η := η) hη_local s' hs'_local
  · refine ⟨?_, ?_⟩
    · -- The fixed endpoint lies strictly to the right of the seed because the package gap is
      -- positive.
      rcases hpkg with ⟨_, _, hendpoint, _, _, _, _, _⟩
      linarith [hgap.1, hendpoint]
    · -- The short-cap hypothesis places the endpoint inside the half-radius target interval.
      refine le_min le_rfl ?_
      rcases hpkg with ⟨_, _, hendpoint, _, _, _, _, _⟩
      linarith [hgap.2, hendpoint]

/-- Helper for Chapter02 Theorem 2.5.4: package the shifted local-seed data at the strict-good
interior point `seedAbs + β` for one fixed target `t`. This isolates the arithmetic rewrite from
absolute coordinates to the local coordinate `r = t - β`. -/
lemma shiftedStrictGoodSeedTargetData
    (A : InexactLineSearchMethod f g)
    {k : ℕ}
    {αbar seedAbs gap β t δloc : ℝ}
    (hseedAbs : seedAbs ∈ Set.Icc (0 : ℝ) αbar)
    (hcap_le_alpha : seedAbs + gap ≤ αbar)
    (hβ_open : β ∈ Set.Ioo (0 : ℝ) gap)
    (hβ_prefix :
      ∀ q ∈ Set.Icc (0 : ℝ) β,
        A k + (seedAbs + q) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0)
    (hβ_extend :
      ∃ η > 0, ∀ q ∈ Set.Ioc β (min gap (β + η)),
        A k + (seedAbs + q) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0)
    (ht : t ∈ Set.Ioc β (min gap (β + δloc / 2))) :
    (seedAbs + β) ∈ Set.Icc (0 : ℝ) αbar ∧
      A k + (seedAbs + β) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0 ∧
      t - β ∈ Set.Ioc (0 : ℝ) (min (gap - β) (δloc / 2)) ∧
      ∃ η > 0, ∀ r ∈ Set.Ioc (0 : ℝ) (min (gap - β) η),
        A k + ((seedAbs + β) + r) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- The shifted strict-good seed still lies on the admissible short-ray segment.
    constructor
    · linarith [hseedAbs.1, hβ_open.1]
    · linarith [hcap_le_alpha, hβ_open.2.le]
  · -- The original verified prefix already contains the shifted seed point itself.
    exact hβ_prefix β ⟨hβ_open.1.le, le_rfl⟩
  · -- Rewrite the fixed target into the local coordinate system anchored at `β`.
    refine ⟨by linarith [ht.1], le_min ?_ ?_⟩
    · have ht_le_gap : t ≤ gap := le_trans ht.2 (min_le_left _ _)
      linarith
    · have ht_le_shift : t ≤ β + δloc / 2 := le_trans ht.2 (min_le_right _ _)
      linarith
  · rcases hβ_extend with ⟨η, hη_pos, hη_extend⟩
    refine ⟨η, hη_pos, ?_⟩
    intro r hr
    have hr_abs : β + r ∈ Set.Ioc β (min gap (β + η)) := by
      refine ⟨by linarith [hr.1], le_min ?_ ?_⟩
      · have hr_le_gap : r ≤ gap - β := le_trans hr.2 (min_le_left _ _)
        linarith
      · have hr_le_eta : r ≤ η := le_trans hr.2 (min_le_right _ _)
        linarith
    -- Rewrite the local shifted parameter back into the original absolute coordinate `β + r`.
    simpa [add_assoc, add_left_comm, add_comm] using hη_extend (β + r) hr_abs

/-- Helper for Chapter02 Theorem 2.5.4: if the midpoint endpoint `τ` were still inside the
initial sublevel set, the verified left prefix would force strict endpoint slack there as well,
contradicting the midpoint obstruction `hτ_not_lt_initial`. -/
lemma midpointEndpointNonmemOfNonStrictSlack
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
    {seedAbs β τ : ℝ}
    (hseedβ : (seedAbs + β) ∈ Set.Icc (0 : ℝ) αbar)
    (hseedβ_mem :
      A k + (seedAbs + β) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0)
    (hβ_lt_initial :
      f (A k + (seedAbs + β) • ((‖A.d k‖)⁻¹ • A.d k)) < f A.x0)
    (hτ_open : τ ∈ Set.Ioo (0 : ℝ) δloc)
    (hleft :
      ∀ q ∈ Set.Icc (0 : ℝ) τ, q < τ →
        A k + ((seedAbs + β) + q) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0)
    (hτ_not_lt_initial :
      ¬ f (A k + ((seedAbs + β) + τ) • ((‖A.d k‖)⁻¹ • A.d k)) < f A.x0) :
    A k + ((seedAbs + β) + τ) • ((‖A.d k‖)⁻¹ • A.d k) ∉ initialSublevelSet f A.x0 := by
  intro hτ_mem
  have hτ_prefix :
      ∀ q ∈ Set.Icc (0 : ℝ) τ,
        A k + ((seedAbs + β) + q) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0 := by
    intro q hq
    -- The strict-left prefix already covers every point before `τ`, and the assumed endpoint
    -- membership closes the endpoint case itself.
    rcases eq_or_lt_of_le hq.2 with hq_eq | hq_lt
    · simpa [hq_eq] using hτ_mem
    · exact hleft q hq hq_lt
  have hτ_lt_initial :
      f (A k + ((seedAbs + β) + τ) • ((‖A.d k‖)⁻¹ • A.d k)) < f A.x0 := by
    -- Once the whole prefix up to `τ` lies in the initial sublevel set, the strict-good seed at
    -- `seedAbs + β` transfers its strict slack to the endpoint `τ`.
    exact shiftedGoodPrefixEndpoint_strictSlack_lt_initial
      A μ αbar ε δloc hε hRule h_hasGradient hμ h_angle hgrad_ne hεpos hαbar_spec
      hkε hδloc_spec hseedβ hseedβ_mem hβ_lt_initial hτ_open hτ_prefix
  exact hτ_not_lt_initial hτ_lt_initial

/-- Helper for Chapter02 Theorem 2.5.4: once the midpoint endpoint `τ` is known to be outside
the initial sublevel set, the midpoint data can be repackaged as one fixed-endpoint bad-seed
package with seed `seedAbs + β` and endpoint `(seedAbs + β) + τ`. -/
lemma midpointTauBadSeedPackage
    (A : InexactLineSearchMethod f g)
    {k : ℕ}
    {αbar δloc seedAbs β τ : ℝ}
    (hseedβ : (seedAbs + β) ∈ Set.Icc (0 : ℝ) αbar)
    (hseedβ_mem :
      A k + (seedAbs + β) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0)
    (hβ_lt_initial :
      f (A k + (seedAbs + β) • ((‖A.d k‖)⁻¹ • A.d k)) < f A.x0)
    (hτ_short : τ ∈ Set.Ioc (0 : ℝ) (δloc / 2))
    (hleft :
      ∀ q ∈ Set.Icc (0 : ℝ) τ, q < τ →
        A k + ((seedAbs + β) + q) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0)
    (hseedβ_local :
      ∃ η > 0, ∀ q ∈ Set.Ioc (0 : ℝ) (min τ η),
        A k + ((seedAbs + β) + q) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0)
    (hendpoint_nonmem :
      A k + ((seedAbs + β) + τ) • ((‖A.d k‖)⁻¹ • A.d k) ∉ initialSublevelSet f A.x0) :
    badSeedPackage (k := k) A αbar δloc (((seedAbs + β) + τ)) (seedAbs + β) τ := by
  refine ⟨hseedβ, hτ_short, by ring, hseedβ_mem, hβ_lt_initial, hleft, hseedβ_local,
    ?_⟩
  -- The packaged fixed endpoint is exactly the original midpoint endpoint.
  simpa [add_assoc] using hendpoint_nonmem

/-- Helper for Chapter02 Theorem 2.5.4: once the second first-bad-time branch has already been
reduced to its reseeded local data, that data should be repackaged as the canonical fixed-endpoint
bad-seed package used by the remaining contradiction step. -/
lemma secondEqCapEndpointPackage
    (A : InexactLineSearchMethod f g)
    {k : ℕ}
    {αbar δloc seedMid τ₂ : ℝ}
    (hseedMid : seedMid ∈ Set.Icc (0 : ℝ) αbar)
    (hseedMid_mem :
      A k + seedMid • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0)
    (hseedMid_lt_initial :
      f (A k + seedMid • ((‖A.d k‖)⁻¹ • A.d k)) < f A.x0)
    (hτ₂_short : τ₂ ∈ Set.Ioc (0 : ℝ) (δloc / 2))
    (hleft₂ :
      ∀ q ∈ Set.Icc (0 : ℝ) τ₂, q < τ₂ →
        A k + (seedMid + q) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0)
    (hpost_seed₂ :
      ∃ η > 0, ∀ q ∈ Set.Ioc (0 : ℝ) (min τ₂ η),
        A k + (seedMid + q) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0)
    (hendpoint₂_bad :
      A k + (seedMid + τ₂) • ((‖A.d k‖)⁻¹ • A.d k) ∉ initialSublevelSet f A.x0) :
    badSeedPackage (k := k) A αbar δloc (seedMid + τ₂) seedMid τ₂ := by
  -- The equality-branch data already match the fixed-endpoint bad-seed package interface.
  have hseedMid_zero : seedMid + (0 : ℝ) ∈ Set.Icc (0 : ℝ) αbar := by
    simpa using hseedMid
  have hseedMid_zero_mem :
      A k + (seedMid + (0 : ℝ)) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0 := by
    simpa using hseedMid_mem
  have hseedMid_zero_lt_initial :
      f (A k + (seedMid + (0 : ℝ)) • ((‖A.d k‖)⁻¹ • A.d k)) < f A.x0 := by
    simpa using hseedMid_lt_initial
  have hleft₂_zero :
      ∀ q ∈ Set.Icc (0 : ℝ) τ₂, q < τ₂ →
        A k + ((seedMid + (0 : ℝ)) + q) • ((‖A.d k‖)⁻¹ • A.d k) ∈
          initialSublevelSet f A.x0 := by
    intro q hq hq_lt
    simpa [add_assoc] using hleft₂ q hq hq_lt
  have hpost_seed₂_zero :
      ∃ η > 0, ∀ q ∈ Set.Ioc (0 : ℝ) (min τ₂ η),
        A k + ((seedMid + (0 : ℝ)) + q) • ((‖A.d k‖)⁻¹ • A.d k) ∈
          initialSublevelSet f A.x0 := by
    rcases hpost_seed₂ with ⟨η, hη_pos, hη_mem⟩
    refine ⟨η, hη_pos, ?_⟩
    intro q hq
    simpa [add_assoc] using hη_mem q hq
  have hendpoint₂_bad_zero :
      A k + ((seedMid + (0 : ℝ)) + τ₂) • ((‖A.d k‖)⁻¹ • A.d k) ∉
        initialSublevelSet f A.x0 := by
    simpa [add_assoc] using hendpoint₂_bad
  simpa [add_assoc] using
    midpointTauBadSeedPackage
      (A := A) (k := k) (seedAbs := seedMid) (β := 0) (τ := τ₂)
      (hseedβ := hseedMid_zero) (hseedβ_mem := hseedMid_zero_mem)
      (hβ_lt_initial := hseedMid_zero_lt_initial) (hτ_short := hτ₂_short)
      (hleft := hleft₂_zero) (hseedβ_local := hpost_seed₂_zero) hendpoint₂_bad_zero

/-- Helper for Chapter02 Theorem 2.5.4: every fixed-endpoint bad package induces the earlier
shifted good-prefix `sSup` data on the local ray rooted at its seed. -/
lemma fixedEndpointShiftedSupData
    (A : InexactLineSearchMethod f g)
    {k : ℕ}
    {αbar δloc endAbs seed gap : ℝ}
    (hpkg : badSeedPackage (k := k) A αbar δloc endAbs seed gap) :
    ∃ τ ∈ Set.Ioc (0 : ℝ) gap,
      τ = sSup {β : ℝ | β ∈ Set.Icc (0 : ℝ) gap ∧
        ∀ t ∈ Set.Icc (0 : ℝ) β,
          A k + (seed + t) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0} ∧
      ∀ t ∈ Set.Icc (0 : ℝ) τ, t < τ →
        A k + (seed + t) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0 := by
  rcases hpkg with ⟨_, hgap, _, hseed_mem, _, _, hseed_local, _⟩
  have hzero :
      A k + (seed + (0 : ℝ)) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0 := by
    simpa using hseed_mem
  -- Reuse the generic shifted-prefix supremum package on the concrete local ray `q ↦ seed + q`.
  simpa using
    shiftedGoodPrefixSupData
      (f := f) (x0 := A.x0)
      (ray := fun q : ℝ ↦
        A k + (seed + q) • ((‖A.d k‖)⁻¹ • A.d k))
      hzero hgap.1 hseed_local

/-- Helper for Chapter02 Theorem 2.5.4: the shifted good-prefix supremum attached to a fixed bad
endpoint can itself be repackaged as a canonical first-bad-time bad package. -/
lemma fixedEndpointSupFirstBadPackage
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
    {endAbs δloc seed gap : ℝ}
    (hδloc_pos : 0 < δloc)
    (hδloc_spec :
      ∀ ⦃y z : E⦄,
        y ∈ initialSublevelSet f A.x0 →
        z ∈ initialSublevelSet f A.x0 →
        dist y z ≤ δloc →
        ‖g y - g z‖ ≤ (ε * Real.sin μ) / 4)
    (hendAbs_le_alpha : endAbs ≤ αbar)
    (hpkg : badSeedPackage (k := k) A αbar δloc endAbs seed gap) :
    ∃ τ ∈ Set.Ioc (0 : ℝ) gap,
      τ = sSup {β : ℝ | β ∈ Set.Icc (0 : ℝ) gap ∧
        ∀ t ∈ Set.Icc (0 : ℝ) β,
          A k + (seed + t) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0} ∧
      (∀ t ∈ Set.Icc (0 : ℝ) τ, t < τ →
        A k + (seed + t) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0) ∧
      ¬ f (A k + (seed + τ) • ((‖A.d k‖)⁻¹ • A.d k)) < f A.x0 ∧
      badSeedPackage (k := k) A αbar δloc (seed + τ) seed τ := by
  rcases fixedEndpointShiftedSupData (A := A) (k := k) (hpkg := hpkg) with
    ⟨τ, hτ, hτ_eq, hleftτ⟩
  rcases hpkg with ⟨hseed, hgap, hendpoint, hseed_mem, hseed_lt_initial, hleft_gap, hseed_local,
    hendpoint_bad⟩
  have htarget_abs :
      endAbs ∈ Set.Ioc seed (min αbar (seed + δloc)) := by
    constructor
    · -- The shared bad endpoint lies strictly to the right of the seed because the gap is positive.
      linarith [hgap.1, hendpoint]
    · -- The endpoint stays inside both the admissible short ray and the local quarter-gap bound.
      refine le_min hendAbs_le_alpha ?_
      linarith [hgap.2, hendpoint]
  have hτ_abs : τ ∈ Set.Ioc (0 : ℝ) (endAbs - seed) := by
    -- Rewrite the fixed endpoint back to the local shifted cap used by the bad package.
    have htarget_gap : endAbs - seed = gap := by
      linarith [hendpoint]
    simpa [htarget_gap] using hτ
  have hτ_eq_abs :
      τ = sSup {β : ℝ | β ∈ Set.Icc (0 : ℝ) (endAbs - seed) ∧
        ∀ t ∈ Set.Icc (0 : ℝ) β,
          A k + (seed + t) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0} := by
    have htarget_gap : endAbs - seed = gap := by
      linarith [hendpoint]
    simpa [htarget_gap] using hτ_eq
  have hτ_not_lt_initial :
      ¬ f (A k + (seed + τ) • ((‖A.d k‖)⁻¹ • A.d k)) < f A.x0 := by
    -- The original bad endpoint blocks the shifted `sSup` endpoint from already having strict slack.
    exact shiftedGoodPrefixEndpoint_not_lt_initial
      A μ αbar ε hε hRule h_hasGradient hμ h_angle hgrad_ne hεpos hαbar_spec
      hkε hseed hseed_mem (le_rfl : αbar ≤ αbar) htarget_abs hτ_abs hτ_eq_abs hleftτ <| by
        simpa [hendpoint] using hendpoint_bad
  have hτ_open : τ ∈ Set.Ioo (0 : ℝ) δloc := by
    -- The first-bad-time endpoint still lies inside the local quarter-gap window.
    refine ⟨hτ.1, ?_⟩
    linarith [hτ.2, hgap.2, hδloc_pos]
  have hseed_zero : seed + (0 : ℝ) ∈ Set.Icc (0 : ℝ) αbar := by
    simpa using hseed
  have hseed_zero_mem :
      A k + (seed + (0 : ℝ)) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0 := by
    simpa using hseed_mem
  have hseed_zero_lt_initial :
      f (A k + (seed + (0 : ℝ)) • ((‖A.d k‖)⁻¹ • A.d k)) < f A.x0 := by
    simpa using hseed_lt_initial
  have hτ_nonmem :
      A k + (seed + τ) • ((‖A.d k‖)⁻¹ • A.d k) ∉ initialSublevelSet f A.x0 := by
    -- Endpoint membership would force strict endpoint slack, contradicting the `sSup` obstruction.
    have hτ_nonmem_zero :
        A k + ((seed + (0 : ℝ)) + τ) • ((‖A.d k‖)⁻¹ • A.d k) ∉ initialSublevelSet f A.x0 := by
      exact midpointEndpointNonmemOfNonStrictSlack
        A μ αbar ε δloc hε hRule h_hasGradient hμ h_angle hgrad_ne hεpos hαbar_spec
        hkε hδloc_spec hseed_zero hseed_zero_mem hseed_zero_lt_initial hτ_open
        (by
          intro q hq hq_lt
          simpa [add_assoc] using hleftτ q hq hq_lt)
        (by simpa [add_assoc] using hτ_not_lt_initial)
    simpa [add_assoc] using hτ_nonmem_zero
  refine ⟨τ, hτ, hτ_eq, hleftτ, hτ_not_lt_initial, ?_⟩
  -- Package the shifted `sSup` endpoint as the earlier fixed-endpoint bad-seed object.
  simpa [add_assoc] using
    midpointTauBadSeedPackage
      (A := A) (k := k) (seedAbs := seed) (β := 0) (τ := τ)
      (hseedβ := by simpa using hseed)
      (hseedβ_mem := by simpa using hseed_mem)
      (hβ_lt_initial := by simpa using hseed_lt_initial)
      (hτ_short := by
        refine ⟨hτ.1, ?_⟩
        linarith [hτ.2, hgap.2])
      (hleft := by
        intro q hq hq_lt
        simpa [add_assoc] using hleftτ q hq hq_lt)
      (hseedβ_local := by
        rcases hseed_local with ⟨η, hη_pos, hη_mem⟩
        refine ⟨η, hη_pos, ?_⟩
        intro q hq
        have hq_gap : q ∈ Set.Ioc (0 : ℝ) (min gap η) := by
          refine ⟨hq.1, le_min ?_ ?_⟩
          · exact le_trans (le_trans hq.2 (min_le_left _ _)) hτ.2
          · exact le_trans hq.2 (min_le_right _ _)
        simpa [add_assoc] using hη_mem q hq_gap)
      (by simpa [add_assoc] using hτ_nonmem)

end Theorem254
