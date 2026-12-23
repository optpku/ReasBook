/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter02.Theorem_2_5_4.SeededBadTimeCore
import SunYuanOptimizationTheoryMethods.Chapter02.Theorem_2_5_4.StrictGoodSeedBridgeCore
import SunYuanOptimizationTheoryMethods.Chapter02.Theorem_2_5_4.FixedEndpointContradictionCore

open Filter Convex

section Theorem254

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {f : E → ℝ}
variable {g : E → E}

/-- Helper for Chapter02 Theorem 2.5.4: if the inner first-bad-time extracted from a fixed-endpoint
bad package lands strictly before the outer first-bad suffix endpoint, then the outer verified
prefix already forces strict slack there and yields an immediate contradiction. -/
lemma nestedBadPackageStrictBranchFalse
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
    {seedAbs τ σ : ℝ}
    (hseedAbs : seedAbs ∈ Set.Icc (0 : ℝ) αbar)
    (hseed_mem :
      A k + seedAbs • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0)
    (hseed_lt_initial :
      f (A k + seedAbs • ((‖A.d k‖)⁻¹ • A.d k)) < f A.x0)
    (hτ_short : τ ∈ Set.Ioc (0 : ℝ) (δloc / 2))
    (hleft :
      ∀ q ∈ Set.Icc (0 : ℝ) τ, q < τ →
        A k + (seedAbs + q) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0)
    (hσ : σ ∈ Set.Ioo (0 : ℝ) τ)
    (hσ_not_lt_initial :
      ¬ f (A k + (seedAbs + σ) • ((‖A.d k‖)⁻¹ • A.d k)) < f A.x0) :
    False := by
  have hσ_prefix :
      ∀ q ∈ Set.Icc (0 : ℝ) σ,
        A k + (seedAbs + q) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0 := by
    intro q hq
    -- Every point before the inner first-bad time still lies on the original verified prefix.
    exact hleft q ⟨hq.1, hq.2.trans hσ.2.le⟩ (lt_of_le_of_lt hq.2 hσ.2)
  have hσ_lt_delta : σ < δloc := by
    -- The outer first-bad suffix endpoint is already inside the half-radius cap.
    have hδloc_pos : 0 < δloc := by
      linarith [hτ_short.1, hτ_short.2]
    have hσ_lt_half : σ < δloc / 2 := lt_of_lt_of_le hσ.2 hτ_short.2
    linarith
  have hσ_lt_initial :
      f (A k + (seedAbs + σ) • ((‖A.d k‖)⁻¹ • A.d k)) < f A.x0 := by
    -- The strict-good base value transports strict slack across the whole inner verified prefix.
    exact shiftedGoodPrefixEndpoint_strictSlack_lt_initial
      A μ αbar ε δloc hε hRule h_hasGradient hμ h_angle hgrad_ne hεpos hαbar_spec
      hkε hδloc_spec hseedAbs hseed_mem hseed_lt_initial ⟨hσ.1, hσ_lt_delta⟩ hσ_prefix
  exact hσ_not_lt_initial hσ_lt_initial

/-- Helper for Chapter02 Theorem 2.5.4: the unresolved fixed-endpoint equality branch should be
handled directly on the original absolute ray, without re-entering the later midpoint owner
cycle. -/
lemma firstBadTimeMidpointData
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
    {seedAbs τ δloc : ℝ}
    (hδloc_pos : 0 < δloc)
    (hδloc_spec :
      ∀ ⦃y z : E⦄,
        y ∈ initialSublevelSet f A.x0 →
        z ∈ initialSublevelSet f A.x0 →
        dist y z ≤ δloc →
        ‖g y - g z‖ ≤ (ε * Real.sin μ) / 4)
    (hseedAbs : seedAbs ∈ Set.Icc (0 : ℝ) αbar)
    (hτ_endpoint_le_alpha : seedAbs + τ ≤ αbar)
    (hseed_mem :
      A k + seedAbs • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0)
    (hseed_lt_initial :
      f (A k + seedAbs • ((‖A.d k‖)⁻¹ • A.d k)) < f A.x0)
    (hτ_short : τ ∈ Set.Ioc (0 : ℝ) (δloc / 2))
    (hτ_eq :
      τ = sSup {β : ℝ | β ∈ Set.Icc (0 : ℝ) τ ∧
        ∀ t ∈ Set.Icc (0 : ℝ) β,
          A k + (seedAbs + t) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0})
    (hpkgτ : badSeedPackage (k := k) A αbar δloc (seedAbs + τ) seedAbs τ) :
    ∃ βmid ηmid,
      βmid ∈ Set.Ioo (max (τ / 2) (τ - δloc / 2)) τ ∧
      (∀ t ∈ Set.Icc (0 : ℝ) βmid,
        A k + (seedAbs + t) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0) ∧
      f (A k + (seedAbs + βmid) • ((‖A.d k‖)⁻¹ • A.d k)) < f A.x0 ∧
      0 < ηmid ∧
      (∀ t ∈ Set.Ioc βmid (min τ (βmid + ηmid)),
        A k + (seedAbs + t) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0) := by
  rcases hpkgτ with ⟨_, _, _, _, _, _, hseed_local, hendpoint_bad⟩
  obtain ⟨τ', βmid, hτ', hτ'_eq, _, _, hβmid, hβmid_prefix, hβmid_lt_initial,
      ηmid, hηmid_pos, hηmid_extend⟩ :=
    seededPrefixFirstBadTimeData
      A μ αbar ε hε hRule h_hasGradient hμ h_angle hgrad_ne hεpos hαbar_spec
      hkε hδloc_pos hδloc_spec hseedAbs hτ_endpoint_le_alpha hseed_mem hseed_lt_initial
      hτ_short hseed_local hendpoint_bad
  have hτ'_eq_tau : τ' = τ := by
    rw [hτ'_eq, ← hτ_eq]
  -- Route correction: normalize the first-bad-time package back to the original endpoint `τ`
  -- before extracting the midpoint data needed for the remaining endpoint-membership owner.
  subst hτ'_eq_tau
  exact ⟨βmid, ηmid, hβmid, hβmid_prefix, hβmid_lt_initial, hηmid_pos, hηmid_extend⟩

/-- Helper for Chapter02 Theorem 2.5.4: the midpoint extracted from the original-ray first-bad
time data packages the reseeded strict-good seed and the fixed target `seedAbs + τ` into the
local-coordinate setup expected by any earlier endpoint bridge. -/
lemma firstBadTimeMidpointTargetData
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
    {seedAbs τ δloc βmid ηmid : ℝ}
    (hδloc_pos : 0 < δloc)
    (hδloc_spec :
      ∀ ⦃y z : E⦄,
        y ∈ initialSublevelSet f A.x0 →
        z ∈ initialSublevelSet f A.x0 →
        dist y z ≤ δloc →
        ‖g y - g z‖ ≤ (ε * Real.sin μ) / 4)
    (hseedAbs : seedAbs ∈ Set.Icc (0 : ℝ) αbar)
    (hτ_endpoint_le_alpha : seedAbs + τ ≤ αbar)
    (hβmid : βmid ∈ Set.Ioo (max (τ / 2) (τ - δloc / 2)) τ)
    (hβmid_prefix :
      ∀ t ∈ Set.Icc (0 : ℝ) βmid,
        A k + (seedAbs + t) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0)
    (hβmid_lt_initial :
      f (A k + (seedAbs + βmid) • ((‖A.d k‖)⁻¹ • A.d k)) < f A.x0)
    (hηmid_pos : 0 < ηmid)
    (hηmid_extend :
      ∀ t ∈ Set.Ioc βmid (min τ (βmid + ηmid)),
        A k + (seedAbs + t) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0) :
    (seedAbs + βmid) ∈ Set.Icc (0 : ℝ) αbar ∧
      A k + (seedAbs + βmid) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0 ∧
      τ - βmid ∈ Set.Ioc (0 : ℝ) (min (τ - βmid) (δloc / 2)) ∧
      (∃ η > 0, ∀ q ∈ Set.Ioc (0 : ℝ) (min (τ - βmid) η),
        A k + ((seedAbs + βmid) + q) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0) := by
  have hβmid_open : βmid ∈ Set.Ioo (0 : ℝ) τ := by
    constructor
    · -- The midpoint lies strictly to the right of `τ / 2`, so it is positive.
      have hτ_half_lt_βmid : τ / 2 < βmid := lt_of_le_of_lt (le_max_left _ _) hβmid.1
      linarith [hτ_half_lt_βmid, hβmid.2]
    · exact hβmid.2
  have hτ_target : τ ∈ Set.Ioc βmid (min τ (βmid + δloc / 2)) := by
    refine ⟨hβmid.2, le_min le_rfl ?_⟩
    -- The midpoint sits to the right of `τ - δloc / 2`, so the fixed target `τ` lies in the admissible local cap.
    have hτ_minus_lt_beta : τ - δloc / 2 < βmid :=
      lt_of_le_of_lt (le_max_right _ _) hβmid.1
    linarith
  -- Repackage the midpoint data at the natural `shiftedStrictGoodSeedTargetData` abstraction layer.
  exact shiftedStrictGoodSeedTargetData
    (A := A) (k := k) (αbar := αbar) (seedAbs := seedAbs) (gap := τ) (β := βmid)
    (t := τ) (δloc := δloc) hseedAbs hτ_endpoint_le_alpha hβmid_open hβmid_prefix
    (by
      refine ⟨ηmid, hηmid_pos, ?_⟩
      intro q hq
      exact hηmid_extend q hq)
    hτ_target

/-- Helper for Chapter02 Theorem 2.5.4: the first-bad-time midpoint data repackage to one
reseeded strict-good local-cap datum at the midpoint seed `seedAbs + βmid`. -/
private lemma midpointSeedReseededCoreData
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
    {seedAbs τ βmid δloc ηmid : ℝ}
    (hδloc_pos : 0 < δloc)
    (hδloc_spec :
      ∀ ⦃y z : E⦄,
        y ∈ initialSublevelSet f A.x0 →
        z ∈ initialSublevelSet f A.x0 →
        dist y z ≤ δloc →
        ‖g y - g z‖ ≤ (ε * Real.sin μ) / 4)
    (hseedAbs : seedAbs ∈ Set.Icc (0 : ℝ) αbar)
    (hτ_endpoint_le_alpha : seedAbs + τ ≤ αbar)
    (hseed_mem :
      A k + seedAbs • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0)
    (hseed_lt_initial :
      f (A k + seedAbs • ((‖A.d k‖)⁻¹ • A.d k)) < f A.x0)
    (hτ_short : τ ∈ Set.Ioc (0 : ℝ) (δloc / 2))
    (hβmid : βmid ∈ Set.Ioo (max (τ / 2) (τ - δloc / 2)) τ)
    (hβmid_prefix :
      ∀ q ∈ Set.Icc (0 : ℝ) βmid,
        A k + (seedAbs + q) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0)
    (hβmid_lt_initial :
      f (A k + (seedAbs + βmid) • ((‖A.d k‖)⁻¹ • A.d k)) < f A.x0)
    (hηmid_pos : 0 < ηmid)
    (hηmid_extend :
      ∀ q ∈ Set.Ioc βmid (min τ (βmid + ηmid)),
        A k + (seedAbs + q) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0) :
    let seedMid' : ℝ := seedAbs + βmid
    seedMid' ∈ Set.Icc (0 : ℝ) αbar ∧
      A k + seedMid' • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0 ∧
      τ - βmid ∈ Set.Ioc (0 : ℝ) (min (τ - βmid) (δloc / 2)) ∧
      (∃ η > 0, ∀ q ∈ Set.Ioc (0 : ℝ) (min (τ - βmid) η),
        A k + (seedMid' + q) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0) := by
  have hβmid_open : βmid ∈ Set.Ioo (0 : ℝ) τ := by
    constructor
    · -- The midpoint lies strictly to the right of `τ / 2`, hence it is positive.
      have hτ_half_lt_βmid : τ / 2 < βmid := lt_of_le_of_lt (le_max_left _ _) hβmid.1
      linarith [hτ_half_lt_βmid, hβmid.2]
    · exact hβmid.2
  have hτ_target : τ ∈ Set.Ioc βmid (min τ (βmid + δloc / 2)) := by
    refine ⟨hβmid.2, le_min le_rfl ?_⟩
    -- The midpoint lies to the right of `τ - δloc / 2`, so `τ` stays inside the local half cap.
    have hτ_minus_lt_beta : τ - δloc / 2 < βmid :=
      lt_of_le_of_lt (le_max_right _ _) hβmid.1
    linarith
  -- Repackage the midpoint data directly at the stable `shiftedStrictGoodSeedTargetData` surface.
  exact shiftedStrictGoodSeedTargetData
    (A := A) (k := k) (αbar := αbar) (seedAbs := seedAbs) (gap := τ) (β := βmid)
    (t := τ) (δloc := δloc) hseedAbs hτ_endpoint_le_alpha hβmid_open hβmid_prefix
    (by
      refine ⟨ηmid, hηmid_pos, ?_⟩
      intro q hq
      exact hηmid_extend q hq)
    hτ_target

/-- Helper for Chapter02 Theorem 2.5.4: the original strict-left prefix transports to the
reseeded local ray rooted at `seedMid' = seedAbs + βmid`. -/
private lemma midpointReseededResidualPrefixCore
    (A : InexactLineSearchMethod f g)
    {k : ℕ}
    {seedAbs seedMid' τ βmid : ℝ}
    (hseedMid'_eq : seedMid' = seedAbs + βmid)
    (hleft :
      ∀ q ∈ Set.Icc (0 : ℝ) τ, q < τ →
        A k + (seedAbs + q) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0)
    (hβmid_nonneg : 0 ≤ βmid) :
    ∀ q ∈ Set.Icc (0 : ℝ) (τ - βmid), q < τ - βmid →
      A k + (seedMid' + q) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0 := by
  intro q hq hq_lt
  have hq_shift_lt : βmid + q < τ := by
    -- The reseeded local strict-left point still lies strictly before the original endpoint.
    linarith
  have hq_shift :
      βmid + q ∈ Set.Icc (0 : ℝ) τ := by
    refine ⟨add_nonneg hβmid_nonneg hq.1, hq_shift_lt.le⟩
  have htransport :
      A k + (seedAbs + (βmid + q)) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0 := by
    -- Reuse the original strict-left prefix at the shifted coordinate.
    exact hleft (βmid + q) hq_shift hq_shift_lt
  have hrewrite : seedMid' + q = seedAbs + (βmid + q) := by
    rw [hseedMid'_eq]
    ring
  -- Normalize the reseeded coordinate back to the original absolute coordinate.
  simpa [hrewrite, add_assoc, add_left_comm, add_comm] using htransport

/-- Helper for Chapter02 Theorem 2.5.4: once the midpoint data are reseeded at `seedMid'`, the
local strict-good data package to one fixed-endpoint bad package at the same absolute endpoint. -/
private lemma midpointReseededBadPackageCore
    (A : InexactLineSearchMethod f g)
    {k : ℕ}
    {αbar δloc seedAbs seedMid' τ βmid : ℝ}
    (hseedMid'_eq : seedMid' = seedAbs + βmid)
    (hseedMid' : seedMid' ∈ Set.Icc (0 : ℝ) αbar)
    (hseedMid'_mem :
      A k + seedMid' • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0)
    (hseedMid'_lt_initial :
      f (A k + seedMid' • ((‖A.d k‖)⁻¹ • A.d k)) < f A.x0)
    (hshort_gap : τ - βmid ∈ Set.Ioc (0 : ℝ) (δloc / 2))
    (hpost_seed :
      ∃ η > 0, ∀ q ∈ Set.Ioc (0 : ℝ) (min (τ - βmid) η),
        A k + (seedMid' + q) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0)
    (hleft :
      ∀ q ∈ Set.Icc (0 : ℝ) τ, q < τ →
        A k + (seedAbs + q) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0)
    (hβmid_nonneg : 0 ≤ βmid)
    (hendpoint_bad :
      A k + (seedMid' + (τ - βmid)) • ((‖A.d k‖)⁻¹ • A.d k) ∉ initialSublevelSet f A.x0) :
    badSeedPackage (k := k) A αbar δloc (seedMid' + (τ - βmid)) seedMid' (τ - βmid) := by
  have hresidual_prefix :
      ∀ q ∈ Set.Icc (0 : ℝ) (τ - βmid), q < τ - βmid →
        A k + (seedMid' + q) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0 := by
    -- Transport the original strict-left prefix to the reseeded local coordinates.
    exact midpointReseededResidualPrefixCore
      (A := A) (k := k) hseedMid'_eq hleft hβmid_nonneg
  -- Package the reseeded strict-good data at the same absolute endpoint.
  exact secondEqCapEndpointPackage
    (A := A) (k := k) hseedMid' hseedMid'_mem hseedMid'_lt_initial hshort_gap
    hresidual_prefix hpost_seed hendpoint_bad

/-- Helper for Chapter02 Theorem 2.5.4: the reseeded bad package stores nonmembership of the
absolute endpoint `seedAbs + τ`. -/
private lemma midpointReseededEndpointNonmemCore
    (A : InexactLineSearchMethod f g)
    {k : ℕ}
    {αbar δloc seedAbs seedMid' τ βmid : ℝ}
    (hseedMid'_eq : seedMid' = seedAbs + βmid)
    (hpkg_reseeded :
      badSeedPackage (k := k) A αbar δloc (seedMid' + (τ - βmid)) seedMid' (τ - βmid)) :
    A k + (seedAbs + τ) • ((‖A.d k‖)⁻¹ • A.d k) ∉ initialSublevelSet f A.x0 := by
  rcases hpkg_reseeded with ⟨_, _, _, _, _, _, _, hendpoint_nonmem⟩
  have hrewrite : seedMid' + (τ - βmid) = seedAbs + τ := by
    -- The reseeded local endpoint is the same absolute endpoint.
    rw [hseedMid'_eq]
    ring
  simpa [hrewrite, add_assoc, add_left_comm, add_comm] using hendpoint_nonmem

/-- Helper for Chapter02 Theorem 2.5.4: endpoint nonmembership rules out strict objective slack
at that same endpoint. -/
private lemma outerEndpointNotLtInitialOfEndpointNonmem
    (A : InexactLineSearchMethod f g)
    {k : ℕ}
    {seedAbs τ : ℝ}
    (hendpoint_nonmem :
      A k + (seedAbs + τ) • ((‖A.d k‖)⁻¹ • A.d k) ∉ initialSublevelSet f A.x0) :
    ¬ f (A k + (seedAbs + τ) • ((‖A.d k‖)⁻¹ • A.d k)) < f A.x0 := by
  intro hlt
  -- Convert the strict inequality into sublevel-set membership and contradict the stored
  -- endpoint nonmembership.
  exact hendpoint_nonmem <| mem_initialSublevelSet.mpr hlt.le

/-- Helper for Chapter02 Theorem 2.5.4: the original outer ray data packages directly as a fixed
bad endpoint once endpoint nonmembership is known. -/
private lemma outerBadSeedPackageOfEndpointNonmem
    (A : InexactLineSearchMethod f g)
    {k : ℕ}
    {αbar δloc seedAbs τ : ℝ}
    (hseedAbs : seedAbs ∈ Set.Icc (0 : ℝ) αbar)
    (hseed_mem :
      A k + seedAbs • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0)
    (hseed_lt_initial :
      f (A k + seedAbs • ((‖A.d k‖)⁻¹ • A.d k)) < f A.x0)
    (hτ_short : τ ∈ Set.Ioc (0 : ℝ) (δloc / 2))
    (hleft :
      ∀ q ∈ Set.Icc (0 : ℝ) τ, q < τ →
        A k + (seedAbs + q) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0)
    (hendpoint_nonmem :
      A k + (seedAbs + τ) • ((‖A.d k‖)⁻¹ • A.d k) ∉ initialSublevelSet f A.x0) :
    badSeedPackage (k := k) A αbar δloc (seedAbs + τ) seedAbs τ := by
  refine ⟨hseedAbs, hτ_short, ?_, hseed_mem, hseed_lt_initial, hleft, ?_, hendpoint_nonmem⟩
  · -- The packaged endpoint is exactly the original outer endpoint.
    ring
  · refine ⟨τ / 2, by linarith [hτ_short.1], ?_⟩
    intro q hq
    -- Restrict the original verified prefix to the smaller local neighborhood `q ≤ τ / 2 < τ`.
    have hq_lt_tau : q < τ := by
      have hq_le_half : q ≤ τ / 2 := le_trans hq.2 (min_le_right _ _)
      linarith [hτ_short.1]
    exact hleft q ⟨hq.1.le, hq_lt_tau.le⟩ hq_lt_tau

/-- Helper for Theorem 2 5 4: a reseeded suffix bad package whose endpoint still lies under the
admissible cap already contradicts the fixed-endpoint bad-seed owner. -/
private lemma reseededSuffixBadPackageFalse
    (A : InexactLineSearchMethod f g)
    [IsClosed (initialSublevelSet f A.x0)]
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
    {seedMid' τ₂ δloc : ℝ}
    (hδloc_pos : 0 < δloc)
    (hδloc_spec :
      ∀ ⦃y z : E⦄,
        y ∈ initialSublevelSet f A.x0 →
        z ∈ initialSublevelSet f A.x0 →
        dist y z ≤ δloc →
        ‖g y - g z‖ ≤ (ε * Real.sin μ) / 4)
    (hτ₂_endpoint_le_alpha : seedMid' + τ₂ ≤ αbar)
    (hpkg₂ : badSeedPackage (k := k) A αbar δloc (seedMid' + τ₂) seedMid' τ₂) :
    False := by
  -- Route correction: once the equality branch is packaged at the reseeded fixed endpoint,
  -- the existing fixed-endpoint contradiction theorem closes it directly.
  exact outerFixedEndpointBadSeedImpossibleCore
    A μ αbar ε hε hRule h_hasGradient h_gradUniform hμ h_angle hgrad_ne hεpos
    hαbar_spec hkε hδloc_pos hδloc_spec hτ₂_endpoint_le_alpha hpkg₂

/-- Helper for Theorem 2 5 4: once the reseeded suffix bad package is known to be impossible,
its fixed endpoint must lie back in the initial sublevel set. -/
private lemma reseededSuffixEndpointMem
    (A : InexactLineSearchMethod f g)
    [IsClosed (initialSublevelSet f A.x0)]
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
    {seedMid' τ₂ δloc : ℝ}
    (hδloc_pos : 0 < δloc)
    (hδloc_spec :
      ∀ ⦃y z : E⦄,
        y ∈ initialSublevelSet f A.x0 →
        z ∈ initialSublevelSet f A.x0 →
        dist y z ≤ δloc →
        ‖g y - g z‖ ≤ (ε * Real.sin μ) / 4)
    (hτ₂_endpoint_le_alpha : seedMid' + τ₂ ≤ αbar)
    (hpkg₂ : badSeedPackage (k := k) A αbar δloc (seedMid' + τ₂) seedMid' τ₂) :
    A k + (seedMid' + τ₂) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0 := by
  -- The fixed-endpoint contradiction eliminates the reseeded bad package, so its endpoint
  -- membership follows by contradiction.
  exact False.elim <|
    reseededSuffixBadPackageFalse
      A μ αbar ε hε hRule h_hasGradient h_gradUniform hμ h_angle hgrad_ne hεpos
      hαbar_spec hkε hδloc_pos hδloc_spec hτ₂_endpoint_le_alpha hpkg₂

/-- Helper for Theorem 2 5 4: the current original-ray midpoint package should already force the
outer endpoint `seedAbs + τ` back into the initial sublevel set. -/
private lemma outerEndpointMemOfCurrentMidpointData
    (A : InexactLineSearchMethod f g)
    [IsClosed (initialSublevelSet f A.x0)]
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
    {seedAbs τ βmid δloc ηmid : ℝ}
    (hδloc_pos : 0 < δloc)
    (hδloc_spec :
      ∀ ⦃y z : E⦄,
        y ∈ initialSublevelSet f A.x0 →
        z ∈ initialSublevelSet f A.x0 →
        dist y z ≤ δloc →
        ‖g y - g z‖ ≤ (ε * Real.sin μ) / 4)
    (hseedAbs : seedAbs ∈ Set.Icc (0 : ℝ) αbar)
    (hτ_endpoint_le_alpha : seedAbs + τ ≤ αbar)
    (hseed_mem :
      A k + seedAbs • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0)
    (hseed_lt_initial :
      f (A k + seedAbs • ((‖A.d k‖)⁻¹ • A.d k)) < f A.x0)
    (hτ_short : τ ∈ Set.Ioc (0 : ℝ) (δloc / 2))
    (hβmid : βmid ∈ Set.Ioo (max (τ / 2) (τ - δloc / 2)) τ)
    (hβmid_prefix :
      ∀ q ∈ Set.Icc (0 : ℝ) βmid,
        A k + (seedAbs + q) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0)
    (hβmid_lt_initial :
      f (A k + (seedAbs + βmid) • ((‖A.d k‖)⁻¹ • A.d k)) < f A.x0)
    (hηmid_pos : 0 < ηmid)
    (hηmid_extend :
      ∀ q ∈ Set.Ioc βmid (min τ (βmid + ηmid)),
        A k + (seedAbs + q) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0) :
    A k + (seedAbs + τ) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0 := by
  let u : E := (‖A.d k‖)⁻¹ • A.d k
  by_contra hendpoint_bad
  have hmid_reseeded :
      let seedMid' : ℝ := seedAbs + βmid
      seedMid' ∈ Set.Icc (0 : ℝ) αbar ∧
        A k + seedMid' • u ∈ initialSublevelSet f A.x0 ∧
        τ - βmid ∈ Set.Ioc (0 : ℝ) (min (τ - βmid) (δloc / 2)) ∧
        (∃ η > 0, ∀ q ∈ Set.Ioc (0 : ℝ) (min (τ - βmid) η),
          A k + (seedMid' + q) • u ∈ initialSublevelSet f A.x0) := by
    -- Repackage the midpoint witness at the reseeded midpoint surface.
    simpa [u] using
      midpointSeedReseededCoreData
        A μ αbar ε hε hRule h_hasGradient h_gradUniform hμ h_angle hgrad_ne hεpos
        hαbar_spec hkε hδloc_pos hδloc_spec hseedAbs hτ_endpoint_le_alpha hseed_mem
        hseed_lt_initial hτ_short hβmid hβmid_prefix hβmid_lt_initial hηmid_pos
        hηmid_extend
  let seedMid' : ℝ := seedAbs + βmid
  rcases hmid_reseeded with ⟨hseedMid', hseedMid'_mem, hmid_gap, hpost_seed⟩
  have hseedMid'_eq : seedMid' = seedAbs + βmid := by
    -- The reseeded midpoint seed is definitionally the original seed shifted by `βmid`.
    dsimp [seedMid']
  have hseedMid'_cap_le_alpha : seedMid' + (τ - βmid) ≤ αbar := by
    -- Rewriting the reseeded endpoint recovers the original capped endpoint `seedAbs + τ`.
    have hrewrite : seedMid' + (τ - βmid) = seedAbs + τ := by
      rw [hseedMid'_eq]
      ring
    rw [hrewrite]
    exact hτ_endpoint_le_alpha
  have hseedMid'_lt_initial :
      f (A k + seedMid' • u) < f A.x0 := by
    -- The midpoint strict slack becomes the strict-good base value for the reseeded suffix.
    simpa [u, hseedMid'_eq, add_assoc, add_left_comm, add_comm] using hβmid_lt_initial
  have hshort_gap : τ - βmid ∈ Set.Ioc (0 : ℝ) (δloc / 2) := by
    -- The reseeded residual gap stays inside the original short half-radius cap.
    exact ⟨hmid_gap.1, le_trans hmid_gap.2 (min_le_right _ _)⟩
  have hendpoint_reseeded_bad :
      A k + (seedMid' + (τ - βmid)) • u ∉ initialSublevelSet f A.x0 := by
    have hrewrite : seedMid' + (τ - βmid) = seedAbs + τ := by
      rw [hseedMid'_eq]
      ring
    -- Rewrite the assumed bad endpoint into the reseeded local coordinates.
    simpa [u, hrewrite, add_assoc, add_left_comm, add_comm] using hendpoint_bad
  obtain ⟨τ₂, hτ₂, hτ₂_eq, hleft₂, hτ₂_not_lt_initial, hpkg₂⟩ :=
    strictGoodSuffixFirstBadPackageCore
      A μ αbar ε hε hRule h_hasGradient hμ h_angle hgrad_ne hεpos hαbar_spec
      hkε hδloc_pos hδloc_spec hseedMid' hseedMid'_cap_le_alpha hseedMid'_mem
      hseedMid'_lt_initial hshort_gap hpost_seed hendpoint_reseeded_bad
  have hτ₂_endpoint_le_alpha : seedMid' + τ₂ ≤ αbar := by
    -- The suffix first-bad endpoint remains under the same admissible cap.
    linarith [hτ₂.2, hseedMid'_cap_le_alpha]
  have hτ₂_short : τ₂ ∈ Set.Ioc (0 : ℝ) (δloc / 2) := by
    -- The shortened first-bad endpoint inherits the original half-radius bound.
    exact ⟨hτ₂.1, le_trans hτ₂.2 hshort_gap.2⟩
  obtain ⟨σ, hσ, hσ_eq, _, hσ_not_lt_initial, _⟩ :=
    fixedEndpointSupFirstBadPackage
      A μ αbar ε hε hRule h_hasGradient h_gradUniform hμ h_angle hgrad_ne hεpos
      hαbar_spec hkε hδloc_pos hδloc_spec hτ₂_endpoint_le_alpha hpkg₂
  rcases eq_or_lt_of_le hσ.2 with hσ_eq_gap | hσ_lt
  · have hτ₂_eq :
        τ₂ = sSup {β : ℝ | β ∈ Set.Icc (0 : ℝ) τ₂ ∧
          ∀ t ∈ Set.Icc (0 : ℝ) β,
            A k + (seedMid' + t) • u ∈ initialSublevelSet f A.x0} := by
      -- Normalize the equality branch back to the suffix endpoint spelling `seedMid' + t`.
      simpa [hσ_eq_gap] using hσ_eq
    have hendpoint₂_bad :
        A k + (seedMid' + τ₂) • u ∉ initialSublevelSet f A.x0 := by
      -- Unpack the suffix bad package so the remaining equality branch works directly on its
      -- fixed bad endpoint.
      rcases hpkg₂ with ⟨_, _, _, _, _, _, _, hendpoint₂_bad⟩
      simpa [u] using hendpoint₂_bad
    obtain ⟨βmid₂, ηmid₂, hβmid₂, hβmid₂_prefix, hβmid₂_lt_initial, hηmid₂_pos,
        hηmid₂_extend⟩ :=
      firstBadTimeMidpointData
        A μ αbar ε hε hRule h_hasGradient hμ h_angle hgrad_ne hεpos hαbar_spec
        hkε hδloc_pos hδloc_spec hseedMid' hτ₂_endpoint_le_alpha hseedMid'_mem
        hseedMid'_lt_initial hτ₂_short hτ₂_eq hpkg₂
    have hmid₂_reseeded :
        let seedMid'' : ℝ := seedMid' + βmid₂
        seedMid'' ∈ Set.Icc (0 : ℝ) αbar ∧
          A k + seedMid'' • u ∈ initialSublevelSet f A.x0 ∧
          τ₂ - βmid₂ ∈ Set.Ioc (0 : ℝ) (min (τ₂ - βmid₂) (δloc / 2)) ∧
          (∃ η > 0, ∀ q ∈ Set.Ioc (0 : ℝ) (min (τ₂ - βmid₂) η),
            A k + (seedMid'' + q) • u ∈ initialSublevelSet f A.x0) := by
      -- Repackage the midpoint of the suffix first-bad package at one reseeded midpoint seed.
      simpa [u] using
        midpointSeedReseededCoreData
          A μ αbar ε hε hRule h_hasGradient h_gradUniform hμ h_angle hgrad_ne hεpos
          hαbar_spec hkε hδloc_pos hδloc_spec hseedMid' hτ₂_endpoint_le_alpha hseedMid'_mem
          hseedMid'_lt_initial hτ₂_short hβmid₂ hβmid₂_prefix hβmid₂_lt_initial
          hηmid₂_pos hηmid₂_extend
    have hβmid₂_pos : 0 < βmid₂ := by
      -- The suffix midpoint still lies strictly to the right of `τ₂ / 2`.
      have hτ₂_half_lt_βmid₂ : τ₂ / 2 < βmid₂ :=
        lt_of_le_of_lt (le_max_left _ _) hβmid₂.1
      linarith [hτ₂.1]
    let seedMid'' : ℝ := seedMid' + βmid₂
    rcases hmid₂_reseeded with ⟨hseedMid'', hseedMid''_mem, hmid₂_gap, hpost_seed₂⟩
    have hseedMid''_eq : seedMid'' = seedMid' + βmid₂ := by
      -- The second reseeded midpoint seed is definitionally the suffix seed shifted by `βmid₂`.
      dsimp [seedMid'']
    have hseedMid''_eq_abs : seedMid'' = seedAbs + (βmid + βmid₂) := by
      -- Expanding both midpoint shifts once gives the absolute-coordinate spelling expected by
      -- the suffix midpoint strict-slack witness.
      rw [hseedMid''_eq, hseedMid'_eq]
      ring
    have hseedMid''_lt_initial :
        f (A k + seedMid'' • u) < f A.x0 := by
      -- The suffix midpoint strict slack becomes the strict-good base value for the next reseed.
      simpa [u, hseedMid''_eq_abs, add_assoc, add_left_comm, add_comm] using hβmid₂_lt_initial
    have hshort_gap₂ : τ₂ - βmid₂ ∈ Set.Ioc (0 : ℝ) (δloc / 2) := by
      -- The second residual gap stays inside the same short half-radius cap.
      exact ⟨hmid₂_gap.1, le_trans hmid₂_gap.2 (min_le_right _ _)⟩
    have hendpoint₂_reseeded_bad :
        A k + (seedMid'' + (τ₂ - βmid₂)) • u ∉ initialSublevelSet f A.x0 := by
      have hrewrite : seedMid'' + (τ₂ - βmid₂) = seedMid' + τ₂ := by
        rw [hseedMid''_eq]
        ring
      -- Rewrite the suffix bad endpoint into the second reseeded local coordinates.
      simpa [u, hrewrite, add_assoc, add_left_comm, add_comm] using hendpoint₂_bad
    have hendpoint₂_mem :
        A k + (seedMid' + τ₂) • u ∈ initialSublevelSet f A.x0 := by
      -- Route correction: consume the dedicated endpoint-membership helper on the already
      -- normalized fixed-endpoint bad package instead of reopening midpoint transport here.
      exact reseededSuffixEndpointMem
          A μ αbar ε hε hRule h_hasGradient h_gradUniform hμ h_angle hgrad_ne hεpos
          hαbar_spec hkε hδloc_pos hδloc_spec hτ₂_endpoint_le_alpha hpkg₂
    exact hendpoint₂_bad hendpoint₂_mem
  · -- The inner strict branch is impossible because its endpoint stays on the reseeded good prefix.
    exact nestedBadPackageStrictBranchFalse
      A μ αbar ε δloc hε hRule h_hasGradient hμ h_angle hgrad_ne hεpos hαbar_spec
      hkε hδloc_spec hseedMid' hseedMid'_mem hseedMid'_lt_initial hτ₂_short hleft₂
      ⟨hσ.1, hσ_lt⟩ hσ_not_lt_initial

/-- Helper for Theorem 2 5 4: once the current midpoint package rebuilds membership of the
original outer endpoint, the packaged outer bad seed contradicts itself immediately. -/
private lemma outerBadPackageEqCapFalseOfMidpointData
    (A : InexactLineSearchMethod f g)
    [IsClosed (initialSublevelSet f A.x0)]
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
    {seedAbs τ βmid δloc ηmid : ℝ}
    (hδloc_pos : 0 < δloc)
    (hδloc_spec :
      ∀ ⦃y z : E⦄,
        y ∈ initialSublevelSet f A.x0 →
        z ∈ initialSublevelSet f A.x0 →
        dist y z ≤ δloc →
        ‖g y - g z‖ ≤ (ε * Real.sin μ) / 4)
    (hseedAbs : seedAbs ∈ Set.Icc (0 : ℝ) αbar)
    (hτ_endpoint_le_alpha : seedAbs + τ ≤ αbar)
    (hseed_mem :
      A k + seedAbs • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0)
    (hseed_lt_initial :
      f (A k + seedAbs • ((‖A.d k‖)⁻¹ • A.d k)) < f A.x0)
    (hτ_short : τ ∈ Set.Ioc (0 : ℝ) (δloc / 2))
    (hβmid : βmid ∈ Set.Ioo (max (τ / 2) (τ - δloc / 2)) τ)
    (hβmid_prefix :
      ∀ q ∈ Set.Icc (0 : ℝ) βmid,
        A k + (seedAbs + q) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0)
    (hβmid_lt_initial :
      f (A k + (seedAbs + βmid) • ((‖A.d k‖)⁻¹ • A.d k)) < f A.x0)
    (hηmid_pos : 0 < ηmid)
    (hηmid_extend :
      ∀ q ∈ Set.Ioc βmid (min τ (βmid + ηmid)),
        A k + (seedAbs + q) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0)
    (hpkg_outer :
      badSeedPackage (k := k) A αbar δloc (seedAbs + τ) seedAbs τ) :
    False := by
  have hendpoint_mem :
      A k + (seedAbs + τ) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0 := by
    -- Reduce the equality branch to one endpoint-membership owner on the original ray.
    exact outerEndpointMemOfCurrentMidpointData
      A μ αbar ε hε hRule h_hasGradient h_gradUniform hμ h_angle hgrad_ne hεpos
      hαbar_spec hkε hδloc_pos hδloc_spec hseedAbs hτ_endpoint_le_alpha hseed_mem
      hseed_lt_initial hτ_short hβmid hβmid_prefix hβmid_lt_initial hηmid_pos
      hηmid_extend
  -- The packaged outer bad endpoint already stores the negation of this membership.
  exact badSeedPackageFalseOfEndpointMem (A := A) (hpkg := hpkg_outer) hendpoint_mem

/-- Helper for Chapter02 Theorem 2.5.4: a reseeded fixed-endpoint bad package at the original
first-bad-time midpoint data is impossible. -/
lemma midpointReseededBadPackageImpossible
    (A : InexactLineSearchMethod f g)
    [IsClosed (initialSublevelSet f A.x0)]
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
    {seedAbs seedMid' τ βmid δloc : ℝ}
    (hδloc_pos : 0 < δloc)
    (hδloc_spec :
      ∀ ⦃y z : E⦄,
        y ∈ initialSublevelSet f A.x0 →
        z ∈ initialSublevelSet f A.x0 →
        dist y z ≤ δloc →
        ‖g y - g z‖ ≤ (ε * Real.sin μ) / 4)
    (hseedAbs : seedAbs ∈ Set.Icc (0 : ℝ) αbar)
    (hseed_mem :
      A k + seedAbs • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0)
    (hseed_lt_initial :
      f (A k + seedAbs • ((‖A.d k‖)⁻¹ • A.d k)) < f A.x0)
    (hτ_endpoint_le_alpha : seedAbs + τ ≤ αbar)
    (hτ_short : τ ∈ Set.Ioc (0 : ℝ) (δloc / 2))
    (hleft :
      ∀ q ∈ Set.Icc (0 : ℝ) τ, q < τ →
        A k + (seedAbs + q) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0)
    (hβmid : βmid ∈ Set.Ioo (max (τ / 2) (τ - δloc / 2)) τ)
    (hβmid_prefix :
      ∀ q ∈ Set.Icc (0 : ℝ) βmid,
        A k + (seedAbs + q) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0)
    (hβmid_lt_initial :
      f (A k + (seedAbs + βmid) • ((‖A.d k‖)⁻¹ • A.d k)) < f A.x0)
    {ηmid : ℝ}
    (hηmid_pos : 0 < ηmid)
    (hηmid_extend :
      ∀ q ∈ Set.Ioc βmid (min τ (βmid + ηmid)),
        A k + (seedAbs + q) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0)
    (hseedMid'_eq : seedMid' = seedAbs + βmid)
    (hseedMid'_cap_le_alpha : seedMid' + (τ - βmid) ≤ αbar)
    (hpkg_reseeded :
      badSeedPackage (k := k) A αbar δloc (seedMid' + (τ - βmid)) seedMid' (τ - βmid)) :
    False := by
  let u : E := (‖A.d k‖)⁻¹ • A.d k
  obtain ⟨τ₂, hτ₂, _, hleft₂, hτ₂_not_lt_initial, _⟩ :=
    fixedEndpointSupFirstBadPackage
      A μ αbar ε hε hRule h_hasGradient h_gradUniform hμ h_angle hgrad_ne hεpos
      hαbar_spec hkε hδloc_pos hδloc_spec hseedMid'_cap_le_alpha hpkg_reseeded
  rcases eq_or_lt_of_le hτ₂.2 with hτ₂_eq_cap | hτ₂_lt_cap
  · have hendpoint_nonmem :
        A k + (seedAbs + τ) • u ∉ initialSublevelSet f A.x0 := by
      -- Rewrite the stored bad-endpoint nonmembership back to the original absolute endpoint.
      exact midpointReseededEndpointNonmemCore
        (A := A) (k := k) (αbar := αbar) (δloc := δloc) (seedAbs := seedAbs)
        (seedMid' := seedMid') (τ := τ) (βmid := βmid) hseedMid'_eq hpkg_reseeded
    have hpkg_outer :
        badSeedPackage (k := k) A αbar δloc (seedAbs + τ) seedAbs τ := by
      -- Repackage the original outer ray endpoint so the remaining blocker is one fixed-endpoint
      -- contradiction owner, not a forward reference to the later endpoint-membership theorem.
      exact outerBadSeedPackageOfEndpointNonmem
        (A := A) (k := k) (αbar := αbar) (δloc := δloc) hseedAbs hseed_mem
        hseed_lt_initial hτ_short hleft hendpoint_nonmem
    -- Route correction: isolate the remaining equality-branch blocker as one original-ray
    -- endpoint-membership owner and finish the outer contradiction through the packaged bad seed.
    exact outerBadPackageEqCapFalseOfMidpointData
      A μ αbar ε hε hRule h_hasGradient h_gradUniform hμ h_angle hgrad_ne hεpos
      hαbar_spec hkε hδloc_pos hδloc_spec hseedAbs hτ_endpoint_le_alpha hseed_mem
      hseed_lt_initial hτ_short hβmid hβmid_prefix hβmid_lt_initial hηmid_pos
      hηmid_extend hpkg_outer
  · have hinner_le_outer : βmid + τ₂ ≤ τ := by
      -- The reseeded inner obstruction still lies before the original bad endpoint.
      linarith [hτ₂.2]
    have hinner_lt_outer : βmid + τ₂ < τ := by
      -- The strict branch lands strictly inside the already verified original prefix.
      linarith [hτ₂_lt_cap, hβmid.2]
    have hβmid_pos : 0 < βmid := by
      -- The midpoint lies strictly to the right of `τ / 2`, hence in particular it is positive.
      have hτ_half_lt_βmid : τ / 2 < βmid := lt_of_le_of_lt (le_max_left _ _) hβmid.1
      linarith [hτ_short.1]
    have hβmid_nonneg : 0 ≤ βmid := hβmid_pos.le
    have hinner_mem :
        A k + (seedAbs + (βmid + τ₂)) • u ∈ initialSublevelSet f A.x0 := by
      -- Transport the inner obstruction back to the original strict-left prefix.
      exact hleft (βmid + τ₂) ⟨add_nonneg hβmid_nonneg hτ₂.1.le, hinner_lt_outer.le⟩
        hinner_lt_outer
    have hinner_prefix :
        ∀ q ∈ Set.Icc (0 : ℝ) (βmid + τ₂),
          A k + (seedAbs + q) • u ∈ initialSublevelSet f A.x0 := by
      intro q hq
      rcases eq_or_lt_of_le hq.2 with hq_eq | hq_lt
      · -- The endpoint case is exactly the transported inner obstruction.
        simpa [u, hq_eq, add_assoc, add_left_comm, add_comm] using hinner_mem
      · -- Every strict-left point still comes from the original verified prefix.
        have hq_lt_tau : q < τ := lt_of_lt_of_le hq_lt hinner_le_outer
        exact hleft q ⟨hq.1, hq_lt_tau.le⟩ hq_lt_tau
    have hinner_lt_delta : βmid + τ₂ < δloc := by
      -- The transported strict-branch endpoint still lies inside the original short cap.
      linarith [hinner_lt_outer, hτ_short.2, hδloc_pos]
    have hinner_lt_initial :
        f (A k + (seedAbs + (βmid + τ₂)) • u) < f A.x0 := by
      -- Strict endpoint slack propagates from the original strict-good seed along that prefix.
      simpa [u] using
        shiftedGoodPrefixEndpoint_strictSlack_lt_initial
          A μ αbar ε δloc hε hRule h_hasGradient hμ h_angle hgrad_ne hεpos hαbar_spec
          hkε hδloc_spec hseedAbs hseed_mem hseed_lt_initial
          ⟨add_pos_of_nonneg_of_pos hβmid_nonneg hτ₂.1, hinner_lt_delta⟩ hinner_prefix
    have hrewrite : seedMid' + τ₂ = seedAbs + (βmid + τ₂) := by
      -- Rewrite the reseeded coordinate back to the original absolute coordinate.
      rw [hseedMid'_eq]
      ring
    have hinner_lt_initial' :
        f (A k + (seedMid' + τ₂) • u) < f A.x0 := by
      -- State the contradiction in the reseeded coordinates expected by the inner package.
      simpa [u, hrewrite, add_assoc, add_left_comm, add_comm] using hinner_lt_initial
    exact hτ₂_not_lt_initial hinner_lt_initial'

/-- Helper for Chapter02 Theorem 2.5.4: one midpoint witness together with the original
first-bad-time prefix already forces the endpoint `seedAbs + τ` back into the initial sublevel
set. -/
lemma midpointEndpointMemOfMidpointData
    (A : InexactLineSearchMethod f g)
    [IsClosed (initialSublevelSet f A.x0)]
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
    {seedAbs τ βmid δloc ηmid : ℝ}
    (hδloc_pos : 0 < δloc)
    (hδloc_spec :
      ∀ ⦃y z : E⦄,
        y ∈ initialSublevelSet f A.x0 →
        z ∈ initialSublevelSet f A.x0 →
        dist y z ≤ δloc →
        ‖g y - g z‖ ≤ (ε * Real.sin μ) / 4)
    (hseedAbs : seedAbs ∈ Set.Icc (0 : ℝ) αbar)
    (hτ_endpoint_le_alpha : seedAbs + τ ≤ αbar)
    (hseed_mem :
      A k + seedAbs • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0)
    (hseed_lt_initial :
      f (A k + seedAbs • ((‖A.d k‖)⁻¹ • A.d k)) < f A.x0)
    (hτ_short : τ ∈ Set.Ioc (0 : ℝ) (δloc / 2))
    (hleft :
      ∀ q ∈ Set.Icc (0 : ℝ) τ, q < τ →
        A k + (seedAbs + q) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0)
    (hβmid : βmid ∈ Set.Ioo (max (τ / 2) (τ - δloc / 2)) τ)
    (hβmid_prefix :
      ∀ q ∈ Set.Icc (0 : ℝ) βmid,
        A k + (seedAbs + q) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0)
    (hβmid_lt_initial :
      f (A k + (seedAbs + βmid) • ((‖A.d k‖)⁻¹ • A.d k)) < f A.x0)
    (hηmid_pos : 0 < ηmid)
    (hηmid_extend :
      ∀ q ∈ Set.Ioc βmid (min τ (βmid + ηmid)),
        A k + (seedAbs + q) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0) :
    A k + (seedAbs + τ) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0 := by
  let u : E := (‖A.d k‖)⁻¹ • A.d k
  by_contra hendpoint_bad
  have hβmid_pos : 0 < βmid := by
    -- The midpoint lies strictly to the right of `τ / 2`, so in particular it is positive.
    have hτ_half_lt_βmid : τ / 2 < βmid := lt_of_le_of_lt (le_max_left _ _) hβmid.1
    linarith [hτ_short.1]
  let seedMid' : ℝ := seedAbs + βmid
  have hmid_reseeded :
      seedMid' ∈ Set.Icc (0 : ℝ) αbar ∧
        A k + seedMid' • u ∈ initialSublevelSet f A.x0 ∧
        τ - βmid ∈ Set.Ioc (0 : ℝ) (min (τ - βmid) (δloc / 2)) ∧
        (∃ η > 0, ∀ q ∈ Set.Ioc (0 : ℝ) (min (τ - βmid) η),
          A k + (seedMid' + q) • u ∈ initialSublevelSet f A.x0) := by
    -- Repackage the midpoint witness once at the reseeded fixed-target surface.
    simpa [seedMid', u] using
      midpointSeedReseededCoreData
        A μ αbar ε hε hRule h_hasGradient h_gradUniform hμ h_angle hgrad_ne hεpos
        hαbar_spec hkε hδloc_pos hδloc_spec hseedAbs hτ_endpoint_le_alpha hseed_mem
        hseed_lt_initial hτ_short hβmid hβmid_prefix hβmid_lt_initial hηmid_pos
        hηmid_extend
  rcases hmid_reseeded with ⟨hseedMid', hseedMid'_mem, hmid_gap, hpost_seed⟩
  have hseedMid'_eq : seedMid' = seedAbs + βmid := by
    -- The concrete reseeded seed is exactly the midpoint offset on the original ray.
    dsimp [seedMid']
  have hseedMid'_cap_le_alpha : seedMid' + (τ - βmid) ≤ αbar := by
    -- Rewriting the reseeded endpoint recovers the original capped endpoint `seedAbs + τ`.
    have hrewrite : seedMid' + (τ - βmid) = seedAbs + τ := by
      rw [hseedMid'_eq]
      ring
    rw [hrewrite]
    exact hτ_endpoint_le_alpha
  have hseedMid'_lt_initial :
      f (A k + seedMid' • u) < f A.x0 := by
    -- The midpoint strict slack becomes the strict-good seed value for the reseeded suffix.
    simpa [u, hseedMid'_eq, add_assoc, add_left_comm, add_comm] using hβmid_lt_initial
  have hshort_gap : τ - βmid ∈ Set.Ioc (0 : ℝ) (δloc / 2) := by
    -- The reseeded residual gap stays inside the original short half-radius cap.
    exact ⟨hmid_gap.1, le_trans hmid_gap.2 (min_le_right _ _)⟩
  have hendpoint_reseeded_bad :
      A k + (seedMid' + (τ - βmid)) • u ∉ initialSublevelSet f A.x0 := by
    have hrewrite : seedMid' + (τ - βmid) = seedAbs + τ := by
      rw [hseedMid'_eq]
      ring
    -- Rewrite the bad endpoint back to the reseeded local coordinates.
    simpa [u, hrewrite, add_assoc, add_left_comm, add_comm] using hendpoint_bad
  have hpkg_reseeded :
      badSeedPackage (k := k) A αbar δloc (seedMid' + (τ - βmid)) seedMid' (τ - βmid) := by
    -- Package the midpoint-reseeded data as the canonical fixed-endpoint bad package.
    exact midpointReseededBadPackageCore
      (A := A) (k := k) (αbar := αbar) (δloc := δloc) (seedAbs := seedAbs)
      (seedMid' := seedMid') (τ := τ) (βmid := βmid) hseedMid'_eq hseedMid'
      hseedMid'_mem hseedMid'_lt_initial hshort_gap hpost_seed hleft hβmid_pos.le
      hendpoint_reseeded_bad
  -- Route correction: reduce the endpoint-membership claim to the earlier fixed-endpoint
  -- contradiction on the reseeded midpoint package.
  exact midpointReseededBadPackageImpossible
    A μ αbar ε hε hRule h_hasGradient h_gradUniform hμ h_angle hgrad_ne hεpos
    hαbar_spec hkε hδloc_pos hδloc_spec hseedAbs hseed_mem hseed_lt_initial
    hτ_endpoint_le_alpha hτ_short hleft hβmid hβmid_prefix hβmid_lt_initial
    hηmid_pos hηmid_extend hseedMid'_eq hseedMid'_cap_le_alpha hpkg_reseeded

/-- Helper for Chapter02 Theorem 2.5.4: once the equality branch is normalized to one midpoint
package on the original ray, the remaining work is to rebuild endpoint membership at
`seedAbs + τ` without appealing to the downstream cap-owner cycle. -/
lemma firstBadTimeEndpointMemCore
    (A : InexactLineSearchMethod f g)
    [IsClosed (initialSublevelSet f A.x0)]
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
    {seedAbs τ δloc : ℝ}
    (hδloc_pos : 0 < δloc)
    (hδloc_spec :
      ∀ ⦃y z : E⦄,
        y ∈ initialSublevelSet f A.x0 →
        z ∈ initialSublevelSet f A.x0 →
        dist y z ≤ δloc →
        ‖g y - g z‖ ≤ (ε * Real.sin μ) / 4)
    (hseedAbs : seedAbs ∈ Set.Icc (0 : ℝ) αbar)
    (hτ_endpoint_le_alpha : seedAbs + τ ≤ αbar)
    (hseed_mem :
      A k + seedAbs • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0)
    (hseed_lt_initial :
      f (A k + seedAbs • ((‖A.d k‖)⁻¹ • A.d k)) < f A.x0)
    (hτ_short : τ ∈ Set.Ioc (0 : ℝ) (δloc / 2))
    (hτ_eq :
      τ = sSup {β : ℝ | β ∈ Set.Icc (0 : ℝ) τ ∧
        ∀ t ∈ Set.Icc (0 : ℝ) β,
          A k + (seedAbs + t) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0})
    (hleft :
      ∀ q ∈ Set.Icc (0 : ℝ) τ, q < τ →
        A k + (seedAbs + q) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0)
    (hτ_not_lt_initial :
      ¬ f (A k + (seedAbs + τ) • ((‖A.d k‖)⁻¹ • A.d k)) < f A.x0)
    (hpkgτ : badSeedPackage (k := k) A αbar δloc (seedAbs + τ) seedAbs τ) :
    A k + (seedAbs + τ) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0 := by
  obtain ⟨βmid, ηmid, hβmid, hβmid_prefix, hβmid_lt_initial, hηmid_pos, hηmid_extend⟩ :=
    firstBadTimeMidpointData
      A μ αbar ε hε hRule h_hasGradient hμ h_angle hgrad_ne hεpos hαbar_spec
      hkε hδloc_pos hδloc_spec hseedAbs hτ_endpoint_le_alpha hseed_mem hseed_lt_initial
      hτ_short hτ_eq hpkgτ
  -- Route correction: the midpoint package is now discharged by the earlier reseeded endpoint
  -- owner, so this theorem is just its direct specialization to the first-bad-time data.
  exact midpointEndpointMemOfMidpointData
    A μ αbar ε hε hRule h_hasGradient h_gradUniform hμ h_angle hgrad_ne hεpos
    hαbar_spec hkε hδloc_pos hδloc_spec hseedAbs hτ_endpoint_le_alpha hseed_mem
    hseed_lt_initial hτ_short hleft hβmid hβmid_prefix hβmid_lt_initial hηmid_pos
    hηmid_extend
/-- Helper for Chapter02 Theorem 2.5.4: the unresolved fixed-endpoint equality branch should be
handled directly on the original absolute ray, without re-entering the later midpoint owner
cycle. -/
lemma nestedBadPackageEqBranchFalse
    (A : InexactLineSearchMethod f g)
    [IsClosed (initialSublevelSet f A.x0)]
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
    {seedAbs τ δloc : ℝ}
    (hδloc_pos : 0 < δloc)
    (hδloc_spec :
      ∀ ⦃y z : E⦄,
        y ∈ initialSublevelSet f A.x0 →
        z ∈ initialSublevelSet f A.x0 →
        dist y z ≤ δloc →
        ‖g y - g z‖ ≤ (ε * Real.sin μ) / 4)
    (hseedAbs : seedAbs ∈ Set.Icc (0 : ℝ) αbar)
    (hτ_endpoint_le_alpha : seedAbs + τ ≤ αbar)
    (hseed_mem :
      A k + seedAbs • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0)
    (hseed_lt_initial :
      f (A k + seedAbs • ((‖A.d k‖)⁻¹ • A.d k)) < f A.x0)
    (hτ_short : τ ∈ Set.Ioc (0 : ℝ) (δloc / 2))
    (hτ_eq :
      τ = sSup {β : ℝ | β ∈ Set.Icc (0 : ℝ) τ ∧
        ∀ t ∈ Set.Icc (0 : ℝ) β,
          A k + (seedAbs + t) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0})
    (hleft :
      ∀ q ∈ Set.Icc (0 : ℝ) τ, q < τ →
        A k + (seedAbs + q) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0)
    (hτ_not_lt_initial :
      ¬ f (A k + (seedAbs + τ) • ((‖A.d k‖)⁻¹ • A.d k)) < f A.x0)
    (hpkgτ : badSeedPackage (k := k) A αbar δloc (seedAbs + τ) seedAbs τ) :
    False := by
  have hendpoint_mem :
      A k + (seedAbs + τ) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0 := by
    -- Route correction: reduce the equality branch to one explicit endpoint-membership owner on
    -- the original ray before taking the final bad-package contradiction.
    exact firstBadTimeEndpointMemCore
      A μ αbar ε hε hRule h_hasGradient h_gradUniform hμ h_angle hgrad_ne hεpos
      hαbar_spec hkε hδloc_pos hδloc_spec hseedAbs hτ_endpoint_le_alpha hseed_mem
      hseed_lt_initial hτ_short hτ_eq hleft hτ_not_lt_initial hpkgτ
  -- The bad package already stores the negation of this endpoint membership.
  exact badSeedPackageFalseOfEndpointMem (A := A) (hpkg := hpkgτ) hendpoint_mem

/-- Helper for Chapter02 Theorem 2.5.4: a fixed-endpoint bad package at the outer first-bad
suffix endpoint is impossible. The strict inner branch already contradicts the verified prefix,
so only the equality branch remains as the live blocker. -/
lemma strictGoodSuffixBadPackageImpossible
    (A : InexactLineSearchMethod f g)
    [IsClosed (initialSublevelSet f A.x0)]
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
    {seedAbs τ δloc : ℝ}
    (hδloc_pos : 0 < δloc)
    (hδloc_spec :
      ∀ ⦃y z : E⦄,
        y ∈ initialSublevelSet f A.x0 →
        z ∈ initialSublevelSet f A.x0 →
        dist y z ≤ δloc →
        ‖g y - g z‖ ≤ (ε * Real.sin μ) / 4)
    (hseedAbs : seedAbs ∈ Set.Icc (0 : ℝ) αbar)
    (hτ_endpoint_le_alpha : seedAbs + τ ≤ αbar)
    (hseed_mem :
      A k + seedAbs • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0)
    (hseed_lt_initial :
      f (A k + seedAbs • ((‖A.d k‖)⁻¹ • A.d k)) < f A.x0)
    (hτ_short : τ ∈ Set.Ioc (0 : ℝ) (δloc / 2))
    (hleft :
      ∀ q ∈ Set.Icc (0 : ℝ) τ, q < τ →
        A k + (seedAbs + q) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0)
    (hτ_not_lt_initial :
      ¬ f (A k + (seedAbs + τ) • ((‖A.d k‖)⁻¹ • A.d k)) < f A.x0)
    (hpkgτ : badSeedPackage (k := k) A αbar δloc (seedAbs + τ) seedAbs τ) :
    False := by
  obtain ⟨σ, hσ, hσ_eq, hleftσ, hσ_not_lt_initial, hpkgσ⟩ :=
    fixedEndpointSupFirstBadPackage
      A μ αbar ε hε hRule h_hasGradient h_gradUniform hμ h_angle hgrad_ne hεpos
      hαbar_spec hkε hδloc_pos hδloc_spec hτ_endpoint_le_alpha hpkgτ
  rcases eq_or_lt_of_le hσ.2 with hσ_eq_branch | hσ_lt
  · -- Route correction: the only remaining work is the fixed-endpoint equality branch.
    have hτ_eq :
        τ = sSup {β : ℝ | β ∈ Set.Icc (0 : ℝ) τ ∧
          ∀ t ∈ Set.Icc (0 : ℝ) β,
            A k + (seedAbs + t) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0} := by
      -- Rewrite the fixed-endpoint `sSup` identity along the equality branch `σ = τ`.
      simpa [hσ_eq_branch] using hσ_eq
    exact nestedBadPackageEqBranchFalse
      A μ αbar ε hε hRule h_hasGradient h_gradUniform hμ h_angle hgrad_ne hεpos
      hαbar_spec hkε hδloc_pos hδloc_spec hseedAbs hτ_endpoint_le_alpha hseed_mem
      hseed_lt_initial hτ_short hτ_eq hleft hτ_not_lt_initial hpkgτ
  · -- The strict inner branch is already impossible by the outer strict-good prefix.
    exact nestedBadPackageStrictBranchFalse
      A μ αbar ε δloc hε hRule h_hasGradient hμ h_angle hgrad_ne hεpos hαbar_spec
      hkε hδloc_spec hseedAbs hseed_mem hseed_lt_initial hτ_short hleft
      ⟨hσ.1, hσ_lt⟩ hσ_not_lt_initial

end Theorem254
