/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter02.Theorem_2_5_4.PrefixBridgeCore
import SunYuanOptimizationTheoryMethods.Chapter02.Theorem_2_5_4.SeededBadTimeCore
import SunYuanOptimizationTheoryMethods.Chapter02.Theorem_2_5_4.StrictGoodSeedBridgeCore
import SunYuanOptimizationTheoryMethods.Chapter02.Theorem_2_5_4.FirstBadTimeEndpointBridgeCore
import SunYuanOptimizationTheoryMethods.Chapter02.Theorem_2_5_4.GoldsteinSecantCore
import SunYuanOptimizationTheoryMethods.Chapter02.Theorem_2_5_4.GoldsteinConvergenceLite
import SunYuanOptimizationTheoryMethods.Chapter02.Theorem_2_5_4.NormExtractionCore
import SunYuanOptimizationTheoryMethods.Chapter02.Theorem_2_5_4.ObjectiveDropCore
import SunYuanOptimizationTheoryMethods.Chapter02.Theorem_2_5_4.AngleCurvatureCore
import SunYuanOptimizationTheoryMethods.Chapter02.Theorem_2_5_4.WolfePowellCore

open Filter Convex

section Theorem254

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {f : E → ℝ}
variable {g : E → E}

/-- Helper for Theorem 2 5 4: an original-ray fixed-endpoint bad package already determines the
midpoint data extracted by `seededPrefixFirstBadTimeData`. -/
private lemma firstBadTimeMidpointDataLocal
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
    -- Normalize the extracted fixed-endpoint package back to the original endpoint parameter.
    rw [hτ'_eq, ← hτ_eq]
  -- The extracted midpoint data already have the precise surface needed by the local endpoint
  -- contradiction route.
  subst hτ'_eq_tau
  exact ⟨βmid, ηmid, hβmid, hβmid_prefix, hβmid_lt_initial, hηmid_pos, hηmid_extend⟩

/-- Helper for Theorem 2 5 4: if the inner first-bad-time extracted from the suffix bad package
lands strictly before the outer endpoint, then the verified outer prefix already forces strict
slack there and yields an immediate contradiction. -/
private lemma strictGoodSuffixStrictBranchFalseLocal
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
    -- The outer first-bad endpoint already sits inside the half-radius cap.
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

/-- Helper for Theorem 2 5 4: the midpoint witness on the original ray repackages to one
reseeded strict-good local-cap datum at `seedAbs + βmid`. -/
private lemma midpointSeedReseededDataCoreLocal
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
    · -- The midpoint lies to the right of `τ / 2`, hence is positive.
      have hτ_half_lt_βmid : τ / 2 < βmid := lt_of_le_of_lt (le_max_left _ _) hβmid.1
      linarith [hτ_half_lt_βmid, hβmid.2]
    · exact hβmid.2
  have hτ_target : τ ∈ Set.Ioc βmid (min τ (βmid + δloc / 2)) := by
    refine ⟨hβmid.2, le_min le_rfl ?_⟩
    -- The midpoint stays to the right of `τ - δloc / 2`, so the endpoint lies inside the local cap.
    have hτ_minus_lt_beta : τ - δloc / 2 < βmid :=
      lt_of_le_of_lt (le_max_right _ _) hβmid.1
    linarith
  -- Repackage the midpoint witness at the stable shifted strict-good target interface.
  exact shiftedStrictGoodSeedTargetData
    (A := A) (k := k) (αbar := αbar) (seedAbs := seedAbs) (gap := τ) (β := βmid)
    (t := τ) (δloc := δloc) hseedAbs hτ_endpoint_le_alpha hβmid_open hβmid_prefix
    (by
      refine ⟨ηmid, hηmid_pos, ?_⟩
      intro q hq
      exact hηmid_extend q hq)
    hτ_target

/-- Helper for Theorem 2 5 4: the original strict-left prefix transports to the reseeded local
ray rooted at `seedMid' = seedAbs + βmid`. -/
private lemma midpointReseededResidualPrefixCoreLocal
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
    -- The reseeded strict-left point still lies strictly before the original outer endpoint.
    linarith
  have hq_shift : βmid + q ∈ Set.Icc (0 : ℝ) τ := by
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

/-- Helper for Theorem 2 5 4: once the midpoint data are reseeded at `seedMid'`, the local
strict-good data package to one fixed-endpoint bad package at the same absolute endpoint. -/
private lemma midpointReseededBadPackageCoreLocal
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
    exact midpointReseededResidualPrefixCoreLocal
      (A := A) (k := k) hseedMid'_eq hleft hβmid_nonneg
  -- Package the reseeded strict-good data at the same absolute endpoint.
  exact secondEqCapEndpointPackage
    (A := A) (k := k) hseedMid' hseedMid'_mem hseedMid'_lt_initial hshort_gap
    hresidual_prefix hpost_seed hendpoint_bad

/-- Helper for Theorem 2 5 4: the reseeded bad package stores nonmembership of the absolute
outer endpoint `seedAbs + τ`. -/
private lemma midpointReseededEndpointNonmemCoreLocal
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

/-- Helper for Theorem 2 5 4: the original outer ray data package directly as a fixed bad
endpoint once endpoint nonmembership is known. -/
private lemma outerBadSeedPackageOfEndpointNonmemLocal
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

/-- Helper for Theorem 2 5 4: the current midpoint package should already force the original
outer endpoint `seedAbs + τ` back into the initial sublevel set. -/
private lemma outerEndpointMemOfCurrentMidpointDataLocal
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
  -- Route correction: delegate to the acyclic midpoint-to-endpoint owner from
  -- `FirstBadTimeEndpointBridgeCore` instead of reopening the reseeded contradiction locally.
  exact Theorem254Support.midpointEndpointMemOfMidpointDataCore
    A μ αbar ε hε hRule h_hasGradient h_gradUniform hμ h_angle hgrad_ne hεpos
    hαbar_spec hkε hδloc_pos hδloc_spec hseedAbs hτ_endpoint_le_alpha hseed_mem
    hseed_lt_initial hτ_short hleft hβmid hβmid_prefix hβmid_lt_initial hηmid_pos
    hηmid_extend

/-- Helper for Theorem 2 5 4: once the current midpoint package rebuilds membership of the
original outer endpoint, the packaged outer bad seed contradicts itself immediately. -/
private lemma outerBadPackageEqCapFalseOfMidpointDataLocal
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
        A k + (seedAbs + q) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0)
    (hpkg_outer :
      badSeedPackage (k := k) A αbar δloc (seedAbs + τ) seedAbs τ) :
    False := by
  have hendpoint_mem :
      A k + (seedAbs + τ) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0 := by
    -- Reduce the equality branch to one endpoint-membership owner on the original ray.
    exact outerEndpointMemOfCurrentMidpointDataLocal
      A μ αbar ε hε hRule h_hasGradient h_gradUniform hμ h_angle hgrad_ne hεpos
      hαbar_spec hkε hδloc_pos hδloc_spec hseedAbs hτ_endpoint_le_alpha hseed_mem
      hseed_lt_initial hτ_short hleft hβmid hβmid_prefix hβmid_lt_initial hηmid_pos
      hηmid_extend
  -- The packaged outer bad endpoint already stores the negation of this membership.
  exact badSeedPackageFalseOfEndpointMem (A := A) (hpkg := hpkg_outer) hendpoint_mem

/-- Helper for Theorem 2 5 4: a reseeded fixed-endpoint bad package at the original first-bad-time
midpoint data is impossible. This owner is non-private because earlier file-local helpers call it
before its declaration on the current checker surface. -/
lemma midpointReseededBadPackageImpossibleLocal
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
      exact midpointReseededEndpointNonmemCoreLocal
        (A := A) (k := k) (αbar := αbar) (δloc := δloc) (seedAbs := seedAbs)
        (seedMid' := seedMid') (τ := τ) (βmid := βmid) hseedMid'_eq hpkg_reseeded
    have hpkg_outer :
        badSeedPackage (k := k) A αbar δloc (seedAbs + τ) seedAbs τ := by
      -- Repackage the original outer ray endpoint so the equality branch works on the original ray.
      exact outerBadSeedPackageOfEndpointNonmemLocal
        (A := A) (k := k) (αbar := αbar) (δloc := δloc) hseedAbs hseed_mem
        hseed_lt_initial hτ_short hleft hendpoint_nonmem
    -- Route correction: isolate the equality branch on one original-ray endpoint-membership owner.
    exact outerBadPackageEqCapFalseOfMidpointDataLocal
      A μ αbar ε hε hRule h_hasGradient h_gradUniform hμ h_angle hgrad_ne hεpos
      hαbar_spec hkε hδloc_pos hδloc_spec hseedAbs hτ_endpoint_le_alpha hseed_mem
      hseed_lt_initial hτ_short hleft hβmid hβmid_prefix hβmid_lt_initial hηmid_pos
      hηmid_extend hpkg_outer
  · have hinner_le_outer : βmid + τ₂ ≤ τ := by
      -- The reseeded inner obstruction still lies before the original bad endpoint.
      linarith [hτ₂.2]
    have hinner_lt_outer : βmid + τ₂ < τ := by
      -- The strict branch lands strictly inside the already verified original prefix.
      linarith [hτ₂_lt_cap, hβmid.2]
    have hβmid_pos : 0 < βmid := by
      -- The midpoint lies strictly to the right of `τ / 2`, hence it is positive.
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

/-- Helper for Theorem 2 5 4: one midpoint witness together with the original first-bad-time
prefix already forces the endpoint `seedAbs + τ` back into the initial sublevel set. -/
private lemma midpointEndpointMemCoreLocal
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
  -- Reduce the endpoint-membership claim to the earlier contradiction on the reseeded midpoint
  -- bad package.
  exact outerEndpointMemOfCurrentMidpointDataLocal
    A μ αbar ε hε hRule h_hasGradient h_gradUniform hμ h_angle hgrad_ne hεpos
    hαbar_spec hkε hδloc_pos hδloc_spec hseedAbs hτ_endpoint_le_alpha hseed_mem
    hseed_lt_initial hτ_short hleft hβmid hβmid_prefix hβmid_lt_initial hηmid_pos
    hηmid_extend

/-- Helper for Theorem 2 5 4: the fixed-endpoint equality branch rebuilds endpoint membership on
the original outer ray and then contradicts the stored bad package. -/
private lemma firstBadTimeEndpointMemLocal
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
  -- Route correction: after removing the `BadSeedCore` import surface, the endpoint proof must
  -- be rebuilt locally by turning the midpoint data into a reseeded bad package and then
  -- contradicting that package with an earlier fixed-endpoint owner.
  obtain ⟨βmid, ηmid, hβmid, hβmid_prefix, hβmid_lt_initial, hηmid_pos, hηmid_extend⟩ :=
    firstBadTimeMidpointDataLocal
      A μ αbar ε hε hRule h_hasGradient hμ h_angle hgrad_ne hεpos hαbar_spec
      hkε hδloc_pos hδloc_spec hseedAbs hτ_endpoint_le_alpha hseed_mem hseed_lt_initial
      hτ_short hτ_eq hpkgτ
  -- Route correction: the midpoint package is now discharged by the earlier reseeded endpoint
  -- owner, so this theorem is its direct specialization to first-bad-time data.
  exact midpointEndpointMemCoreLocal
    A μ αbar ε hε hRule h_hasGradient h_gradUniform hμ h_angle hgrad_ne hεpos
    hαbar_spec hkε hδloc_pos hδloc_spec hseedAbs hτ_endpoint_le_alpha hseed_mem
    hseed_lt_initial hτ_short hleft hβmid hβmid_prefix hβmid_lt_initial hηmid_pos
    hηmid_extend

private lemma strictGoodSuffixEqBranchFalseLocal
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
    -- Rebuild the outer endpoint membership from the earlier fixed-endpoint owner.
    exact firstBadTimeEndpointMemLocal
      A μ αbar ε hε hRule h_hasGradient h_gradUniform hμ h_angle hgrad_ne hεpos
      hαbar_spec hkε hδloc_pos hδloc_spec hseedAbs hτ_endpoint_le_alpha hseed_mem
      hseed_lt_initial hτ_short hτ_eq hleft hτ_not_lt_initial hpkgτ
  -- The bad package already records that this endpoint cannot lie in the initial sublevel set.
  exact badSeedPackageFalseOfEndpointMem (A := A) (hpkg := hpkgτ) hendpoint_mem

/-- Helper for Theorem 2 5 4: the midpoint witness on the original ray repackages to one reseeded
strict-good local-cap datum at `seedAbs + βmid`. -/
private lemma midpointSeedReseededCoreDataLocal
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
    · -- The midpoint lies to the right of `τ / 2`, hence is positive.
      have hτ_half_lt_βmid : τ / 2 < βmid := lt_of_le_of_lt (le_max_left _ _) hβmid.1
      linarith [hτ_half_lt_βmid, hβmid.2]
    · exact hβmid.2
  have hτ_target : τ ∈ Set.Ioc βmid (min τ (βmid + δloc / 2)) := by
    refine ⟨hβmid.2, le_min le_rfl ?_⟩
    -- The midpoint stays to the right of `τ - δloc / 2`, so the endpoint is inside the local cap.
    have hτ_minus_lt_beta : τ - δloc / 2 < βmid :=
      lt_of_le_of_lt (le_max_right _ _) hβmid.1
    linarith
  -- Repackage the midpoint witness at the stable shifted strict-good target interface.
  exact shiftedStrictGoodSeedTargetData
    (A := A) (k := k) (αbar := αbar) (seedAbs := seedAbs) (gap := τ) (β := βmid)
    (t := τ) (δloc := δloc) hseedAbs hτ_endpoint_le_alpha hβmid_open hβmid_prefix
    (by
      refine ⟨ηmid, hηmid_pos, ?_⟩
      intro q hq
      exact hηmid_extend q hq)
    hτ_target

/-- Helper for Theorem 2 5 4: the reseeded bad package stores nonmembership of the absolute
outer endpoint `seedAbs + τ` after rewriting `seedMid' = seedAbs + βmid`. -/
private lemma midpointReseededEndpointNonmemLocal
    (A : InexactLineSearchMethod f g)
    {k : ℕ}
    {αbar δloc seedAbs seedMid' τ βmid : ℝ}
    (hseedMid'_eq : seedMid' = seedAbs + βmid)
    (hpkg_reseeded :
      badSeedPackage (k := k) A αbar δloc (seedMid' + (τ - βmid)) seedMid' (τ - βmid)) :
    A k + (seedAbs + τ) • ((‖A.d k‖)⁻¹ • A.d k) ∉ initialSublevelSet f A.x0 := by
  rcases hpkg_reseeded with ⟨_, _, _, _, _, _, _, hendpoint_nonmem⟩
  have hrewrite : seedMid' + (τ - βmid) = seedAbs + τ := by
    -- Rewrite the reseeded local endpoint back to the original absolute endpoint.
    rw [hseedMid'_eq]
    ring
  -- The bad package stores endpoint nonmembership exactly at that rewritten absolute endpoint.
  simpa [hrewrite, add_assoc, add_left_comm, add_comm] using hendpoint_nonmem

/-- Helper for Theorem 2 5 4: if the original outer endpoint is bad, the current midpoint data
already package the reseeded suffix into a fixed-endpoint bad package below the same cap. -/
private lemma reseededSuffixFirstBadPackageOfOuterEndpointNonmemLocal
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
        A k + (seedAbs + q) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0)
    (hendpoint_bad :
      A k + (seedAbs + τ) • ((‖A.d k‖)⁻¹ • A.d k) ∉ initialSublevelSet f A.x0) :
    ∃ seedMid' τ₂,
      seedMid' = seedAbs + βmid ∧
      seedMid' + τ₂ ≤ αbar ∧
      τ₂ ∈ Set.Ioc (0 : ℝ) (τ - βmid) ∧
      badSeedPackage (k := k) A αbar δloc (seedMid' + τ₂) seedMid' τ₂ := by
  let u : E := (‖A.d k‖)⁻¹ • A.d k
  have hmid_reseeded :
      let seedMid' : ℝ := seedAbs + βmid
      seedMid' ∈ Set.Icc (0 : ℝ) αbar ∧
        A k + seedMid' • u ∈ initialSublevelSet f A.x0 ∧
        τ - βmid ∈ Set.Ioc (0 : ℝ) (min (τ - βmid) (δloc / 2)) ∧
        (∃ η > 0, ∀ q ∈ Set.Ioc (0 : ℝ) (min (τ - βmid) η),
          A k + (seedMid' + q) • u ∈ initialSublevelSet f A.x0) := by
    -- Repackage the current midpoint witness at the reseeded midpoint seed.
    simpa [u] using
      midpointSeedReseededCoreDataLocal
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
    have hrewrite : seedMid' + (τ - βmid) = seedAbs + τ := by
      -- Rewrite the reseeded endpoint back to the original capped endpoint.
      rw [hseedMid'_eq]
      ring
    rw [hrewrite]
    exact hτ_endpoint_le_alpha
  have hseedMid'_lt_initial :
      f (A k + seedMid' • u) < f A.x0 := by
    -- The midpoint strict slack becomes the strict-good base value for the reseeded suffix.
    simpa [u, hseedMid'_eq, add_assoc, add_left_comm, add_comm] using hβmid_lt_initial
  have hshort_gap : τ - βmid ∈ Set.Ioc (0 : ℝ) (δloc / 2) := by
    -- The residual gap stays inside the same half-radius cap.
    exact ⟨hmid_gap.1, le_trans hmid_gap.2 (min_le_right _ _)⟩
  have hendpoint_reseeded_bad :
      A k + (seedMid' + (τ - βmid)) • u ∉ initialSublevelSet f A.x0 := by
    have hrewrite : seedMid' + (τ - βmid) = seedAbs + τ := by
      -- Rewrite the assumed outer bad endpoint into the reseeded local coordinate.
      rw [hseedMid'_eq]
      ring
    simpa [u, hrewrite, add_assoc, add_left_comm, add_comm] using hendpoint_bad
  obtain ⟨τ₂, hτ₂, _hτ₂_eq, _hleft₂, _hτ₂_not_lt_initial, hpkg₂⟩ :=
    strictGoodSuffixFirstBadPackageCore
      A μ αbar ε hε hRule h_hasGradient hμ h_angle hgrad_ne hεpos hαbar_spec
      hkε hδloc_pos hδloc_spec hseedMid' hseedMid'_cap_le_alpha hseedMid'_mem
      hseedMid'_lt_initial hshort_gap hpost_seed hendpoint_reseeded_bad
  have hτ₂_endpoint_le_alpha : seedMid' + τ₂ ≤ αbar := by
    -- The reseeded first-bad endpoint stays under the same admissible cap.
    linarith [hτ₂.2, hseedMid'_cap_le_alpha]
  exact ⟨seedMid', τ₂, hseedMid'_eq, hτ₂_endpoint_le_alpha, hτ₂, hpkg₂⟩

namespace Theorem254Support

/-- Helper for Theorem 2 5 4: the fixed-endpoint suffix bridge still needs the local acyclic
endpoint-reconstruction owner on this checker surface. -/
lemma strictGoodSuffixCoversCapLocal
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
        A k + (seedAbs + q) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0) :
    A k + (seedAbs + gap) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0 := by
  -- Route correction: split the first-bad suffix package into the fixed-endpoint equality and
  -- strict-inner branches, and close each branch with an earlier acyclic owner.
  by_contra hgap_bad
  obtain ⟨τ, hτ, hτ_eq, hleft, hτ_not_lt_initial, hpkgτ⟩ :=
    strictGoodSuffixFirstBadPackageCore
      A μ αbar ε hε hRule h_hasGradient hμ h_angle hgrad_ne hεpos hαbar_spec
      hkε hδloc_pos hδloc_spec hseedAbs hcap_le_alpha hseed_mem hseed_lt_initial hgap
      hseed_local hgap_bad
  have hτ_endpoint_le_alpha : seedAbs + τ ≤ αbar := by
    -- The first-bad suffix endpoint stays inside the original admissible cap.
    linarith [hτ.2, hcap_le_alpha]
  have hτ_short : τ ∈ Set.Ioc (0 : ℝ) (δloc / 2) := by
    -- The first-bad suffix endpoint inherits the same short half-radius bound as `gap`.
    exact ⟨hτ.1, le_trans hτ.2 hgap.2⟩
  obtain ⟨σ, hσ, hσ_eq, _hleftσ, hσ_not_lt_initial, _hpkgσ⟩ :=
    fixedEndpointSupFirstBadPackage
      A μ αbar ε hε hRule h_hasGradient h_gradUniform hμ h_angle hgrad_ne hεpos
      hαbar_spec hkε hδloc_pos hδloc_spec hτ_endpoint_le_alpha hpkgτ
  rcases eq_or_lt_of_le hσ.2 with hσ_eq_branch | hσ_lt
  · have hτ_eq :
        τ = sSup {β : ℝ | β ∈ Set.Icc (0 : ℝ) τ ∧
          ∀ t ∈ Set.Icc (0 : ℝ) β,
            A k + (seedAbs + t) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0} := by
      -- Rewrite the fixed-endpoint `sSup` identity along the equality branch `σ = τ`.
      simpa [hσ_eq_branch] using hσ_eq
    exact strictGoodSuffixEqBranchFalseLocal
      A μ αbar ε hε hRule h_hasGradient h_gradUniform hμ h_angle hgrad_ne hεpos
      hαbar_spec hkε hδloc_pos hδloc_spec hseedAbs hτ_endpoint_le_alpha hseed_mem
      hseed_lt_initial hτ_short hτ_eq hleft hτ_not_lt_initial hpkgτ
  · -- The strict inner branch is already impossible by the verified outer prefix.
    exact strictGoodSuffixStrictBranchFalseLocal
      A μ αbar ε δloc hε hRule h_hasGradient hμ h_angle hgrad_ne hεpos hαbar_spec
      hkε hδloc_spec hseedAbs hseed_mem hseed_lt_initial hτ_short hleft ⟨hσ.1, hσ_lt⟩
      hσ_not_lt_initial

end Theorem254Support

/-- Helper for Theorem 2 5 4: a reseeded suffix bad package with an endpoint still under the
global cap contradicts the package's own endpoint obstruction after the current import surface
rebuilds endpoint membership. -/
private lemma reseededSuffixBadPackageFalseLocal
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
  rcases badSeedPackageLocalCapData (A := A) (k := k) hτ₂_endpoint_le_alpha hpkg₂ with
    ⟨hseedMid, hcap_le_alpha, hseedMid_mem, hseedMid_lt_initial, hτ₂_short, hseed_local⟩
  have hendpoint_mem :
      A k + (seedMid' + τ₂) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0 := by
    -- The reseeded suffix package already matches the strict-good short-cap bridge exactly.
    exact Theorem254Support.strictGoodSuffixCoversCapLocal
      A μ αbar ε hε hRule h_hasGradient h_gradUniform hμ h_angle hgrad_ne hεpos
      hαbar_spec hkε hδloc_pos hδloc_spec hseedMid hcap_le_alpha hseedMid_mem
      hseedMid_lt_initial hτ₂_short hseed_local
  -- The bad package records that the same endpoint cannot belong to the initial sublevel set.
  exact badSeedPackageFalseOfEndpointMem (A := A) (hpkg := hpkg₂) hendpoint_mem

/-- Helper for Theorem 2 5 4: the current midpoint package forces the original outer endpoint
back into the initial sublevel set because any reseeded suffix bad package contradicts the
earlier fixed-endpoint contradiction owner. -/
private lemma midpointEndpointMemOfMidpointDataLocal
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
  by_contra hendpoint_bad
  obtain ⟨_seedMid', τ₂, _hseedMid'_eq, hτ₂_endpoint_le_alpha, _hτ₂, hpkg₂⟩ :=
    reseededSuffixFirstBadPackageOfOuterEndpointNonmemLocal
      A μ αbar ε hε hRule h_hasGradient h_gradUniform hμ h_angle hgrad_ne hεpos
      hαbar_spec hkε hδloc_pos hδloc_spec hseedAbs hτ_endpoint_le_alpha hseed_mem
      hseed_lt_initial hτ_short hβmid hβmid_prefix hβmid_lt_initial hηmid_pos
      hηmid_extend hendpoint_bad
  -- Route correction: the reseeded suffix package already matches the fixed-endpoint bad-seed
  -- interface, so the earlier contradiction owner closes the endpoint nonmembership directly.
  exact False.elim <|
    reseededSuffixBadPackageFalseLocal
      A μ αbar ε hε hRule h_hasGradient h_gradUniform hμ h_angle hgrad_ne hεpos
      hαbar_spec hkε hδloc_pos hδloc_spec hτ₂_endpoint_le_alpha hpkg₂

/-- Helper for Theorem 2 5 4: a strict-left good point on the normalized Goldstein ray bridges
the whole half-radius cap once the remaining obstruction is reduced to the shifted first-exit
contradiction. -/
private lemma prefix_goldsteinStrictLeftPointBridgesToCapHalfRadiusLite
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
    {γ a δloc η s : ℝ}
    (hδloc_pos : 0 < δloc)
    (hδloc_spec :
      ∀ ⦃y z : E⦄,
        y ∈ initialSublevelSet f A.x0 →
        z ∈ initialSublevelSet f A.x0 →
        dist y z ≤ δloc →
        ‖g y - g z‖ ≤ (ε * Real.sin μ) / 4)
    (hγ : γ ∈ Set.Icc (0 : ℝ) αbar)
    (hy : A k + γ • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0)
    (hγ_lt_initial : f (A k + γ • ((‖A.d k‖)⁻¹ • A.d k)) < f A.x0)
    (_hγ_lt_a : γ < a)
    (ha_le : a ≤ αbar)
    (hη_pos : 0 < η)
    (hη_extend :
      ∀ s' ∈ Set.Ioc γ (min a (γ + η)),
        A k + s' • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0)
    (hs : s ∈ Set.Ioc γ (min a (γ + δloc / 2))) :
    A k + s • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0 := by
  let u : E := (‖A.d k‖)⁻¹ • A.d k
  have hs_le_alpha : s ≤ αbar := le_trans (le_trans hs.2 (min_le_left _ _)) ha_le
  by_contra hs_bad
  have hgap : s - γ ∈ Set.Ioc (0 : ℝ) (δloc / 2) := by
    constructor
    · linarith [hs.1]
    · have hs_le_shift : s ≤ γ + δloc / 2 := le_trans hs.2 (min_le_right _ _)
      linarith
  have hseed_local :
      ∃ η0 > 0, ∀ q ∈ Set.Ioc (0 : ℝ) (min (s - γ) η0),
        A k + (γ + q) • u ∈ initialSublevelSet f A.x0 := by
    refine ⟨η, hη_pos, ?_⟩
    intro q hq
    -- Convert the original absolute right-neighborhood into local seeded coordinates.
    exact strictGoodSeedNeighborhoodToLocalSeed
      (A := A) (γ := γ) (a := a) (η := η) (s := s) (δloc := δloc) hη_extend hs q hq
  obtain ⟨τ, βmid, hτ, hτ_eq, hleft, hτ_not_lt_initial, hβmid, hβmid_prefix,
      hβmid_lt_initial, ηmid, hηmid_pos, hηmid_extend⟩ :=
    seededPrefixFirstBadTimeData
      A μ αbar ε hε hRule h_hasGradient hμ h_angle hgrad_ne hεpos hαbar_spec
      hkε hδloc_pos hδloc_spec hγ
      (by
        have hrewrite : γ + (s - γ) = s := by ring
        rw [hrewrite]
        exact hs_le_alpha)
      hy hγ_lt_initial hgap hseed_local <| by
        simpa [u, add_assoc, add_left_comm, add_comm] using hs_bad
  have hτ_short : τ ∈ Set.Ioc (0 : ℝ) (δloc / 2) := by
    exact ⟨hτ.1, le_trans hτ.2 hgap.2⟩
  have hτ_endpoint_le_alpha : γ + τ ≤ αbar := by
    have hγτ_le_s : γ + τ ≤ s := by
      linarith [hτ.2]
    exact le_trans hγτ_le_s hs_le_alpha
  have hηmid_extend_short :
      ∀ q ∈ Set.Ioc βmid (min τ (βmid + ηmid)),
        A k + (γ + q) • u ∈ initialSublevelSet f A.x0 := by
    intro q hq
    have hq_long : q ∈ Set.Ioc βmid (min (s - γ) (βmid + ηmid)) := by
      refine ⟨hq.1, le_min ?_ ?_⟩
      · exact le_trans (le_trans hq.2 (min_le_left _ _)) hτ.2
      · exact le_trans hq.2 (min_le_right _ _)
    exact hηmid_extend q hq_long
  have hτ_mem :
      A k + (γ + τ) • u ∈ initialSublevelSet f A.x0 := by
    -- Route correction: use the local midpoint-to-endpoint bridge, which reduces the remaining
    -- contradiction to the earlier fixed-endpoint bad-seed owner on the reseeded suffix package.
    simpa [u, add_assoc, add_left_comm, add_comm] using
      midpointEndpointMemOfMidpointDataLocal
        A μ αbar ε hε hRule h_hasGradient h_gradUniform hμ h_angle hgrad_ne hεpos
        hαbar_spec hkε hδloc_pos hδloc_spec hγ hτ_endpoint_le_alpha hy
        hγ_lt_initial hτ_short hβmid hβmid_prefix hβmid_lt_initial
        hηmid_pos hηmid_extend_short
  have hτ_prefix :
      ∀ t ∈ Set.Icc (0 : ℝ) τ,
        A k + (γ + t) • u ∈ initialSublevelSet f A.x0 := by
    intro t ht
    rcases eq_or_lt_of_le ht.2 with h_eq | h_lt
    · simpa [h_eq, u, add_assoc, add_left_comm, add_comm] using hτ_mem
    · exact hleft t ht h_lt
  have hτ_lt_delta : τ < δloc := by
    linarith [hτ_short.2, hδloc_pos]
  have hτ_lt_initial :
      f (A k + (γ + τ) • u) < f A.x0 := by
    -- Once the endpoint is back in the sublevel set, strict slack propagates along the prefix.
    simpa [u] using
      shiftedGoodPrefixEndpoint_strictSlack_lt_initial
        A μ αbar ε δloc hε hRule h_hasGradient hμ h_angle hgrad_ne hεpos hαbar_spec
        hkε hδloc_spec hγ hy hγ_lt_initial ⟨hτ.1, hτ_lt_delta⟩ hτ_prefix
  exact hτ_not_lt_initial hτ_lt_initial

/-- Helper for Theorem 2 5 4: once the accepted normalized-ray good-prefix supremum reaches a
strict-left point below the suffix start, the remaining bridge forces the prefix up to the cap. -/
private lemma prefix_goldsteinGoodPrefixSup_reachesCapLite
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
    {β τ a : ℝ}
    (Good : ℝ → Prop)
    (hS_nonempty : ({γ : ℝ | Good γ} : Set ℝ).Nonempty)
    (hS_bdd : BddAbove {γ : ℝ | Good γ})
    (hτ_eq : τ = sSup {γ : ℝ | Good γ})
    (hGood_bounds : ∀ ⦃γ : ℝ⦄, Good γ → γ ∈ Set.Icc (0 : ℝ) β)
    (hGood_prefix :
      ∀ ⦃γ s : ℝ⦄, Good γ →
        s ∈ Set.Icc (0 : ℝ) γ →
        A k + s • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0)
    (hmkGood :
      ∀ {γ : ℝ},
        γ ∈ Set.Icc (0 : ℝ) β →
        (∀ s ∈ Set.Icc (0 : ℝ) γ,
          A k + s • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0) →
        Good γ)
    (ha : a ∈ Set.Icc (0 : ℝ) β)
    (hτ : τ ∈ Set.Ioc (0 : ℝ) β)
    (hβ_le : β ≤ αbar)
    (hτ_lt_a : τ < a) :
    False := by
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
  obtain ⟨δloc, hδloc_pos, hδloc_spec⟩ :=
    uniformContinuousOn_norm_sub_le_of_dist_le h_gradUniform hquarter_pos
  let γcut : ℝ := max (τ / 2) (τ - δloc / 2)
  have hγcut_lt_τ : γcut < τ := by
    rw [show γcut = max (τ / 2) (τ - δloc / 2) by rfl, max_lt_iff]
    constructor
    · nlinarith [hτ.1]
    · linarith [hδloc_pos]
  have hγcut_lt_sup : γcut < sSup {γ : ℝ | Good γ} := by
    simpa [hτ_eq] using hγcut_lt_τ
  obtain ⟨γ, hγS, hγcut_lt_γ⟩ :=
    exists_lt_of_lt_csSup hS_nonempty hγcut_lt_sup
  have hγ : Good γ := by
    simpa using hγS
  have hγ_bounds : γ ∈ Set.Icc (0 : ℝ) β := hGood_bounds hγ
  have hγ_le_τ : γ ≤ τ := by
    rw [hτ_eq]
    exact le_csSup hS_bdd (by simpa using hγ)
  have hγ_pos : 0 < γ := by
    have hτ_half_lt_γ : τ / 2 < γ := lt_of_le_of_lt (le_max_left _ _) hγcut_lt_γ
    linarith
  have hγ_lt_a : γ < a := lt_of_le_of_lt hγ_le_τ hτ_lt_a
  have hγ_mem :
      A k + γ • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0 :=
    hGood_prefix hγ ⟨hγ_bounds.1, le_rfl⟩
  have hγ_lt_initial :
      f (A k + γ • ((‖A.d k‖)⁻¹ • A.d k)) < f A.x0 := by
    have hgood_interval :
        ∀ s ∈ Set.Icc (0 : ℝ) γ,
          A k + s • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0 := by
      intro s hs
      exact hGood_prefix hγ hs
    -- The strict-left prefix stays below the initial level by the normalized-ray decrease owner.
    exact normalizedRayValue_lt_initial_on_Ioc_goodInterval
      A μ αbar ε hε hRule h_hasGradient hμ h_angle hgrad_ne hεpos hαbar_spec
      hkε (show (0 : ℝ) ≤ 0 by norm_num) hγ_pos (le_trans hγ_bounds.2 hβ_le)
      hgood_interval γ ⟨hγ_pos, le_rfl⟩
  have hγ_memαbar : γ ∈ Set.Icc (0 : ℝ) αbar := ⟨hγ_bounds.1, le_trans hγ_bounds.2 hβ_le⟩
  obtain ⟨η, hη_pos, hη_extend⟩ :=
    goldsteinGoodPointExtendsRightBeforeCap
      A μ αbar ε hε hRule h_hasGradient hμ h_angle hgrad_ne hεpos hαbar_spec
      hkε hγ_memαbar hγ_mem hγ_lt_a (le_trans ha.2 hβ_le)
  let b : ℝ := min a (γ + δloc / 2)
  have hb : b ∈ Set.Icc (0 : ℝ) β := by
    refine ⟨?_, ?_⟩
    · dsimp [b]
      have hγ_half_nonneg : 0 ≤ γ + δloc / 2 := by linarith
      exact le_min ha.1 hγ_half_nonneg
    · exact le_trans (min_le_left _ _) ha.2
  have hτ_lt_b : τ < b := by
    dsimp [b]
    refine lt_min hτ_lt_a ?_
    have hτ_lt_shift : τ < γ + δloc / 2 := by
      have hshift_lt_γ : τ - δloc / 2 < γ := lt_of_le_of_lt (le_max_right _ _) hγcut_lt_γ
      linarith
    exact hτ_lt_shift
  have hγ_le_b : γ ≤ b := by
    -- The half-radius cap still lies to the right of the chosen strict-left point `γ`.
    dsimp [b]
    refine le_min ?_ ?_
    · exact le_trans hγ_le_τ hτ_lt_a.le
    · linarith
  have hb_good : Good b := by
    -- Extend the old prefix to `b` through one dedicated bridge lemma.
    refine goodPrefixExtendToCap
      (ray := fun s : ℝ ↦ A k + s • ((‖A.d k‖)⁻¹ • A.d k))
      Good hGood_prefix hmkGood hγ hb hγ_le_b ?_
    intro s hs
    exact prefix_goldsteinStrictLeftPointBridgesToCapHalfRadiusLite
      A μ αbar ε hε hRule h_hasGradient h_gradUniform hμ h_angle hgrad_ne hεpos
      hαbar_spec hkε hδloc_pos hδloc_spec hγ_memαbar hγ_mem hγ_lt_initial hγ_lt_a
      (le_trans ha.2 hβ_le) hη_pos hη_extend <| by
        simpa [b] using hs
  have hb_le_τ : b ≤ τ := by
    rw [hτ_eq]
    exact le_csSup hS_bdd (by simpa using hb_good)
  exact (not_lt_of_ge hb_le_τ hτ_lt_b).elim

/-- Helper for Theorem 2 5 4: once the good-prefix supremum reaches the strict suffix interval,
the endpoint itself already lies in the initial sublevel set. -/
private lemma prefix_goldsteinAcceptedPrefixSup_mem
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
    {β τ a : ℝ}
    (Good : ℝ → Prop)
    (hS_nonempty : ({γ : ℝ | Good γ} : Set ℝ).Nonempty)
    (hS_bdd : BddAbove {γ : ℝ | Good γ})
    (hτ_eq : τ = sSup {γ : ℝ | Good γ})
    (hτ_pos : 0 < τ)
    (hτ_le : τ ≤ β)
    (hGood_bounds : ∀ ⦃γ : ℝ⦄, Good γ → γ ∈ Set.Icc (0 : ℝ) β)
    (hGood_prefix :
      ∀ ⦃γ s : ℝ⦄, Good γ →
        s ∈ Set.Icc (0 : ℝ) γ →
        A k + s • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0)
    (hmkGood :
      ∀ {γ : ℝ},
        γ ∈ Set.Icc (0 : ℝ) β →
        (∀ s ∈ Set.Icc (0 : ℝ) γ,
          A k + s • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0) →
        Good γ)
    (ha : a ∈ Set.Icc (0 : ℝ) β)
    (hsuffix_mem :
      ∀ s ∈ Set.Icc a β,
        A k + s • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0)
    (hβ_le : β ≤ αbar) :
    A k + τ • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0 := by
  have ha_le_τ : a ≤ τ := by
    by_contra hnot
    have hτ_lt_a : τ < a := lt_of_not_ge hnot
    -- Route correction: isolate the `τ < a` contradiction behind the dedicated cap bridge.
    exact prefix_goldsteinGoodPrefixSup_reachesCapLite
      A μ αbar ε hε hRule h_hasGradient h_gradUniform hμ h_angle hgrad_ne hεpos
      hαbar_spec hkε Good hS_nonempty hS_bdd hτ_eq hGood_bounds hGood_prefix hmkGood
      ha ⟨hτ_pos, hτ_le⟩ hβ_le hτ_lt_a
  -- Once `τ` enters the strict suffix interval, suffix membership gives the endpoint directly.
  exact hsuffix_mem τ ⟨ha_le_τ, hτ_le⟩

/-- Helper for Theorem 2 5 4: once the good-prefix supremum endpoint is inside the initial
sublevel set, the derivative-extension argument forces that endpoint to equal the full step. -/
private lemma prefix_goldsteinAcceptedPrefixSup_eq_endpoint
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
    (hαbar_pos : 0 < αbar)
    (hαbar_spec :
      ∀ ⦃y z : E⦄,
        y ∈ initialSublevelSet f A.x0 →
        z ∈ initialSublevelSet f A.x0 →
        dist y z ≤ αbar →
        ‖g y - g z‖ ≤ (ε * Real.sin μ) / 2)
    {k : ℕ}
    (hkε : ε ≤ ‖g (A k)‖)
    {β τ : ℝ}
    (Good : ℝ → Prop)
    (hS_bdd : BddAbove {γ : ℝ | Good γ})
    (hτ_eq : τ = sSup {γ : ℝ | Good γ})
    (hmkGood :
      ∀ {γ : ℝ},
        γ ∈ Set.Icc (0 : ℝ) β →
        (∀ s ∈ Set.Icc (0 : ℝ) γ,
          A k + s • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0) →
        Good γ)
    (hk_mem : A k ∈ initialSublevelSet f A.x0)
    (hτ_mem :
      A k + τ • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0)
    (hτ_pos : 0 < τ)
    (hτ_le : τ ≤ β)
    (hβ_le : β ≤ αbar)
    (hleft :
      ∀ s ∈ Set.Icc (0 : ℝ) τ, s < τ →
        A k + s • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0) :
    τ = β := by
  have hmu_le_pi_div_two : μ ≤ Real.pi / 2 := by
    have hang_nonneg : 0 ≤ InnerProductGeometry.angle (A.d 0) (-(g (A 0))) :=
      InnerProductGeometry.angle_nonneg _ _
    have hang_le : InnerProductGeometry.angle (A.d 0) (-(g (A 0))) ≤ Real.pi / 2 - μ :=
      h_angle 0 (hgrad_ne 0)
    linarith
  have hmu_lt_pi : μ < Real.pi := by
    linarith [Real.pi_pos, hmu_le_pi_div_two]
  have hsin_pos : 0 < Real.sin μ := Real.sin_pos_of_pos_of_lt_pi hμ hmu_lt_pi
  have hαbar_nonneg : 0 ≤ αbar := hαbar_pos.le
  have hhalf_nonneg : 0 ≤ (ε * Real.sin μ) / 2 := by
    have hzero := hαbar_spec hk_mem hk_mem (by simpa using hαbar_nonneg)
    simpa using hzero
  have hε_nonneg : 0 ≤ ε := by
    nlinarith [hhalf_nonneg, hsin_pos]
  rcases eq_or_lt_of_le hτ_le with hEq | hLt
  · exact hEq
  · have hτ_memIcc : τ ∈ Set.Icc (0 : ℝ) αbar := by
      exact ⟨hτ_pos.le, le_trans hτ_le hβ_le⟩
    have hτ_deriv_neg :
        deriv (LineSearch.profile f (A k) ((‖A.d k‖)⁻¹ • A.d k)) τ < 0 := by
      have hderiv_le :
          deriv (LineSearch.profile f (A k) ((‖A.d k‖)⁻¹ • A.d k)) τ ≤
            -((ε * Real.sin μ) / 2) :=
        goldsteinNormalizedRayDerivLeNegHalfGap
          A μ αbar ε hε hRule h_hasGradient hμ h_angle hgrad_ne hαbar_spec
          hkε hτ_memIcc hτ_mem
      rcases eq_or_lt_of_le hε_nonneg with hε_zero | hε_pos
      · let u : E := (‖A.d k‖)⁻¹ • A.d k
        let y : E := A k + τ • u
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
        have hdist_le : dist (A k) y ≤ αbar := by
          calc
            dist (A k) y = ‖τ • u‖ := by
              simp [y, dist_eq_norm, sub_eq_add_neg, add_comm]
            _ = |τ| * ‖u‖ := norm_smul τ u
            _ = τ := by
              rw [hu_norm, abs_of_nonneg hτ_pos.le]
              simp
            _ ≤ αbar := le_trans hτ_le hβ_le
        have hGradAt : HasGradientVectorAt f (g y) y := h_hasGradient y hτ_mem
        have hgrad_close : ‖g y - g (A k)‖ ≤ 0 := by
          simpa [y, hε_zero.symm] using
            hαbar_spec hτ_mem hk_mem (by simpa [y, dist_comm] using hdist_le)
        have hgrad_eq : g y = g (A k) := by
          have hsub_eq_zero : g y - g (A k) = 0 := by
            apply norm_eq_zero.mp
            exact le_antisymm hgrad_close (norm_nonneg _)
          exact sub_eq_zero.mp hsub_eq_zero
        have hderiv_eq :
            deriv (LineSearch.profile f (A k) u) τ = inner ℝ (g (A k)) u := by
          have hderiv_y :
              deriv (LineSearch.profile f (A k) u) τ = inner ℝ (g y) u := by
            simpa [y] using
              (hGradAt.deriv_lineSearchObjective_apply :
                deriv (LineSearch.profile f (A k) u) τ = inner ℝ (g y) u)
          simpa [hgrad_eq] using hderiv_y
        have hbase_neg : inner ℝ (g (A k)) u < 0 := by
          dsimp [u]
          rw [inner_smul_right]
          exact mul_neg_of_pos_of_neg (inv_pos.mpr (norm_pos_iff.mpr hdk_ne)) hdesc
        simpa [u] using hderiv_eq.trans_lt hbase_neg
      · have hhalf_pos : 0 < (ε * Real.sin μ) / 2 := by
          positivity
        linarith
    obtain ⟨η, hη_pos, hη_extend⟩ :=
      normalizedRayExtendPastOfEndpointDerivNeg
        (x := A k) (x0 := A.x0) (u := ((‖A.d k‖)⁻¹ • A.d k))
        (τ := τ) (αbar := αbar)
        (lt_of_lt_of_le hLt hβ_le)
        hτ_mem
        (by simpa using hτ_deriv_neg)
    have hη_extendβ :
        ∀ s ∈ Set.Ioc τ (min β (τ + η)),
          A k + s • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0 := by
      intro s hs
      have hs_full : s ∈ Set.Ioc τ (min αbar (τ + η)) := by
        refine ⟨hs.1, le_min ?_ (le_trans hs.2 (min_le_right _ _))⟩
        exact le_trans (le_trans hs.2 (min_le_left _ _)) hβ_le
      exact hη_extend s hs_full
    have hβ_good :
        min β (τ + η / 2) ∈ Set.Icc (0 : ℝ) β ∧
          ∀ s ∈ Set.Icc (0 : ℝ) (min β (τ + η / 2)),
            A k + s • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0 := by
      -- Enlarge the old good prefix using the derivative-produced right extension.
      exact
        goldsteinGoodPrefix_extend
          (A := A) (k := k) (αbar := β) (τ := τ) (η := η)
          hτ_pos hLt hη_pos hτ_mem hleft hη_extendβ
    have hβ_gt : τ < min β (τ + η / 2) := by
      apply lt_min
      · exact hLt
      · linarith
    have hβ_good' : Good (min β (τ + η / 2)) := by
      exact hmkGood hβ_good.1 hβ_good.2
    have hβ_le_τ : min β (τ + η / 2) ≤ τ := by
      rw [hτ_eq]
      have hβ_good_sup : Good (min β (sSup {γ : ℝ | Good γ} + η / 2)) := by
        simpa [hτ_eq] using hβ_good'
      exact le_csSup hS_bdd hβ_good_sup
    exact (not_lt_of_ge hβ_le_τ hβ_gt).elim

/-- Helper for Theorem 2 5 4: every strict-left scalar below the accepted-prefix supremum is
already covered by one earlier verified good prefix. -/
private lemma prefix_goldsteinAcceptedSegmentLeftPrefix_memBeforeSupLite
    {x0 : E}
    (ray : ℝ → E)
    (Good : ℝ → Prop)
    {τ : ℝ}
    (hGood_nonempty : ∃ γ : ℝ, Good γ)
    (hGood_prefix :
      ∀ ⦃γ s : ℝ⦄, Good γ → s ∈ Set.Icc (0 : ℝ) γ → ray s ∈ initialSublevelSet f x0)
    (hτ_eq : τ = sSup {γ : ℝ | Good γ}) :
    ∀ s ∈ Set.Icc (0 : ℝ) τ, s < τ → ray s ∈ initialSublevelSet f x0 := by
  intro s hs hs_lt
  -- Every strict-left time is already captured by an earlier good prefix below the `sSup`.
  exact goodPrefixMemOfLtCsSup x0 ray Good hGood_nonempty hGood_prefix hs.1 <| by
    simpa [hτ_eq] using hs_lt

/-- Helper for Theorem 2 5 4: once the accepted good-prefix supremum reaches the strict suffix
interval, the supremum endpoint already lies in the initial sublevel set. -/
private lemma prefix_goldsteinAcceptedSegmentSup_memLite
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
    {β τ a : ℝ}
    (Good : ℝ → Prop)
    (hS_nonempty : ({γ : ℝ | Good γ} : Set ℝ).Nonempty)
    (hS_bdd : BddAbove {γ : ℝ | Good γ})
    (hτ_eq : τ = sSup {γ : ℝ | Good γ})
    (hτ_pos : 0 < τ)
    (hτ_le : τ ≤ β)
    (hGood_bounds : ∀ ⦃γ : ℝ⦄, Good γ → γ ∈ Set.Icc (0 : ℝ) β)
    (hGood_prefix :
      ∀ ⦃γ s : ℝ⦄, Good γ →
        s ∈ Set.Icc (0 : ℝ) γ →
        A k + s • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0)
    (hmkGood :
      ∀ {γ : ℝ},
        γ ∈ Set.Icc (0 : ℝ) β →
        (∀ s ∈ Set.Icc (0 : ℝ) γ,
          A k + s • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0) →
        Good γ)
    (ha : a ∈ Set.Icc (0 : ℝ) β)
    (hsuffix_mem :
      ∀ s ∈ Set.Icc a β,
        A k + s • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0)
    (hβ_le : β ≤ αbar) :
    A k + τ • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0 := by
  -- Route correction: keep the accepted-segment proof thin and delegate the endpoint-membership.
  exact
    prefix_goldsteinAcceptedPrefixSup_mem
      A μ αbar ε hε hRule h_hasGradient h_gradUniform hμ h_angle hgrad_ne hεpos
      hαbar_spec hkε Good hS_nonempty hS_bdd hτ_eq hτ_pos hτ_le hGood_bounds
      hGood_prefix hmkGood ha hsuffix_mem hβ_le

/-- Helper for Theorem 2 5 4: once the accepted-prefix supremum endpoint is known to stay in the
initial sublevel set, the canonical endpoint-closure theorem forces `τ = β`. -/
private lemma prefix_goldsteinAcceptedSegmentSup_eq_endpointLite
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
    (hαbar_pos : 0 < αbar)
    (hαbar_spec :
      ∀ ⦃y z : E⦄,
        y ∈ initialSublevelSet f A.x0 →
        z ∈ initialSublevelSet f A.x0 →
        dist y z ≤ αbar →
        ‖g y - g z‖ ≤ (ε * Real.sin μ) / 2)
    {k : ℕ}
    (hkε : ε ≤ ‖g (A k)‖)
    {β τ : ℝ}
    (Good : ℝ → Prop)
    (hS_bdd : BddAbove {γ : ℝ | Good γ})
    (hτ_eq : τ = sSup {γ : ℝ | Good γ})
    (hmkGood :
      ∀ {γ : ℝ},
        γ ∈ Set.Icc (0 : ℝ) β →
        (∀ s ∈ Set.Icc (0 : ℝ) γ,
          A k + s • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0) →
        Good γ)
    (hk_mem : A k ∈ initialSublevelSet f A.x0)
    (hτ_mem :
      A k + τ • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0)
    (hτ_pos : 0 < τ)
    (hτ_le : τ ≤ β)
    (hβ_le : β ≤ αbar)
    (hleft :
      ∀ s ∈ Set.Icc (0 : ℝ) τ, s < τ →
        A k + s • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0) :
    τ = β := by
  -- Route correction: once the supremum endpoint is good, reuse the canonical endpoint theorem.
  exact
    prefix_goldsteinAcceptedPrefixSup_eq_endpoint
      A μ αbar ε hε hRule h_hasGradient hμ h_angle hgrad_ne hαbar_pos hαbar_spec
      hkε Good hS_bdd hτ_eq hmkGood hk_mem hτ_mem hτ_pos hτ_le hβ_le hleft

/-- Helper for Theorem 2 5 4: once an accepted Goldstein step is small enough to stay inside the
fixed uniform-continuity radius, the whole normalized accepted segment stays in the sublevel set. -/
private lemma prefix_goldsteinAcceptedSegment_memInitialSublevelSet_of_leRadiusLite
    (A : InexactLineSearchMethod f g)
    [IsClosed (initialSublevelSet f A.x0)]
    (μ ρ αbar ε : ℝ)
    (hε : A.ε = 0)
    (hρ : GoldsteinParameters ρ)
    (hRule : InexactLineSearchMethod.FixedAcceptanceRule A)
    (hstep :
      ∀ k : ℕ, g (A k) ≠ 0 →
        0 < A.α k ∧
          f (A k + A.α k • A.d k) ≤
            f (A k) + ρ * A.α k * inner ℝ (g (A k)) (A.d k) ∧
          f (A k) + (1 - ρ) * A.α k * inner ℝ (g (A k)) (A.d k) ≤
            f (A k + A.α k • A.d k))
    (h_hasGradient :
      ∀ y ∈ initialSublevelSet f A.x0, HasGradientVectorAt f (g y) y)
    (h_gradUniform : UniformContinuousOn g (initialSublevelSet f A.x0))
    (hμ : 0 < μ)
    (h_angle :
      ∀ k : ℕ, g (A k) ≠ 0 →
        InnerProductGeometry.angle (A.d k) (-(g (A k))) ≤ Real.pi / 2 - μ)
    (hgrad_ne : ∀ k : ℕ, g (A k) ≠ 0)
    (hεpos : 0 < ε)
    (hαbar_pos : 0 < αbar)
    (hαbar_spec :
      ∀ ⦃y z : E⦄,
        y ∈ initialSublevelSet f A.x0 →
        z ∈ initialSublevelSet f A.x0 →
        dist y z ≤ αbar →
        ‖g y - g z‖ ≤ (ε * Real.sin μ) / 2)
    {k : ℕ}
    (hkε : ε ≤ ‖g (A k)‖)
    {β : ℝ}
    (hβ_pos : 0 < β)
    (hβ_le : β ≤ αbar)
    (hstep_segment :
      A (k + 1) = A k + β • ((‖A.d k‖)⁻¹ • A.d k)) :
    ∀ s ∈ Set.Icc (0 : ℝ) β,
      A k + s • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0 := by
  have hmem : ∀ n : ℕ, A n ∈ initialSublevelSet f A.x0 :=
    inexactLineSearchIterates_mem_initialSublevelSet A hε hRule hgrad_ne
  rcases hstep k (hgrad_ne k) with ⟨hα_pos, hUpper, _⟩
  have hendpoint :
      A k + β • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0 :=
    goldsteinAcceptedEndpoint_memInitialSublevelSet A (hmem (k + 1)) hstep_segment
  have hendpoint_lt :
      f (A k + β • ((‖A.d k‖)⁻¹ • A.d k)) < f A.x0 :=
    goldsteinAcceptedEndpoint_lt_initial A ρ hε hρ (hgrad_ne k) (hmem k) hα_pos hUpper
      hstep_segment
  have hendpoint_cont :
      ContinuousWithinAt
        (fun s : ℝ ↦ f (A k + s • ((‖A.d k‖)⁻¹ • A.d k)))
        (Set.Icc (0 : ℝ) β) β :=
    goldsteinAcceptedEndpointContinuousWithinAt A h_hasGradient hendpoint
  have hseed :
      ∃ δ > 0, δ ≤ αbar ∧
        ∀ s ∈ Set.Icc (0 : ℝ) δ,
          A k + s • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0 :=
    goldsteinNormalizedRayHasInitialGoodPrefix
      A αbar hε hRule h_hasGradient hgrad_ne hαbar_pos k
  have hsuffix :
      ∃ δ > 0, ∀ s ∈ Set.Icc (max 0 (β - δ)) β,
        f (A k + s • ((‖A.d k‖)⁻¹ • A.d k)) < f A.x0 :=
    goldsteinAcceptedEndpointHasLeftStrictSuffix
      (fun s : ℝ ↦ A k + s • ((‖A.d k‖)⁻¹ • A.d k))
      hendpoint_lt hendpoint_cont
  let ray : ℝ → E := fun s ↦ A k + s • ((‖A.d k‖)⁻¹ • A.d k)
  let Good : ℝ → Prop := fun γ ↦
    γ ∈ Set.Icc (0 : ℝ) β ∧
      ∀ s ∈ Set.Icc (0 : ℝ) γ, ray s ∈ initialSublevelSet f A.x0
  let S : Set ℝ := {γ : ℝ | Good γ}
  rcases hseed with ⟨δ0, hδ0_pos, hδ0_le, hδ0_prefix⟩
  let δ : ℝ := min δ0 β
  have hδ_pos : 0 < δ := by
    dsimp [δ]
    exact lt_min hδ0_pos hβ_pos
  have hδ_good : Good δ := by
    refine ⟨?_, ?_⟩
    · dsimp [δ]
      exact ⟨hδ_pos.le, min_le_right _ _⟩
    · intro s hs
      exact hδ0_prefix s ⟨hs.1, le_trans hs.2 (min_le_left _ _)⟩
  have hGood_nonempty : ∃ γ : ℝ, Good γ := ⟨δ, hδ_good⟩
  have hS_nonempty : S.Nonempty := by
    exact ⟨δ, by simpa [S] using hδ_good⟩
  have hS_bdd : BddAbove S := by
    refine ⟨β, ?_⟩
    intro γ hγS
    exact (show Good γ from by simpa [S] using hγS).1.2
  let τ : ℝ := sSup S
  have hτ_pos : 0 < τ := by
    have hδ_le_τ : δ ≤ τ := by
      exact le_csSup hS_bdd (by simpa [S, τ] using hδ_good)
    exact lt_of_lt_of_le hδ_pos hδ_le_τ
  have hτ_le : τ ≤ β := by
    exact csSup_le hS_nonempty fun γ hγS ↦ (show Good γ from by simpa [S] using hγS).1.2
  have hGood_prefix :
      ∀ ⦃γ s : ℝ⦄, Good γ → s ∈ Set.Icc (0 : ℝ) γ → ray s ∈ initialSublevelSet f A.x0 := by
    intro γ s hγ hs
    exact hγ.2 s hs
  have hτ_csSup :
      τ = sSup {γ : ℝ | Good γ} := by
    rfl
  have hleft :
      ∀ s ∈ Set.Icc (0 : ℝ) τ, s < τ → ray s ∈ initialSublevelSet f A.x0 := by
    -- Every strict-left time is already covered by one earlier verified good prefix.
    exact
      prefix_goldsteinAcceptedSegmentLeftPrefix_memBeforeSupLite
        ray Good hGood_nonempty hGood_prefix hτ_csSup
  rcases hsuffix with ⟨δs, hδs_pos, hsuffix⟩
  let a : ℝ := max 0 (β - δs)
  have ha : a ∈ Set.Icc (0 : ℝ) β := by
    refine ⟨?_, ?_⟩
    · dsimp [a]
      exact le_max_left _ _
    · dsimp [a]
      refine max_le hβ_pos.le ?_
      exact sub_le_self _ hδs_pos.le
  have hsuffix_mem :
      ∀ s ∈ Set.Icc a β, ray s ∈ initialSublevelSet f A.x0 := by
    intro s hs
    exact mem_initialSublevelSet.mpr <| le_of_lt <| hsuffix s <| by
      simpa [a] using hs
  have hGood_bounds :
      ∀ ⦃γ : ℝ⦄, Good γ → γ ∈ Set.Icc (0 : ℝ) β := by
    intro γ hγ
    exact hγ.1
  have hGood_prefix_mem :
      ∀ ⦃γ s : ℝ⦄, Good γ →
        s ∈ Set.Icc (0 : ℝ) γ →
        A k + s • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0 := by
    intro γ s hγ hs
    simpa [ray] using hGood_prefix hγ hs
  have hmkGood :
      ∀ {γ : ℝ},
        γ ∈ Set.Icc (0 : ℝ) β →
        (∀ s ∈ Set.Icc (0 : ℝ) γ,
          A k + s • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0) →
        Good γ := by
    intro γ hγ hprefix
    refine ⟨hγ, ?_⟩
    intro s hs
    simpa [ray] using hprefix s hs
  have hleft_mem :
      ∀ s ∈ Set.Icc (0 : ℝ) τ, s < τ →
        A k + s • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0 := by
    intro s hs hs_lt
    simpa [ray] using hleft s hs hs_lt
  have hτ_mem : ray τ ∈ initialSublevelSet f A.x0 := by
    -- Route correction: split the old monolithic proof into endpoint membership and endpoint ID.
    simpa [ray] using
      prefix_goldsteinAcceptedSegmentSup_memLite
        A μ αbar ε hε hRule h_hasGradient h_gradUniform hμ h_angle hgrad_ne hεpos
        hαbar_spec hkε Good hS_nonempty hS_bdd hτ_csSup hτ_pos hτ_le hGood_bounds
        hGood_prefix_mem hmkGood ha (by
          intro s hs
          simpa [ray] using hsuffix_mem s hs) hβ_le
  have hτ_eq : τ = β := by
    exact
      prefix_goldsteinAcceptedSegmentSup_eq_endpointLite
        A μ αbar ε hε hRule h_hasGradient hμ h_angle hgrad_ne hαbar_pos hαbar_spec
        hkε Good hS_bdd hτ_csSup hmkGood (hmem k) (by simpa [ray] using hτ_mem)
        hτ_pos hτ_le hβ_le hleft_mem
  intro s hs
  rcases eq_or_lt_of_le hs.2 with hs_eq | hs_lt
  · -- The accepted endpoint itself is the `sSup` endpoint after proving `τ = β`.
    simpa [ray, hτ_eq, hs_eq] using hτ_mem
  · -- Every strict interior point lies in an earlier good prefix below the final supremum.
    exact hleft_mem s (by simpa [hτ_eq] using hs) (by simpa [hτ_eq] using hs_lt)

/-- Helper for Theorem 2 5 4: along the extracted subsequence of accepted Goldstein steps,
smallness of the normalized step length eventually puts the whole accepted segment inside the
initial sublevel set. -/
private lemma prefix_goldsteinEventuallyAcceptedSegment_memInitialSublevelSetLite
    (A : InexactLineSearchMethod f g)
    [IsClosed (initialSublevelSet f A.x0)]
    (μ ρ ε : ℝ)
    (hε : A.ε = 0)
    (hρ : GoldsteinParameters ρ)
    (hstep :
      ∀ k : ℕ, g (A k) ≠ 0 →
        0 < A.α k ∧
          f (A k + A.α k • A.d k) ≤
            f (A k) + ρ * A.α k * inner ℝ (g (A k)) (A.d k) ∧
          f (A k) + (1 - ρ) * A.α k * inner ℝ (g (A k)) (A.d k) ≤
            f (A k + A.α k • A.d k))
    (h_hasGradient :
      ∀ y ∈ initialSublevelSet f A.x0, HasGradientVectorAt f (g y) y)
    (h_gradUniform : UniformContinuousOn g (initialSublevelSet f A.x0))
    (hμ : 0 < μ)
    (h_angle :
      ∀ k : ℕ, g (A k) ≠ 0 →
        InnerProductGeometry.angle (A.d k) (-(g (A k))) ≤ Real.pi / 2 - μ)
    (hgrad_ne : ∀ k : ℕ, g (A k) ≠ 0)
    (hεpos : 0 < ε)
    {φ : ℕ → ℕ}
    (hβ_tendsto : Tendsto (fun n : ℕ ↦ A.α (φ n) * ‖A.d (φ n)‖) atTop (nhds (0 : ℝ)))
    (hφfreq : ∀ n : ℕ, ε ≤ ‖g (A (φ n))‖)
    (hstep_segment :
      ∀ n : ℕ,
        A (φ n + 1) =
          A (φ n) + (A.α (φ n) * ‖A.d (φ n)‖) •
            ((‖A.d (φ n)‖)⁻¹ • A.d (φ n))) :
    ∃ N, ∀ n ≥ N, ∀ s ∈ Set.Icc (0 : ℝ) (A.α (φ n) * ‖A.d (φ n)‖),
      A (φ n) + s • ((‖A.d (φ n)‖)⁻¹ • A.d (φ n)) ∈ initialSublevelSet f A.x0 := by
  let hRule : InexactLineSearchMethod.FixedAcceptanceRule A :=
    InexactLineSearchMethod.fixedAcceptanceRule_goldstein ρ hρ hstep
  have hmu_le_pi_div_two : μ ≤ Real.pi / 2 := by
    have hang_nonneg : 0 ≤ InnerProductGeometry.angle (A.d 0) (-(g (A 0))) :=
      InnerProductGeometry.angle_nonneg _ _
    have hang_le : InnerProductGeometry.angle (A.d 0) (-(g (A 0))) ≤ Real.pi / 2 - μ :=
      h_angle 0 (hgrad_ne 0)
    linarith
  have hmu_lt_pi : μ < Real.pi := by
    linarith [Real.pi_pos, hmu_le_pi_div_two]
  have hsin_pos : 0 < Real.sin μ := Real.sin_pos_of_pos_of_lt_pi hμ hmu_lt_pi
  have hhalf_gap_pos : 0 < (ε * Real.sin μ) / 2 := by
    positivity
  rcases uniformContinuousOn_norm_sub_le_of_dist_le h_gradUniform hhalf_gap_pos with
    ⟨αbar, hαbar_pos, hαbar_spec⟩
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hβ_tendsto αbar hαbar_pos
  refine ⟨N, ?_⟩
  intro n hn s hs
  rcases hstep (φ n) (hgrad_ne (φ n)) with ⟨hα_pos, _, _⟩
  have hβ_le : A.α (φ n) * ‖A.d (φ n)‖ ≤ αbar := by
    have hβ_lt : A.α (φ n) * ‖A.d (φ n)‖ < αbar := by
      simpa [Real.dist_eq, abs_of_pos hα_pos] using hN n hn
    exact hβ_lt.le
  have hcontinue : A.ε < ‖g (A (φ n))‖ := by
    rw [hε]
    exact norm_pos_iff.mpr (hgrad_ne (φ n))
  have hβ_pos : 0 < A.α (φ n) * ‖A.d (φ n)‖ := by
    have hd_ne : A.d (φ n) ≠ 0 := by
      intro hd_zero
      exact (lt_irrefl (0 : ℝ)) <| by
        simpa [hd_zero] using A.descentDirection (φ n) hcontinue
    exact mul_pos hα_pos (norm_pos_iff.mpr hd_ne)
  -- Apply the single-step accepted-segment closure lemma once the extracted step is short enough.
  exact prefix_goldsteinAcceptedSegment_memInitialSublevelSet_of_leRadiusLite
    A μ ρ αbar ε hε hρ hRule hstep h_hasGradient h_gradUniform hμ h_angle hgrad_ne hεpos
    hαbar_pos hαbar_spec (hφfreq n) hβ_pos hβ_le (hstep_segment n) s hs

/-- Helper for Theorem 2 5 4: along an extracted Goldstein subsequence with a uniform
gradient lower bound, vanishing objective drops force the normalized step lengths to
converge to `0`. -/
private lemma goldsteinNormalizedStepSizeTendstoZeroLocal
    (A : InexactLineSearchMethod f g)
    (μ ρ ε : ℝ)
    (hε : A.ε = 0)
    (hρ : GoldsteinParameters ρ)
    (hstep :
      ∀ k : ℕ, g (A k) ≠ 0 →
        0 < A.α k ∧
          f (A k + A.α k • A.d k) ≤
            f (A k) + ρ * A.α k * inner ℝ (g (A k)) (A.d k) ∧
            f (A k) + (1 - ρ) * A.α k * inner ℝ (g (A k)) (A.d k) ≤
            f (A k + A.α k • A.d k))
    (hμ : 0 < μ)
    (hεpos : 0 < ε)
    (hsin_pos : 0 < Real.sin μ)
    (h_angle :
      ∀ k : ℕ, g (A k) ≠ 0 →
        InnerProductGeometry.angle (A.d k) (-(g (A k))) ≤ Real.pi / 2 - μ)
    (hgrad_ne : ∀ k : ℕ, g (A k) ≠ 0)
    (hcontinue : ∀ k : ℕ, A.ε < ‖g (A k)‖)
    {φ : ℕ → ℕ}
    (hφfreq : ∀ n : ℕ, ε ≤ ‖g (A (φ n))‖)
    (hdrop_subseq :
      Tendsto (fun n : ℕ ↦ f (A (φ n)) - f (A (φ n + 1))) atTop (nhds 0)) :
    Tendsto (fun n : ℕ ↦ A.α (φ n) * ‖A.d (φ n)‖) atTop (nhds 0) := by
  let hRule : InexactLineSearchMethod.FixedAcceptanceRule A :=
    InexactLineSearchMethod.fixedAcceptanceRule_goldstein ρ hρ hstep
  rcases goldsteinParameters_iff.mp hρ with ⟨hρ_pos, _⟩
  -- Convert the subsequential objective drop into a direct metric bound on the step size.
  refine Metric.tendsto_atTop.2 ?_
  intro δ hδ
  have hconst_pos : 0 < (ρ * (ε * Real.sin μ)) * δ := by
    exact mul_pos (mul_pos hρ_pos (mul_pos hεpos hsin_pos)) hδ
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hdrop_subseq ((ρ * (ε * Real.sin μ)) * δ) hconst_pos
  refine ⟨N, ?_⟩
  intro n hn
  rcases hstep (φ n) (hgrad_ne (φ n)) with ⟨hα_pos, h_dec, _⟩
  have hupdate : A (φ n + 1) = A (φ n) + A.α (φ n) • A.d (φ n) := by
    simpa [InexactLineSearchMethod.coe_apply] using A.update (φ n) (hcontinue (φ n))
  have hd_ne : A.d (φ n) ≠ 0 := by
    intro hd_zero
    exact (lt_irrefl (0 : ℝ)) <| by
      simpa [hd_zero] using A.descentDirection (φ n) (hcontinue (φ n))
  have hdrop_nonneg :
      0 ≤ f (A (φ n)) - f (A (φ n + 1)) := by
    exact sub_nonneg.mpr
      (inexactLineSearch_step_value_nonincrease A hε hRule (hgrad_ne (φ n)))
  have h_small_drop :
      f (A (φ n)) - f (A (φ n + 1)) < (ρ * (ε * Real.sin μ)) * δ := by
    simpa [dist_eq_norm, Real.norm_eq_abs, abs_of_nonneg hdrop_nonneg] using hN n hn
  have hangle_lower :
      ε * Real.sin μ ≤
        -(inner ℝ (g (A (φ n))) (A.d (φ n)) / ‖A.d (φ n)‖) := by
    exact le_neg_inner_div_norm_of_angle_le
      (hφfreq n)
      hd_ne
      hμ
      (h_angle (φ n) (hgrad_ne (φ n)))
  -- The Goldstein decrease rule and the angle lower bound control the scaled step size.
  have h_step_gap :
      ρ * A.α (φ n) * (-(inner ℝ (g (A (φ n))) (A.d (φ n)))) ≤
        f (A (φ n)) - f (A (φ n + 1)) := by
    have h_dec_explicit :
        f (A (φ n + 1)) ≤
          f (A (φ n)) +
            ρ * A.α (φ n) * inner ℝ (g (A (φ n))) (A.d (φ n)) := by
      simpa [hupdate] using h_dec
    have h_aux :
        f (A (φ n + 1)) +
            ρ * A.α (φ n) * (-(inner ℝ (g (A (φ n))) (A.d (φ n)))) ≤
          f (A (φ n)) := by
      calc
        f (A (φ n + 1)) +
              ρ * A.α (φ n) * (-(inner ℝ (g (A (φ n))) (A.d (φ n)))) ≤
            f (A (φ n)) +
              (ρ * A.α (φ n) * inner ℝ (g (A (φ n))) (A.d (φ n)) +
                ρ * A.α (φ n) * (-(inner ℝ (g (A (φ n))) (A.d (φ n))))) := by
                  simpa [add_assoc, add_left_comm, add_comm] using
                    add_le_add_right h_dec_explicit
                      (ρ * A.α (φ n) * (-(inner ℝ (g (A (φ n))) (A.d (φ n)))))
        _ = f (A (φ n)) := by ring
    exact (le_sub_iff_add_le).2 <| by
      simpa [add_assoc, add_left_comm, add_comm] using h_aux
  have h_eps_inner :
      (ε * Real.sin μ) * ‖A.d (φ n)‖ ≤
        -(inner ℝ (g (A (φ n))) (A.d (φ n))) := by
    exact (le_div_iff₀ (norm_pos_iff.mpr hd_ne)).mp <| by
      simpa [neg_div] using hangle_lower
  have h_scaled_gap :
      (ρ * (ε * Real.sin μ)) * (A.α (φ n) * ‖A.d (φ n)‖) ≤
        f (A (φ n)) - f (A (φ n + 1)) := by
    have hscale_nonneg : 0 ≤ ρ * A.α (φ n) := le_of_lt (mul_pos hρ_pos hα_pos)
    have hscaled := mul_le_mul_of_nonneg_left h_eps_inner hscale_nonneg
    have hscaled' :
        (ρ * (ε * Real.sin μ)) * (A.α (φ n) * ‖A.d (φ n)‖) ≤
          ρ * A.α (φ n) * (-(inner ℝ (g (A (φ n))) (A.d (φ n)))) := by
      calc
        (ρ * (ε * Real.sin μ)) * (A.α (φ n) * ‖A.d (φ n)‖) =
            ρ * A.α (φ n) * ((ε * Real.sin μ) * ‖A.d (φ n)‖) := by ring
        _ ≤ ρ * A.α (φ n) * (-(inner ℝ (g (A (φ n))) (A.d (φ n)))) := hscaled
    exact le_trans hscaled' h_step_gap
  have h_step_size_small :
      A.α (φ n) * ‖A.d (φ n)‖ < δ := by
    have hscaled_small :
        (ρ * (ε * Real.sin μ)) * (A.α (φ n) * ‖A.d (φ n)‖) <
          (ρ * (ε * Real.sin μ)) * δ := by
      exact lt_of_le_of_lt h_scaled_gap h_small_drop
    exact lt_of_mul_lt_mul_left hscaled_small (by positivity)
  simpa [Real.dist_eq, abs_of_nonneg hα_pos.le, abs_of_nonneg (norm_nonneg _)] using
    h_step_size_small

/-- Helper for Theorem 2 5 4: package the normalized Goldstein step as a positive step size,
the normalized endpoint update, and a unit direction. -/
private lemma goldsteinNormalizedStepDataLocal
    (A : InexactLineSearchMethod f g)
    (ρ : ℝ)
    (hstep :
      ∀ k : ℕ, g (A k) ≠ 0 →
        0 < A.α k ∧
          f (A k + A.α k • A.d k) ≤
            f (A k) + ρ * A.α k * inner ℝ (g (A k)) (A.d k) ∧
          f (A k) + (1 - ρ) * A.α k * inner ℝ (g (A k)) (A.d k) ≤
            f (A k + A.α k • A.d k))
    (hgrad_ne : ∀ k : ℕ, g (A k) ≠ 0)
    (hcontinue : ∀ k : ℕ, A.ε < ‖g (A k)‖)
    {φ : ℕ → ℕ} :
    ∀ n : ℕ,
      0 < A.α (φ n) * ‖A.d (φ n)‖ ∧
        A (φ n + 1) =
          A (φ n) + (A.α (φ n) * ‖A.d (φ n)‖) •
            ((‖A.d (φ n)‖)⁻¹ • A.d (φ n)) ∧
        ‖((‖A.d (φ n)‖)⁻¹ • A.d (φ n))‖ = 1 := by
  intro n
  rcases hstep (φ n) (hgrad_ne (φ n)) with ⟨hα_pos, _, _⟩
  have hd_ne : A.d (φ n) ≠ 0 := by
    intro hd_zero
    exact (lt_irrefl (0 : ℝ)) <| by
      simpa [hd_zero] using A.descentDirection (φ n) (hcontinue (φ n))
  have hupdate :
      A (φ n + 1) = A (φ n) + A.α (φ n) • A.d (φ n) := by
    simpa [InexactLineSearchMethod.coe_apply] using A.update (φ n) (hcontinue (φ n))
  constructor
  · exact mul_pos hα_pos (norm_pos_iff.mpr hd_ne)
  constructor
  · -- Rewrite the accepted update through the normalized step length and direction.
    calc
      A (φ n + 1) = A (φ n) + A.α (φ n) • A.d (φ n) := hupdate
      _ =
          A (φ n) + (A.α (φ n) * ‖A.d (φ n)‖) •
            ((‖A.d (φ n)‖)⁻¹ • A.d (φ n)) := by
              congr 1
              rw [smul_smul]
              have hnorm_ne : ‖A.d (φ n)‖ ≠ 0 := norm_ne_zero_iff.mpr hd_ne
              have hscalar :
                  (A.α (φ n) * ‖A.d (φ n)‖) * (‖A.d (φ n)‖)⁻¹ = A.α (φ n) := by
                rw [mul_assoc, mul_inv_cancel₀ hnorm_ne, mul_one]
              simp [hscalar]
  · -- The normalized direction keeps unit norm because the descent direction is nonzero.
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hd_ne))]
    field_simp [norm_ne_zero_iff.mpr hd_ne]

/-- Helper for Theorem 2 5 4: each extracted Goldstein step has a uniform lower bound on the
normalized secant error, which supplies the final contradiction. -/
private lemma goldsteinSecantErrorLowerBoundLocal
    (A : InexactLineSearchMethod f g)
    (μ ρ ε : ℝ)
    (hρ : GoldsteinParameters ρ)
    (hstep :
      ∀ k : ℕ, g (A k) ≠ 0 →
        0 < A.α k ∧
          f (A k + A.α k • A.d k) ≤
            f (A k) + ρ * A.α k * inner ℝ (g (A k)) (A.d k) ∧
          f (A k) + (1 - ρ) * A.α k * inner ℝ (g (A k)) (A.d k) ≤
            f (A k + A.α k • A.d k))
    (hμ : 0 < μ)
    (hεpos : 0 < ε)
    (hsin_pos : 0 < Real.sin μ)
    (h_angle :
      ∀ k : ℕ, g (A k) ≠ 0 →
        InnerProductGeometry.angle (A.d k) (-(g (A k))) ≤ Real.pi / 2 - μ)
    (hgrad_ne : ∀ k : ℕ, g (A k) ≠ 0)
    (hcontinue : ∀ k : ℕ, A.ε < ‖g (A k)‖)
    {φ : ℕ → ℕ}
    (hφfreq : ∀ n : ℕ, ε ≤ ‖g (A (φ n))‖) :
    ∀ n : ℕ,
      ρ * (ε * Real.sin μ) ≤
        |((f (A (φ n + 1)) - f (A (φ n))) / (A.α (φ n) * ‖A.d (φ n)‖)) -
            inner ℝ (g (A (φ n))) ((‖A.d (φ n)‖)⁻¹ • A.d (φ n))| := by
  intro n
  rcases goldsteinParameters_iff.mp hρ with ⟨hρ_pos, _⟩
  rcases hstep (φ n) (hgrad_ne (φ n)) with ⟨_, _, hlower⟩
  rcases goldsteinNormalizedStepDataLocal A ρ hstep hgrad_ne hcontinue (φ := φ) n with
    ⟨hβ_pos, _, _⟩
  have hupdate :
      A (φ n + 1) = A (φ n) + A.α (φ n) • A.d (φ n) := by
    simpa [InexactLineSearchMethod.coe_apply] using A.update (φ n) (hcontinue (φ n))
  have hd_ne : A.d (φ n) ≠ 0 := by
    intro hd_zero
    exact (lt_irrefl (0 : ℝ)) <| by
      simpa [hd_zero] using A.descentDirection (φ n) (hcontinue (φ n))
  have hangle_lower :
      ε * Real.sin μ ≤
        -(inner ℝ (g (A (φ n))) (A.d (φ n)) / ‖A.d (φ n)‖) := by
    exact le_neg_inner_div_norm_of_angle_le
      (hφfreq n)
      hd_ne
      hμ
      (h_angle (φ n) (hgrad_ne (φ n)))
  -- Normalize the angle lower bound to the unit direction.
  have hbase_u :
      inner ℝ (g (A (φ n))) ((‖A.d (φ n)‖)⁻¹ • A.d (φ n)) ≤ -(ε * Real.sin μ) := by
    have hrewrite :
        inner ℝ (g (A (φ n))) ((‖A.d (φ n)‖)⁻¹ • A.d (φ n)) =
          inner ℝ (g (A (φ n))) (A.d (φ n)) / ‖A.d (φ n)‖ := by
      rw [inner_smul_right, div_eq_mul_inv, mul_comm]
    have hbase_u' :
        ε * Real.sin μ ≤
          -inner ℝ (g (A (φ n))) ((‖A.d (φ n)‖)⁻¹ • A.d (φ n)) := by
      simpa [hrewrite] using hangle_lower
    linarith
  have hβ_inner :
      (A.α (φ n) * ‖A.d (φ n)‖) *
          inner ℝ (g (A (φ n))) ((‖A.d (φ n)‖)⁻¹ • A.d (φ n)) =
        A.α (φ n) * inner ℝ (g (A (φ n))) (A.d (φ n)) := by
    rw [inner_smul_right]
    have hnorm_ne : ‖A.d (φ n)‖ ≠ 0 := norm_ne_zero_iff.mpr hd_ne
    calc
      (A.α (φ n) * ‖A.d (φ n)‖) *
            ((‖A.d (φ n)‖)⁻¹ * inner ℝ (g (A (φ n))) (A.d (φ n))) =
          A.α (φ n) * (‖A.d (φ n)‖ * (‖A.d (φ n)‖)⁻¹) *
            inner ℝ (g (A (φ n))) (A.d (φ n)) := by ring
      _ = A.α (φ n) * (1 : ℝ) * inner ℝ (g (A (φ n))) (A.d (φ n)) := by
        rw [mul_inv_cancel₀ hnorm_ne]
      _ = A.α (φ n) * inner ℝ (g (A (φ n))) (A.d (φ n)) := by ring
  -- Rewrite the Goldstein lower inequality in normalized secant form.
  have hlower' :
      f (A (φ n)) +
          (1 - ρ) * (A.α (φ n) * ‖A.d (φ n)‖) *
            inner ℝ (g (A (φ n))) ((‖A.d (φ n)‖)⁻¹ • A.d (φ n)) ≤
        f (A (φ n + 1)) := by
    calc
      f (A (φ n)) +
          (1 - ρ) * (A.α (φ n) * ‖A.d (φ n)‖) *
            inner ℝ (g (A (φ n))) ((‖A.d (φ n)‖)⁻¹ • A.d (φ n))
          = f (A (φ n)) + (1 - ρ) *
              ((A.α (φ n) * ‖A.d (φ n)‖) *
                inner ℝ (g (A (φ n))) ((‖A.d (φ n)‖)⁻¹ • A.d (φ n))) := by ring
      _ = f (A (φ n)) + (1 - ρ) *
            (A.α (φ n) * inner ℝ (g (A (φ n))) (A.d (φ n))) := by
              rw [hβ_inner]
      _ = f (A (φ n)) + (1 - ρ) * A.α (φ n) *
            inner ℝ (g (A (φ n))) (A.d (φ n)) := by ring
      _ ≤ f (A (φ n + 1)) := by simpa [hupdate] using hlower
  have hsecant_ge :
      (1 - ρ) * inner ℝ (g (A (φ n))) ((‖A.d (φ n)‖)⁻¹ • A.d (φ n)) ≤
        (f (A (φ n + 1)) - f (A (φ n))) / (A.α (φ n) * ‖A.d (φ n)‖) := by
    refine (le_div_iff₀ hβ_pos).2 ?_
    calc
      (1 - ρ) * inner ℝ (g (A (φ n))) ((‖A.d (φ n)‖)⁻¹ • A.d (φ n)) *
          (A.α (φ n) * ‖A.d (φ n)‖)
          = (1 - ρ) * (A.α (φ n) * ‖A.d (φ n)‖) *
              inner ℝ (g (A (φ n))) ((‖A.d (φ n)‖)⁻¹ • A.d (φ n)) := by ring
      _ ≤ f (A (φ n + 1)) - f (A (φ n)) := by linarith [hlower']
  have herror_lower :
      ρ * (ε * Real.sin μ) ≤
        ((f (A (φ n + 1)) - f (A (φ n))) / (A.α (φ n) * ‖A.d (φ n)‖)) -
          inner ℝ (g (A (φ n))) ((‖A.d (φ n)‖)⁻¹ • A.d (φ n)) := by
    let a : ℝ := inner ℝ (g (A (φ n))) ((‖A.d (φ n)‖)⁻¹ • A.d (φ n))
    let b : ℝ := (f (A (φ n + 1)) - f (A (φ n))) / (A.α (φ n) * ‖A.d (φ n)‖)
    have : ρ * (ε * Real.sin μ) ≤ b - a := by
      nlinarith [hsecant_ge, hbase_u]
    simpa [a, b] using this
  have herror_nonneg :
      0 ≤
        ((f (A (φ n + 1)) - f (A (φ n))) / (A.α (φ n) * ‖A.d (φ n)‖)) -
          inner ℝ (g (A (φ n))) ((‖A.d (φ n)‖)⁻¹ • A.d (φ n)) := by
    have hconst_nonneg : 0 ≤ ρ * (ε * Real.sin μ) := by
      exact le_of_lt (mul_pos hρ_pos (mul_pos hεpos hsin_pos))
    exact le_trans hconst_nonneg herror_lower
  simpa [abs_of_nonneg herror_nonneg] using herror_lower

/-- Helper for Theorem 2 5 4: the Goldstein branch closes directly from the accepted-segment
and secant-lite support files, avoiding the stale `ConvergenceCore` owner. -/
private lemma goldsteinBranchGradientTendstoZeroLocal
    (A : InexactLineSearchMethod f g)
    [IsClosed (initialSublevelSet f A.x0)]
    (μ ρ : ℝ)
    (hε : A.ε = 0)
    (hρ : GoldsteinParameters ρ)
    (hstep :
      ∀ k : ℕ, g (A k) ≠ 0 →
        0 < A.α k ∧
          f (A k + A.α k • A.d k) ≤
            f (A k) + ρ * A.α k * inner ℝ (g (A k)) (A.d k) ∧
          f (A k) + (1 - ρ) * A.α k * inner ℝ (g (A k)) (A.d k) ≤
            f (A k + A.α k • A.d k))
    (h_hasGradient :
      ∀ y ∈ initialSublevelSet f A.x0, HasGradientVectorAt f (g y) y)
    (h_gradUniform : UniformContinuousOn g (initialSublevelSet f A.x0))
    (hμ : 0 < μ)
    (h_angle :
      ∀ k : ℕ, g (A k) ≠ 0 →
        InnerProductGeometry.angle (A.d k) (-(g (A k))) ≤ Real.pi / 2 - μ)
    (hgrad_ne : ∀ k : ℕ, g (A k) ≠ 0)
    (h_not_atBot : ¬ Tendsto (fun k : ℕ ↦ f (A k)) atTop atBot) :
    Tendsto (fun k : ℕ ↦ g (A k)) atTop (nhds 0) := by
  -- Delegate to the split Goldstein convergence owner so this file does not re-elaborate the
  -- full accepted-segment and secant contradiction stack.
  exact _root_.goldsteinBranch_gradientTendstoZero_of_notAtBotLite
    A μ ρ hε hρ hstep h_hasGradient h_gradUniform hμ h_angle hgrad_ne h_not_atBot

theorem inexactLineSearch_globalConvergence
    (A : InexactLineSearchMethod f g)
    [IsClosed (initialSublevelSet f A.x0)]
    (μ : ℝ)
    (hε : A.ε = 0)
    (h_rule : InexactLineSearchMethod.FixedAcceptanceRule A)
    (h_hasGradient :
      ∀ y ∈ initialSublevelSet f A.x0, HasGradientVectorAt f (g y) y)
    (h_gradUniform : UniformContinuousOn g (initialSublevelSet f A.x0))
    (hμ : 0 < μ)
    (h_angle :
      ∀ k : ℕ, g (A k) ≠ 0 →
        InnerProductGeometry.angle (A.d k) (-(g (A k))) ≤ Real.pi / 2 - μ) :
    (∃ k : ℕ, g (A k) = 0) ∨
      Tendsto (fun k : ℕ ↦ f (A k)) atTop atBot ∨
      Tendsto (fun k : ℕ ↦ g (A k)) atTop (nhds 0) := by
  by_cases hstop : ∃ k : ℕ, g (A k) = 0
  · exact Or.inl hstop
  · have hgrad_ne : ∀ k : ℕ, g (A k) ≠ 0 := by
      intro k hk
      exact hstop ⟨k, hk⟩
    by_cases hobj_atBot : Tendsto (fun k : ℕ ↦ f (A k)) atTop atBot
    · exact Or.inr (Or.inl hobj_atBot)
    · right
      right
      -- Split once on the fixed-rule branch and delegate to the branch-specific owners.
      rcases h_rule with ⟨ρ, hρ, hstep⟩ | ⟨ρ, σ, hρσ, hstep⟩
      · exact
          goldsteinBranchGradientTendstoZeroLocal
            A μ ρ hε hρ hstep h_hasGradient h_gradUniform hμ h_angle hgrad_ne hobj_atBot
      · exact
          wolfePowellBranch_gradientTendstoZero_of_notAtBot
            A μ ρ σ hε hρσ hstep h_gradUniform hμ h_angle hgrad_ne hobj_atBot

end Theorem254
