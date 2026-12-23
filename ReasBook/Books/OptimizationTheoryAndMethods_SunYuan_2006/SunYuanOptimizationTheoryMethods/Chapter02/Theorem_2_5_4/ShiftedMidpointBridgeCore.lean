/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Mathlib.Order.Filter.AtTopBot.Basic
import SunYuanOptimizationTheoryMethods.Chapter02.Theorem_2_5_4.SeededBadTimeCore
import SunYuanOptimizationTheoryMethods.Chapter02.Theorem_2_5_4.StrictGoodSeedBridgeCore
import SunYuanOptimizationTheoryMethods.Chapter02.Theorem_2_5_4.ShiftedPrefixCore

open Filter Convex

section Theorem254

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {f : E → ℝ}
variable {g : E → E}

namespace Theorem254Support


/-- Helper for Chapter02 Theorem 2.5.4: the equality branch of the second first-bad-time package
canonicalizes to one descended bad package at the new first-bad endpoint `seedMid + τ₃`. This
separates the package descent from the final contradiction still needed in
`shiftedMidpointPackageBridgesTau`. -/
lemma secondEqCapDescendedPackage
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
    {seedMid τ₂ δloc : ℝ}
    (hδloc_pos : 0 < δloc)
    (hδloc_spec :
      ∀ ⦃y z : E⦄,
        y ∈ initialSublevelSet f A.x0 →
        z ∈ initialSublevelSet f A.x0 →
        dist y z ≤ δloc →
        ‖g y - g z‖ ≤ (ε * Real.sin μ) / 4)
    (hseedMid : seedMid ∈ Set.Icc (0 : ℝ) αbar)
    (hseedMid_cap_le_alpha : seedMid + τ₂ ≤ αbar)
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
    ∃ τ₃ seed₃ gap₃,
      τ₃ ∈ Set.Ioc (0 : ℝ) τ₂ ∧
      τ₃ = sSup {β : ℝ | β ∈ Set.Icc (0 : ℝ) τ₂ ∧
        ∀ t ∈ Set.Icc (0 : ℝ) β,
          A k + (seedMid + t) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0} ∧
      (∀ t ∈ Set.Icc (0 : ℝ) τ₃, t < τ₃ →
        A k + (seedMid + t) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0) ∧
      ¬ f (A k + (seedMid + τ₃) • ((‖A.d k‖)⁻¹ • A.d k)) < f A.x0 ∧
      badSeedPackage (k := k) A αbar δloc (seedMid + τ₃) seed₃ gap₃ ∧
      seedMid < seed₃ ∧
      gap₃ < τ₃ := by
  have hpkg₂ :
      badSeedPackage (k := k) A αbar δloc (seedMid + τ₂) seedMid τ₂ := by
    -- First package the second equality-branch data at the fixed endpoint `seedMid + τ₂`.
    exact secondEqCapEndpointPackage
      (A := A) (k := k) hseedMid hseedMid_mem hseedMid_lt_initial hτ₂_short
      hleft₂ hpost_seed₂ hendpoint₂_bad
  obtain ⟨τ₃, hτ₃, hτ₃_eq, hleft₃, hτ₃_not_lt_initial, hpkg₃⟩ :=
    fixedEndpointSupFirstBadPackage
      A μ αbar ε hε hRule h_hasGradient h_gradUniform hμ h_angle hgrad_ne hεpos
      hαbar_spec hkε hδloc_pos hδloc_spec hseedMid_cap_le_alpha hpkg₂
  have hendpoint₃_le_alpha : seedMid + τ₃ ≤ αbar := by
    -- The descended first-bad endpoint still lies inside the admissible short ray.
    linarith [hτ₃.2, hseedMid_cap_le_alpha]
  obtain ⟨seed₃, gap₃, hpkg₄, hseedMid_lt_seed₃, hgap₃_lt_τ₃, _⟩ :=
    fixedEndpointAdvanceBadSeed
      A μ αbar ε hε hRule h_hasGradient h_gradUniform hμ h_angle hgrad_ne hεpos
      hαbar_spec hkε hδloc_pos hδloc_spec hendpoint₃_le_alpha hpkg₃
  -- Keep the descended package together with the original `sSup` data so the remaining blocker
  -- is only the final endpoint-membership contradiction.
  exact ⟨τ₃, seed₃, gap₃, hτ₃, hτ₃_eq, hleft₃, hτ₃_not_lt_initial, hpkg₄,
    hseedMid_lt_seed₃, hgap₃_lt_τ₃⟩

/-- Helper for Chapter02 Theorem 2.5.4: package the descended equality-branch data in the
shifted coordinate `β₃ = seed₃ - seedMid`, so the remaining blocker is only the final fixed-target
endpoint argument. -/
lemma secondEqCapShiftedSeedData
    (A : InexactLineSearchMethod f g)
    {k : ℕ}
    {αbar δloc seedMid τ₃ seed₃ gap₃ : ℝ}
    (hpkg₄ : badSeedPackage (k := k) A αbar δloc (seedMid + τ₃) seed₃ gap₃)
    (hseedMid_lt_seed₃ : seedMid < seed₃)
    (hgap₃_lt_τ₃ : gap₃ < τ₃) :
    let β₃ : ℝ := seed₃ - seedMid
    β₃ ∈ Set.Ioo (0 : ℝ) τ₃ ∧
      seedMid + β₃ = seed₃ ∧
      τ₃ = β₃ + gap₃ ∧
      seed₃ ∈ Set.Icc (0 : ℝ) αbar ∧
      A k + (seedMid + β₃) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0 ∧
      f (A k + (seedMid + β₃) • ((‖A.d k‖)⁻¹ • A.d k)) < f A.x0 ∧
      (∃ η > 0, ∀ t ∈ Set.Ioc β₃ (min τ₃ (β₃ + η)),
        A k + (seedMid + t) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0) ∧
      τ₃ ∈ Set.Ioc β₃ (min τ₃ (β₃ + δloc / 2)) := by
  rcases hpkg₄ with ⟨hseed₃, hgap₃, hendpoint₃, hseed₃_mem, hseed₃_lt_initial, _, hseed₃_local,
    _⟩
  dsimp
  have hβ₃_open : seed₃ - seedMid ∈ Set.Ioo (0 : ℝ) τ₃ := by
    constructor
    · -- The descended seed really lies strictly to the right of the midpoint seed.
      linarith
    · -- The residual gap identity places the shifted seed strictly before the descended target.
      linarith [hendpoint₃, hgap₃.1]
  have hτ₃_eq_shift : τ₃ = (seed₃ - seedMid) + gap₃ := by
    linarith [hendpoint₃]
  refine ⟨hβ₃_open, ?_, hτ₃_eq_shift, hseed₃, ?_, ?_, ?_, ?_⟩
  · -- Rewrite the shifted coordinate back to the descended seed.
    ring
  · -- The descended seed membership is unchanged after the arithmetic rewrite.
    have hrewrite : seedMid + (seed₃ - seedMid) = seed₃ := by ring
    simpa [hrewrite] using hseed₃_mem
  · -- The descended seed already carries its own strict slack in the bad package.
    have hrewrite : seedMid + (seed₃ - seedMid) = seed₃ := by ring
    simpa [hrewrite] using hseed₃_lt_initial
  · rcases hseed₃_local with ⟨η, hη_pos, hη_mem⟩
    refine ⟨η, hη_pos, ?_⟩
    intro t ht
    have ht_local : t - (seed₃ - seedMid) ∈ Set.Ioc (0 : ℝ) (min gap₃ η) := by
      refine ⟨?_, le_min ?_ ?_⟩
      · linarith [ht.1]
      · have ht_le_τ₃ : t ≤ τ₃ := le_trans ht.2 (min_le_left _ _)
        linarith [hτ₃_eq_shift]
      · have ht_le_shift : t ≤ (seed₃ - seedMid) + η := le_trans ht.2 (min_le_right _ _)
        linarith
    have hrewrite : seed₃ + (t - (seed₃ - seedMid)) = seedMid + t := by
      ring
    -- Transport the descended package's local neighborhood back to the original midpoint
    -- coordinates.
    simpa [hrewrite, add_assoc, add_left_comm, add_comm] using
      hη_mem (t - (seed₃ - seedMid)) ht_local
  · -- The descended target sits inside the half-radius cap anchored at the shifted seed `β₃`.
    refine ⟨hβ₃_open.2, le_min le_rfl ?_⟩
    rw [hτ₃_eq_shift]
    linarith [hgap₃.2]

/-- Helper for Chapter02 Theorem 2.5.4: a midpoint package on the shifted ray rooted at `γ`
repackages to one reseeded local-cap setup at the midpoint seed `((γ + β) + βmid)`. This is the
dependency-closed part of the second midpoint descent that does not require the later endpoint
contradiction owner. -/
lemma midpointSeedReseededData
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
    {γ δloc s β t τ βmid ηmid : ℝ}
    (hδloc_pos : 0 < δloc)
    (hδloc_spec :
      ∀ ⦃y z : E⦄,
        y ∈ initialSublevelSet f A.x0 →
        z ∈ initialSublevelSet f A.x0 →
        dist y z ≤ δloc →
        ‖g y - g z‖ ≤ (ε * Real.sin μ) / 4)
    (hs_le_alpha : s ≤ αbar)
    (hγβ : γ + β ∈ Set.Icc (0 : ℝ) αbar)
    (hseed_mem :
      A k + (γ + β) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0)
    (hseed_lt_initial :
      f (A k + (γ + β) • ((‖A.d k‖)⁻¹ • A.d k)) < f A.x0)
    (ht : t ∈ Set.Ioc β (min (s - γ) (β + δloc / 2)))
    (hτ : τ ∈ Set.Ioc (0 : ℝ) (t - β))
    (hleft :
      ∀ q ∈ Set.Icc (0 : ℝ) τ, q < τ →
        A k + ((γ + β) + q) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0)
    (hβmid : βmid ∈ Set.Ioo (max (τ / 2) (τ - δloc / 2)) τ)
    (hβmid_prefix :
      ∀ q ∈ Set.Icc (0 : ℝ) βmid,
        A k + ((γ + β) + q) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0)
    (hβmid_lt_initial :
      f (A k + ((γ + β) + βmid) • ((‖A.d k‖)⁻¹ • A.d k)) < f A.x0)
    (hηmid_pos : 0 < ηmid)
    (hηmid_extend :
      ∀ q ∈ Set.Ioc βmid (min (t - β) (βmid + ηmid)),
        A k + ((γ + β) + q) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0) :
    let seedMid : ℝ := (γ + β) + βmid
    seedMid ∈ Set.Icc (0 : ℝ) αbar ∧
      seedMid + (τ - βmid) ≤ αbar ∧
      A k + seedMid • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0 ∧
      f (A k + seedMid • ((‖A.d k‖)⁻¹ • A.d k)) < f A.x0 ∧
      τ - βmid ∈ Set.Ioc (0 : ℝ) (δloc / 2) ∧
      (∃ η > 0, ∀ q ∈ Set.Ioc (0 : ℝ) (min (τ - βmid) η),
        A k + (seedMid + q) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0) := by
  let u : E := (‖A.d k‖)⁻¹ • A.d k
  let seedMid : ℝ := (γ + β) + βmid
  have hτ_le_cap : τ ≤ t - β := hτ.2
  have hβmid_pos : 0 < βmid := by
    -- The midpoint lies strictly to the right of `τ / 2`.
    have hτ_half_lt_βmid : τ / 2 < βmid := lt_of_le_of_lt (le_max_left _ _) hβmid.1
    linarith [hτ.1]
  have hshort_gap : τ - βmid ∈ Set.Ioc (0 : ℝ) (δloc / 2) := by
    -- The residual midpoint gap stays inside the strict half-radius cap.
    exact ⟨(midpointResidualGap_mem_shortCap hβmid).1, (midpointResidualGap_mem_shortCap hβmid).2.le⟩
  have hseedMid : seedMid ∈ Set.Icc (0 : ℝ) αbar := by
    constructor
    · -- The reseeded midpoint parameter remains nonnegative.
      dsimp [seedMid]
      exact add_nonneg hγβ.1 hβmid_pos.le
    · -- The midpoint lies before the concrete target `t`, which itself lies before `s`.
      dsimp [seedMid]
      have hseed_lt_t : γ + β + βmid < γ + t := by
        linarith [hβmid.2, hτ.2]
      have hγt_le_s : γ + t ≤ s := by
        have ht_le_gap : t ≤ s - γ := le_trans ht.2 (min_le_left _ _)
        linarith
      exact le_trans hseed_lt_t.le (le_trans hγt_le_s hs_le_alpha)
  have hseedMid_mem :
      A k + seedMid • u ∈ initialSublevelSet f A.x0 := by
    -- The midpoint prefix already certifies the reseeded base point itself.
    simpa [seedMid, u, add_assoc, add_left_comm, add_comm] using
      hβmid_prefix βmid ⟨hβmid_pos.le, le_rfl⟩
  have hseedMid_lt_initial :
      f (A k + seedMid • u) < f A.x0 := by
    -- The midpoint strict slack becomes the reseeded base strict slack.
    simpa [seedMid, u, add_assoc, add_left_comm, add_comm] using hβmid_lt_initial
  have hseedMid_cap_le_alpha : seedMid + (τ - βmid) ≤ αbar := by
    -- The reseeded cap lands back at the same outer endpoint `γ + β + τ`.
    dsimp [seedMid]
    have hseedCap_le_t : γ + β + τ ≤ γ + t := by
      linarith
    have hγt_le_s : γ + t ≤ s := by
      have ht_le_gap : t ≤ s - γ := le_trans ht.2 (min_le_left _ _)
      linarith
    have hrewrite : ((γ + β) + βmid) + (τ - βmid) = γ + β + τ := by
      ring
    rw [hrewrite]
    exact le_trans hseedCap_le_t (le_trans hγt_le_s hs_le_alpha)
  have hpost_seed :
      ∃ η > 0, ∀ q ∈ Set.Ioc (0 : ℝ) (min (τ - βmid) η),
        A k + (seedMid + q) • u ∈ initialSublevelSet f A.x0 := by
    refine ⟨ηmid, hηmid_pos, ?_⟩
    intro q hq
    -- Translate the midpoint neighborhood to the local coordinate anchored at `seedMid`.
    exact postMidpointNeighborhoodToLocalSeed
      (A := A) (k := k) (γ := γ) (β := β) (τ := τ) (βmid := βmid)
      (cap := t - β) (ηmid := ηmid) hτ_le_cap hηmid_extend q hq
  exact ⟨hseedMid, hseedMid_cap_le_alpha, hseedMid_mem, hseedMid_lt_initial, hshort_gap,
    hpost_seed⟩

lemma midpointReseededResidualPrefix
    (A : InexactLineSearchMethod f g)
    {k : ℕ}
    {seed₃ seedMid' τ βmid : ℝ}
    (hseedMid'_eq : seedMid' = seed₃ + βmid)
    (hleft :
      ∀ q ∈ Set.Icc (0 : ℝ) τ, q < τ →
        A k + (seed₃ + q) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0)
    (hβmid_nonneg : 0 ≤ βmid) :
    ∀ q ∈ Set.Icc (0 : ℝ) (τ - βmid), q < τ - βmid →
      A k + (seedMid' + q) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0 := by
  intro q hq hq_lt
  have hq_shift_lt : βmid + q < τ := by
    -- The residual strict-left point stays strictly before the original first-bad time.
    linarith
  have hq_shift :
      βmid + q ∈ Set.Icc (0 : ℝ) τ := by
    refine ⟨add_nonneg hβmid_nonneg hq.1, hq_shift_lt.le⟩
  have htransport :
      A k + (seed₃ + (βmid + q)) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0 := by
    -- Reuse the original strict-left prefix at the shifted coordinate `βmid + q`.
    exact hleft (βmid + q) hq_shift hq_shift_lt
  have hrewrite : seedMid' + q = seed₃ + (βmid + q) := by
    rw [hseedMid'_eq]
    ring
  -- Rewrite the reseeded local coordinate back to the original prefix coordinate.
  simpa [hrewrite, add_assoc, add_left_comm, add_comm] using htransport

/-- Helper for Chapter02 Theorem 2.5.4: once the midpoint-reseeded local data are rewritten in
the absolute coordinate `seedMid' = seed₃ + βmid`, they assemble the canonical fixed-endpoint bad
package at the same bad endpoint. -/
lemma midpointReseededBadPackage
    (A : InexactLineSearchMethod f g)
    {k : ℕ}
    {αbar δloc seed₃ seedMid' τ βmid : ℝ}
    (hseedMid'_eq : seedMid' = seed₃ + βmid)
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
        A k + (seed₃ + q) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0)
    (hβmid_nonneg : 0 ≤ βmid)
    (hendpoint_bad :
      A k + (seedMid' + (τ - βmid)) • ((‖A.d k‖)⁻¹ • A.d k) ∉ initialSublevelSet f A.x0) :
    badSeedPackage (k := k) A αbar δloc (seedMid' + (τ - βmid)) seedMid' (τ - βmid) := by
  have hresidual_prefix :
      ∀ q ∈ Set.Icc (0 : ℝ) (τ - βmid), q < τ - βmid →
        A k + (seedMid' + q) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0 := by
    -- Transport the original strict-left prefix to the reseeded local ray.
    exact midpointReseededResidualPrefix
      (A := A) (k := k) hseedMid'_eq hleft hβmid_nonneg
  -- Repackage the reseeded local data as the canonical fixed-endpoint bad package.
  exact secondEqCapEndpointPackage
    (A := A) (k := k) hseedMid' hseedMid'_mem hseedMid'_lt_initial hshort_gap
    hresidual_prefix hpost_seed hendpoint_bad

/-- Helper for Chapter02 Theorem 2.5.4: the reseeded bad package stores nonmembership of the
original absolute endpoint `seed₃ + τ` after rewriting `seedMid' = seed₃ + βmid`. -/
lemma midpointReseededEndpointNonmem
    (A : InexactLineSearchMethod f g)
    {k : ℕ}
    {αbar δloc seed₃ seedMid' τ βmid : ℝ}
    (hseedMid'_eq : seedMid' = seed₃ + βmid)
    (hpkg_reseeded :
      badSeedPackage (k := k) A αbar δloc (seedMid' + (τ - βmid)) seedMid' (τ - βmid)) :
    A k + (seed₃ + τ) • ((‖A.d k‖)⁻¹ • A.d k) ∉ initialSublevelSet f A.x0 := by
  rcases hpkg_reseeded with ⟨_, _, _, _, _, _, _, hendpoint_nonmem⟩
  have hrewrite : seedMid' + (τ - βmid) = seed₃ + τ := by
    -- Rewrite the reseeded local endpoint back to the original absolute endpoint.
    rw [hseedMid'_eq]
    ring
  -- The bad package stores endpoint nonmembership exactly at that rewritten absolute endpoint.
  simpa [hrewrite, add_assoc, add_left_comm, add_comm] using hendpoint_nonmem

/-- Helper for Chapter02 Theorem 2.5.4: in the equality branch of the reseeded first-bad-time
package, the local strict-left prefix transports and stitches back into one full original
strict-left prefix on `[0, τ)`. -/
lemma midpointReseededEqCapFullPrefix
    (A : InexactLineSearchMethod f g)
    {k : ℕ}
    {seed₃ seedMid' τ βmid τ₂ : ℝ}
    (hβmid_prefix :
      ∀ q ∈ Set.Icc (0 : ℝ) βmid,
        A k + (seed₃ + q) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0)
    (hseedMid'_eq : seedMid' = seed₃ + βmid)
    (hτ₂_eq_cap : τ₂ = τ - βmid)
    (hleft₂ :
      ∀ q ∈ Set.Icc (0 : ℝ) τ₂, q < τ₂ →
        A k + (seedMid' + q) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0) :
    ∀ q ∈ Set.Icc (0 : ℝ) τ, q < τ →
      A k + (seed₃ + q) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0 := by
  have hresidual_prefix :
      ∀ q ∈ Set.Icc (0 : ℝ) (τ - βmid), q < τ - βmid →
        A k + (seedMid' + q) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0 := by
    intro q hq hq_lt
    have hq' : q ∈ Set.Icc (0 : ℝ) τ₂ := by
      -- The equality branch rewrites the reseeded cap back to `τ - βmid`.
      simpa [hτ₂_eq_cap] using hq
    have hq_lt' : q < τ₂ := by
      -- The strict-left side of the reseeded package is unchanged by that rewrite.
      simpa [hτ₂_eq_cap] using hq_lt
    exact hleft₂ q hq' hq_lt'
  have hright_prefix :
      ∀ q ∈ Set.Icc βmid τ, q < τ →
        A k + (seed₃ + q) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0 := by
    intro q hq hq_lt
    have hlocal :
        q - βmid ∈ Set.Icc (0 : ℝ) (τ - βmid) := by
      constructor
      · -- The transported coordinate starts at the reseeded origin `q = βmid`.
        exact sub_nonneg.mpr hq.1
      · -- Staying below `τ` keeps the transported coordinate inside the residual cap.
        linarith
    have hlocal_lt : q - βmid < τ - βmid := by
      -- Strictly-left absolute points remain strictly-left after subtracting the midpoint shift.
      linarith
    have htransport := hresidual_prefix (q - βmid) hlocal hlocal_lt
    have hrewrite : seedMid' + (q - βmid) = seed₃ + q := by
      -- Rewrite the reseeded local coordinate back to the absolute ray.
      rw [hseedMid'_eq]
      ring
    simpa [hrewrite, add_assoc, add_left_comm, add_comm] using htransport
  intro q hq hq_lt
  by_cases hq_le_mid : q ≤ βmid
  · -- The left piece is exactly the original midpoint prefix.
    exact hβmid_prefix q ⟨hq.1, hq_le_mid⟩
  · have hmid_le_q : βmid ≤ q := le_of_lt (lt_of_not_ge hq_le_mid)
    -- The right piece comes from the transported reseeded prefix.
    exact hright_prefix q ⟨hmid_le_q, hq.2⟩ hq_lt

/-- Helper for Chapter02 Theorem 2.5.4: once the original seed `seed₃` has one strict-good
midpoint `βmid` together with its verified left prefix and a short right extension, the fixed
endpoint `seed₃ + τ` should already lie in the initial sublevel set. -/
lemma midpointSuffixLocalSeed
    (A : InexactLineSearchMethod f g)
    {k : ℕ}
    {seed₃ τ βmid ηmid : ℝ}
    (hηmid_pos : 0 < ηmid)
    (hηmid_extend :
      ∀ q ∈ Set.Ioc βmid (min τ (βmid + ηmid)),
        A k + (seed₃ + q) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0) :
    ∃ η > 0, ∀ q ∈ Set.Ioc (0 : ℝ) (min (τ - βmid) η),
      A k + ((seed₃ + βmid) + q) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0 := by
  refine ⟨ηmid, hηmid_pos, ?_⟩
  intro q hq
  have hq_abs : βmid + q ∈ Set.Ioc βmid (min τ (βmid + ηmid)) := by
    refine ⟨by linarith [hq.1], le_min ?_ ?_⟩
    · have hq_le_gap : q ≤ τ - βmid := le_trans hq.2 (min_le_left _ _)
      linarith
    · have hq_le_eta : q ≤ ηmid := le_trans hq.2 (min_le_right _ _)
      linarith
  -- Rewrite the suffix coordinate back to the original midpoint parameter `βmid + q`.
  simpa [add_assoc, add_left_comm, add_comm] using hηmid_extend (βmid + q) hq_abs

/-- Helper for Chapter02 Theorem 2.5.4: if the inner first-bad-time extracted from the suffix
bad package lands strictly before the outer endpoint, then the outer verified prefix already
forces strict slack there and yields an immediate contradiction. -/
lemma strictGoodSuffixStrictBranchFalseLocal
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

/-- Helper for Chapter02 Theorem 2.5.4: the fixed-endpoint equality branch should rebuild
endpoint membership on the original outer ray and then contradict the stored bad package. -/
lemma firstBadTimeMidpointDataLocal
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
    -- Normalize the recovered first-bad-time package back to the original fixed endpoint `τ`.
    rw [hτ'_eq, ← hτ_eq]
  subst hτ'_eq_tau
  -- Keep only the midpoint witness data needed for the fixed-target endpoint bridge.
  exact ⟨βmid, ηmid, hβmid, hβmid_prefix, hβmid_lt_initial, hηmid_pos, hηmid_extend⟩

/-- Helper for Theorem 2 5 4: the fixed-target midpoint bridge can be established before the
later wrapper theorem is declared, which keeps the local dependency graph acyclic. -/
private lemma midpointEqCapReseededSuffixEqBranchFalseLocal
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
    {seedMid τ₂ δloc : ℝ}
    (hδloc_pos : 0 < δloc)
    (hδloc_spec :
      ∀ ⦃y z : E⦄,
        y ∈ initialSublevelSet f A.x0 →
        z ∈ initialSublevelSet f A.x0 →
        dist y z ≤ δloc →
        ‖g y - g z‖ ≤ (ε * Real.sin μ) / 4)
    (hτ₂_endpoint_le_alpha : seedMid + τ₂ ≤ αbar)
    (hτ₂_eq :
      τ₂ = sSup {β : ℝ | β ∈ Set.Icc (0 : ℝ) τ₂ ∧
        ∀ t ∈ Set.Icc (0 : ℝ) β,
          A k + (seedMid + t) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0})
    (hpkg₂ : badSeedPackage (k := k) A αbar δloc (seedMid + τ₂) seedMid τ₂) :
    False := by
  -- The strict prefix lies in the closed initial sublevel. Taking its
  -- closure along this continuous ray also includes the right endpoint.
  obtain ⟨_, hgap, _, _, _, hleft, _, hbad⟩ := hpkg₂
  let u := (‖A.d k‖)⁻¹ • A.d k
  let ray : ℝ → E := fun t ↦ A k + (seedMid + t) • u
  have hcont : Continuous ray := by unfold ray; fun_prop
  have hsub : Set.Ico (0 : ℝ) τ₂ ⊆ ray ⁻¹' (initialSublevelSet f A.x0) :=
    fun t ht ↦ hleft t ⟨ht.1, ht.2.le⟩ ht.2
  have hc : IsClosed (initialSublevelSet f A.x0) := inferInstance
  apply hbad
  apply closure_minimal hsub (hc.preimage hcont)
  rw [closure_Ico hgap.1.ne]
  exact ⟨hgap.1.le, le_rfl⟩

/-- Helper for Theorem 2 5 4: the fixed-target midpoint bridge can be established before the
later wrapper theorem is declared, which keeps the local dependency graph acyclic. -/
private lemma midpointEqCapReseededSuffixBadPackageFalseLocal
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
    {seed₃ τ βmid δloc : ℝ}
    (hδloc_pos : 0 < δloc)
    (hδloc_spec :
      ∀ ⦃y z : E⦄,
        y ∈ initialSublevelSet f A.x0 →
        z ∈ initialSublevelSet f A.x0 →
        dist y z ≤ δloc →
        ‖g y - g z‖ ≤ (ε * Real.sin μ) / 4)
    (hseedMid : seed₃ + βmid ∈ Set.Icc (0 : ℝ) αbar)
    (hseedMid_cap_le_alpha : (seed₃ + βmid) + (τ - βmid) ≤ αbar)
    (hseedMid_mem :
      A k + (seed₃ + βmid) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0)
    (hseedMid_lt_initial :
      f (A k + (seed₃ + βmid) • ((‖A.d k‖)⁻¹ • A.d k)) < f A.x0)
    (hshort_gap : τ - βmid ∈ Set.Ioc (0 : ℝ) (δloc / 2))
    (hpost_seed :
      ∃ η > 0, ∀ q ∈ Set.Ioc (0 : ℝ) (min (τ - βmid) η),
        A k + ((seed₃ + βmid) + q) • ((‖A.d k‖)⁻¹ • A.d k) ∈
          initialSublevelSet f A.x0)
    (hendpoint_bad :
      A k + ((seed₃ + βmid) + (τ - βmid)) • ((‖A.d k‖)⁻¹ • A.d k) ∉
        initialSublevelSet f A.x0) :
    False := by
  let u : E := (‖A.d k‖)⁻¹ • A.d k
  obtain ⟨τ₂, hτ₂, _, hleft₂, hτ₂_not_lt_initial, hpkg₂⟩ :=
    strictGoodSuffixFirstBadPackageCore
      A μ αbar ε hε hRule h_hasGradient hμ h_angle hgrad_ne hεpos hαbar_spec
      hkε hδloc_pos hδloc_spec hseedMid hseedMid_cap_le_alpha hseedMid_mem
      hseedMid_lt_initial hshort_gap hpost_seed hendpoint_bad
  have hτ₂_endpoint_le_alpha : (seed₃ + βmid) + τ₂ ≤ αbar := by
    -- The suffix first-bad endpoint stays under the same admissible cap as the reseeded target.
    linarith [hτ₂.2, hseedMid_cap_le_alpha]
  obtain ⟨σ, hσ, hσ_eq, _, hσ_not_lt_initial, _⟩ :=
    fixedEndpointSupFirstBadPackage
      A μ αbar ε hε hRule h_hasGradient h_gradUniform hμ h_angle hgrad_ne hεpos
      hαbar_spec hkε hδloc_pos hδloc_spec hτ₂_endpoint_le_alpha hpkg₂
  rcases eq_or_lt_of_le hσ.2 with hσ_eq_gap | hσ_lt
  · -- Route correction: all midpoint arithmetic and suffix packaging are now normalized.
    have hτ₂_eq :
        τ₂ = sSup {β : ℝ | β ∈ Set.Icc (0 : ℝ) τ₂ ∧
          ∀ t ∈ Set.Icc (0 : ℝ) β,
            A k + ((seed₃ + βmid) + t) • u ∈ initialSublevelSet f A.x0} := by
      -- Normalize the equality branch back to the reseeded suffix endpoint spelling.
      simpa [u, hσ_eq_gap, add_assoc, add_left_comm, add_comm] using hσ_eq
    -- Delegate the only remaining open branch to the dedicated fixed-target contradiction owner.
    exact midpointEqCapReseededSuffixEqBranchFalseLocal
      A μ αbar ε hε hRule h_hasGradient h_gradUniform hμ h_angle hgrad_ne hεpos
      hαbar_spec hkε hδloc_pos hδloc_spec hτ₂_endpoint_le_alpha hτ₂_eq hpkg₂
  · have hσ_prefix :
        ∀ q ∈ Set.Icc (0 : ℝ) σ,
          A k + ((seed₃ + βmid) + q) • u ∈ initialSublevelSet f A.x0 := by
      intro q hq
      -- Every point before the strict inner first-bad endpoint stays on the reseeded prefix.
      exact hleft₂ q ⟨hq.1, le_trans hq.2 hσ_lt.le⟩ (lt_of_le_of_lt hq.2 hσ_lt)
    have hσ_lt_delta : σ < δloc := by
      -- The strict inner endpoint remains inside the same short half-radius cap.
      linarith [hσ_lt, hτ₂.2, hshort_gap.2, hδloc_pos]
    have hσ_lt_initial :
        f (A k + ((seed₃ + βmid) + σ) • u) < f A.x0 := by
      -- Once the whole reseeded prefix up to `σ` is verified, strict endpoint slack reaches `σ`.
      simpa [u] using
        shiftedGoodPrefixEndpoint_strictSlack_lt_initial
          A μ αbar ε δloc hε hRule h_hasGradient hμ h_angle hgrad_ne hεpos hαbar_spec
          hkε hδloc_spec hseedMid hseedMid_mem hseedMid_lt_initial
          ⟨hσ.1, hσ_lt_delta⟩ hσ_prefix
    exact hσ_not_lt_initial hσ_lt_initial

/-- Helper for Theorem 2 5 4: the fixed-target midpoint bridge can be established before the
later wrapper theorem is declared, which keeps the local dependency graph acyclic. -/
private lemma midpointEqCapEndpointMemCoreLocal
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
    {seed₃ τ βmid δloc ηmid : ℝ}
    (hδloc_pos : 0 < δloc)
    (hδloc_spec :
      ∀ ⦃y z : E⦄,
        y ∈ initialSublevelSet f A.x0 →
        z ∈ initialSublevelSet f A.x0 →
        dist y z ≤ δloc →
        ‖g y - g z‖ ≤ (ε * Real.sin μ) / 4)
    (hseed₃ : seed₃ ∈ Set.Icc (0 : ℝ) αbar)
    (hseed₃_cap_le_alpha : seed₃ + τ ≤ αbar)
    (hseed₃_mem :
      A k + seed₃ • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0)
    (hseed₃_lt_initial :
      f (A k + seed₃ • ((‖A.d k‖)⁻¹ • A.d k)) < f A.x0)
    (hτ_short : τ ∈ Set.Ioc (0 : ℝ) (δloc / 2))
    (hβmid : βmid ∈ Set.Ioo (max (τ / 2) (τ - δloc / 2)) τ)
    (hβmid_prefix :
      ∀ q ∈ Set.Icc (0 : ℝ) βmid,
        A k + (seed₃ + q) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0)
    (hβmid_lt_initial :
      f (A k + (seed₃ + βmid) • ((‖A.d k‖)⁻¹ • A.d k)) < f A.x0)
    (hηmid_pos : 0 < ηmid)
    (hηmid_extend :
      ∀ q ∈ Set.Ioc βmid (min τ (βmid + ηmid)),
        A k + (seed₃ + q) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0) :
    A k + (seed₃ + τ) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0 := by
  let u : E := (‖A.d k‖)⁻¹ • A.d k
  have hβmid_pos : 0 < βmid := by
    -- The midpoint lies strictly to the right of `τ / 2`, hence in particular it is positive.
    have hτ_half_lt_βmid : τ / 2 < βmid := lt_of_le_of_lt (le_max_left _ _) hβmid.1
    linarith [hτ_short.1]
  have hseedMid : seed₃ + βmid ∈ Set.Icc (0 : ℝ) αbar := by
    constructor
    · -- The midpoint seed stays on the nonnegative part of the search ray.
      exact add_nonneg hseed₃.1 hβmid_pos.le
    · -- The midpoint still lies to the left of the original capped endpoint `seed₃ + τ`.
      linarith [hseed₃_cap_le_alpha, hβmid.2]
  have hseedMid_cap_le_alpha : (seed₃ + βmid) + (τ - βmid) ≤ αbar := by
    -- Rewriting the shifted suffix endpoint recovers the original capped endpoint `seed₃ + τ`.
    have hrewrite : (seed₃ + βmid) + (τ - βmid) = seed₃ + τ := by ring
    rw [hrewrite]
    exact hseed₃_cap_le_alpha
  have hseedMid_mem :
      A k + (seed₃ + βmid) • u ∈ initialSublevelSet f A.x0 := by
    -- The verified midpoint prefix already contains the reseeded suffix base point itself.
    simpa [u, add_assoc, add_left_comm, add_comm] using
      hβmid_prefix βmid ⟨hβmid_pos.le, le_rfl⟩
  have hseedMid_lt_initial :
      f (A k + (seed₃ + βmid) • u) < f A.x0 := by
    -- The midpoint strict slack becomes the strict-good base value for the suffix ray.
    simpa [u, add_assoc, add_left_comm, add_comm] using hβmid_lt_initial
  have hshort_gap : τ - βmid ∈ Set.Ioc (0 : ℝ) (δloc / 2) := by
    -- The residual gap after the midpoint stays inside the half-radius cap.
    exact
      ⟨(midpointResidualGap_mem_shortCap hβmid).1, (midpointResidualGap_mem_shortCap hβmid).2.le⟩
  obtain ⟨η, hη_pos, hpost_seed⟩ :=
    midpointSuffixLocalSeed
      (A := A) (k := k) (seed₃ := seed₃) (τ := τ) (βmid := βmid) (ηmid := ηmid)
      hηmid_pos hηmid_extend
  have hendpoint_mem :
      A k + ((seed₃ + βmid) + (τ - βmid)) • u ∈ initialSublevelSet f A.x0 := by
    by_contra hendpoint_bad
    -- Route correction: all stable midpoint packaging is done above, so only the reseeded
    -- fixed-endpoint contradiction remains.
    exact midpointEqCapReseededSuffixBadPackageFalseLocal
      A μ αbar ε hε hRule h_hasGradient h_gradUniform hμ h_angle hgrad_ne hεpos
      hαbar_spec hkε hδloc_pos hδloc_spec hseedMid hseedMid_cap_le_alpha
      (by simpa [u] using hseedMid_mem)
      (by simpa [u] using hseedMid_lt_initial) hshort_gap
      (by

        exact ⟨η, hη_pos, by
          intro q hq
          simpa [u] using hpost_seed q hq⟩)
      (by simpa [u] using hendpoint_bad)
  have hrewrite : (seed₃ + βmid) + (τ - βmid) = seed₃ + τ := by
    -- The reseeded suffix endpoint is exactly the original fixed target.
    ring
  simpa [u, hrewrite, add_assoc, add_left_comm, add_comm] using hendpoint_mem
lemma firstBadTimeEndpointMemLocal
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
    firstBadTimeMidpointDataLocal
      A μ αbar ε hε hRule h_hasGradient hμ h_angle hgrad_ne hεpos hαbar_spec
      hkε hδloc_pos hδloc_spec hseedAbs hτ_endpoint_le_alpha hseed_mem hseed_lt_initial
      hτ_short hτ_eq hpkgτ
  -- Route correction: this file already owns the fixed-target midpoint bridge, so rebuild the
  -- endpoint directly here and avoid importing `FirstBadTimeCore`.
  exact midpointEqCapEndpointMemCoreLocal
    A μ αbar ε hε hRule h_hasGradient h_gradUniform hμ h_angle hgrad_ne hεpos
    hαbar_spec hkε hδloc_pos hδloc_spec hseedAbs hτ_endpoint_le_alpha hseed_mem
    hseed_lt_initial hτ_short hβmid hβmid_prefix hβmid_lt_initial hηmid_pos
    hηmid_extend

/-- Helper for Chapter02 Theorem 2.5.4: the fixed-endpoint equality branch should rebuild
endpoint membership on the original outer ray and then contradict the stored bad package. -/
lemma strictGoodSuffixEqBranchFalseLocal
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
    -- Rebuild the outer endpoint membership from the local first-bad-time midpoint data.
    exact firstBadTimeEndpointMemLocal
      A μ αbar ε hε hRule h_hasGradient h_gradUniform hμ h_angle hgrad_ne hεpos
      hαbar_spec hkε hδloc_pos hδloc_spec hseedAbs hτ_endpoint_le_alpha hseed_mem
      hseed_lt_initial hτ_short hτ_eq hleft hτ_not_lt_initial hpkgτ
  -- The bad package already records that this endpoint cannot lie in the initial sublevel set.
  exact badSeedPackageFalseOfEndpointMem (A := A) (hpkg := hpkgτ) hendpoint_mem

/-- Helper for Chapter02 Theorem 2.5.4: a strict-good suffix base together with one local
right-neighborhood witness should already bridge its whole short residual cap. -/
lemma strictGoodSuffixCoversCap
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
  -- Reduce the cap endpoint to the earlier first-bad-package contradiction owner.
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
  obtain ⟨σ, hσ, hσ_eq, hleftσ, hσ_not_lt_initial, hpkgσ⟩ :=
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
    -- Route correction: the remaining blocker is only the fixed-endpoint equality branch on the
    -- original outer ray, so keep that endpoint reconstruction isolated in one local helper.
    exact strictGoodSuffixEqBranchFalseLocal
      A μ αbar ε hε hRule h_hasGradient h_gradUniform hμ h_angle hgrad_ne hεpos
      hαbar_spec hkε hδloc_pos hδloc_spec hseedAbs hτ_endpoint_le_alpha hseed_mem
      hseed_lt_initial hτ_short hτ_eq hleft hτ_not_lt_initial hpkgτ
  · -- The strict inner branch is already impossible by the verified outer prefix.
    exact strictGoodSuffixStrictBranchFalseLocal
      A μ αbar ε δloc hε hRule h_hasGradient hμ h_angle hgrad_ne hεpos hαbar_spec
      hkε hδloc_spec hseedAbs hseed_mem hseed_lt_initial hτ_short hleft ⟨hσ.1, hσ_lt⟩
      hσ_not_lt_initial

/-- Helper for Chapter02 Theorem 2.5.4: once the original seed `seed₃` has one strict-good
midpoint `βmid` together with its verified left prefix and a short right extension, the fixed
endpoint `seed₃ + τ` should already lie in the initial sublevel set. -/
lemma midpointEqCapEndpointMemLocal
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
    {seed₃ τ βmid δloc ηmid : ℝ}
    (hδloc_pos : 0 < δloc)
    (hδloc_spec :
      ∀ ⦃y z : E⦄,
        y ∈ initialSublevelSet f A.x0 →
        z ∈ initialSublevelSet f A.x0 →
        dist y z ≤ δloc →
        ‖g y - g z‖ ≤ (ε * Real.sin μ) / 4)
    (hseed₃ : seed₃ ∈ Set.Icc (0 : ℝ) αbar)
    (hseed₃_cap_le_alpha : seed₃ + τ ≤ αbar)
    (hseed₃_mem :
      A k + seed₃ • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0)
    (hseed₃_lt_initial :
      f (A k + seed₃ • ((‖A.d k‖)⁻¹ • A.d k)) < f A.x0)
    (hτ_short : τ ∈ Set.Ioc (0 : ℝ) (δloc / 2))
    (hβmid : βmid ∈ Set.Ioo (max (τ / 2) (τ - δloc / 2)) τ)
    (hβmid_prefix :
      ∀ q ∈ Set.Icc (0 : ℝ) βmid,
        A k + (seed₃ + q) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0)
    (hβmid_lt_initial :
      f (A k + (seed₃ + βmid) • ((‖A.d k‖)⁻¹ • A.d k)) < f A.x0)
    (hηmid_pos : 0 < ηmid)
    (hηmid_extend :
      ∀ q ∈ Set.Ioc βmid (min τ (βmid + ηmid)),
        A k + (seed₃ + q) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0) :
    A k + (seed₃ + τ) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0 := by
  exact midpointEqCapEndpointMemCoreLocal
    A μ αbar ε hε hRule h_hasGradient h_gradUniform hμ h_angle hgrad_ne hεpos
    hαbar_spec hkε hδloc_pos hδloc_spec hseed₃ hseed₃_cap_le_alpha hseed₃_mem
    hseed₃_lt_initial hτ_short hβmid hβmid_prefix hβmid_lt_initial hηmid_pos
    hηmid_extend

/-- Helper for Chapter02 Theorem 2.5.4: the equality-branch midpoint reseeding is impossible,
because its fixed-endpoint bad package yields an inner endpoint that still lies on the original
strict-good prefix and therefore must already have strict slack. -/
lemma midpointReseededEqCapContradiction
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
    {seed₃ seedMid' τ βmid δloc : ℝ}
    (hδloc_pos : 0 < δloc)
    (hδloc_spec :
      ∀ ⦃y z : E⦄,
        y ∈ initialSublevelSet f A.x0 →
        z ∈ initialSublevelSet f A.x0 →
        dist y z ≤ δloc →
        ‖g y - g z‖ ≤ (ε * Real.sin μ) / 4)
    (hseed₃ : seed₃ ∈ Set.Icc (0 : ℝ) αbar)
    (hseed₃_mem :
      A k + seed₃ • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0)
    (hseed₃_lt_initial :
      f (A k + seed₃ • ((‖A.d k‖)⁻¹ • A.d k)) < f A.x0)
    (hseed₃_cap_le_alpha : seed₃ + τ ≤ αbar)
    (hτ_short : τ ∈ Set.Ioc (0 : ℝ) (δloc / 2))
    (hleft :
      ∀ q ∈ Set.Icc (0 : ℝ) τ, q < τ →
        A k + (seed₃ + q) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0)
    (hβmid_nonneg : 0 ≤ βmid)
    (hβmid : βmid ∈ Set.Ioo (max (τ / 2) (τ - δloc / 2)) τ)
    (hβmid_prefix :
      ∀ q ∈ Set.Icc (0 : ℝ) βmid,
        A k + (seed₃ + q) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0)
    (hβmid_lt_initial :
      f (A k + (seed₃ + βmid) • ((‖A.d k‖)⁻¹ • A.d k)) < f A.x0)
    {ηmid : ℝ}
    (hηmid_pos : 0 < ηmid)
    (hηmid_extend :
      ∀ q ∈ Set.Ioc βmid (min τ (βmid + ηmid)),
        A k + (seed₃ + q) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0)
    (hseedMid'_eq : seedMid' = seed₃ + βmid)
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
        A k + (seed₃ + τ) • u ∉ initialSublevelSet f A.x0 := by
      -- Reuse the bad package's stored nonmembership after rewriting back to the absolute
      -- endpoint shared with the original prefix.
      exact midpointReseededEndpointNonmem
        (A := A) (k := k) (αbar := αbar) (δloc := δloc) (seed₃ := seed₃)
        (seedMid' := seedMid') (τ := τ) (βmid := βmid) hseedMid'_eq hpkg_reseeded
    have hendpoint_mem :
        A k + (seed₃ + τ) • u ∈ initialSublevelSet f A.x0 := by
      -- Route correction: consume only the isolated fixed-target half-radius bridge instead of
      -- rebuilding the transport layer inside this contradiction owner.
      simpa [u] using
        midpointEqCapEndpointMemLocal
          A μ αbar ε hε hRule h_hasGradient h_gradUniform hμ h_angle hgrad_ne hεpos
          hαbar_spec hkε hδloc_pos hδloc_spec hseed₃ hseed₃_cap_le_alpha hseed₃_mem
          hseed₃_lt_initial hτ_short hβmid hβmid_prefix hβmid_lt_initial hηmid_pos
          hηmid_extend
    exact False.elim <| hendpoint_nonmem hendpoint_mem
  · have hinner_le_outer : βmid + τ₂ ≤ τ := by
      -- The reseeded obstruction remains inside the original bad-time window.
      linarith [hτ₂.2]
    have hinner_lt_outer : βmid + τ₂ < τ := by
      -- In the strict branch, the inner bad time stays strictly before the outer endpoint.
      linarith [hτ₂_lt_cap, hβmid.2]
    have hinner_mem :
        A k + (seed₃ + (βmid + τ₂)) • u ∈ initialSublevelSet f A.x0 := by
      -- Transport the inner obstruction back to the original strict-left prefix.
      exact hleft (βmid + τ₂) ⟨add_nonneg hβmid_nonneg hτ₂.1.le, hinner_lt_outer.le⟩
        hinner_lt_outer
    have hinner_prefix :
        ∀ q ∈ Set.Icc (0 : ℝ) (βmid + τ₂),
          A k + (seed₃ + q) • u ∈ initialSublevelSet f A.x0 := by
      intro q hq
      rcases eq_or_lt_of_le hq.2 with hq_eq | hq_lt
      · -- The endpoint case is exactly the transported inner obstruction.
        simpa [u, hq_eq, add_assoc, add_left_comm, add_comm] using hinner_mem
      · -- Every strict-left point still lies on the original good prefix.
        have hq_lt_tau : q < τ := lt_of_lt_of_le hq_lt hinner_le_outer
        exact hleft q ⟨hq.1, hq_lt_tau.le⟩ hq_lt_tau
    have hinner_lt_delta : βmid + τ₂ < δloc := by
      -- The transported obstruction stays inside the original short-cap radius.
      linarith [hinner_lt_outer, hτ_short.2, hδloc_pos]
    have hinner_lt_initial :
        f (A k + (seed₃ + (βmid + τ₂)) • u) < f A.x0 := by
      -- Strict endpoint slack propagates from the strict-good seed along that recovered prefix.
      simpa [u] using
        shiftedGoodPrefixEndpoint_strictSlack_lt_initial
          A μ αbar ε δloc hε hRule h_hasGradient hμ h_angle hgrad_ne hεpos hαbar_spec
          hkε hδloc_spec hseed₃ hseed₃_mem hseed₃_lt_initial
          ⟨add_pos_of_nonneg_of_pos hβmid_nonneg hτ₂.1, hinner_lt_delta⟩ hinner_prefix
    have hrewrite : seedMid' + τ₂ = seed₃ + (βmid + τ₂) := by
      -- Rewrite the reseeded coordinate back to the original absolute one.
      rw [hseedMid'_eq]
      ring
    have hinner_lt_initial' :
        f (A k + (seedMid' + τ₂) • u) < f A.x0 := by
      -- The contradiction must be stated in the reseeded coordinates expected by the package.
      simpa [u, hrewrite, add_assoc, add_left_comm, add_comm] using hinner_lt_initial
    exact hτ₂_not_lt_initial hinner_lt_initial'

/-- Helper for Chapter02 Theorem 2.5.4: the descended equality branch should already force the
shared endpoint `seedMid + τ₃` back into the initial sublevel set before the fixed-endpoint
package adapter is used again. -/
lemma secondEqCapEndpointMemOfEqCapCase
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
    {seedMid τ₃ seed₃ gap₃ δloc τ βmid ηmid : ℝ}
    (hδloc_pos : 0 < δloc)
    (hδloc_spec :
      ∀ ⦃y z : E⦄,
        y ∈ initialSublevelSet f A.x0 →
        z ∈ initialSublevelSet f A.x0 →
        dist y z ≤ δloc →
        ‖g y - g z‖ ≤ (ε * Real.sin μ) / 4)
    (hendpoint_le_alpha : seedMid + τ₃ ≤ αbar)
    (hseed₃ : seed₃ ∈ Set.Icc (0 : ℝ) αbar)
    (hseed₃_mem :
      A k + seed₃ • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0)
    (hseed₃_lt_initial :
      f (A k + seed₃ • ((‖A.d k‖)⁻¹ • A.d k)) < f A.x0)
    (hτ₃_short : τ₃ ∈ Set.Ioc (0 : ℝ) (δloc / 2))
    (hleft :
      ∀ q ∈ Set.Icc (0 : ℝ) τ, q < τ →
        A k + (seed₃ + q) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0)
    (hτ : τ ∈ Set.Ioc (0 : ℝ) gap₃)
    (hτ_eq_gap₃ : τ = gap₃)
    (hβmid : βmid ∈ Set.Ioo (max (τ / 2) (τ - δloc / 2)) τ)
    (hβmid_prefix :
      ∀ q ∈ Set.Icc (0 : ℝ) βmid,
        A k + (seed₃ + q) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0)
    (hβmid_lt_initial :
      f (A k + (seed₃ + βmid) • ((‖A.d k‖)⁻¹ • A.d k)) < f A.x0)
    (hηmid_pos : 0 < ηmid)
    (hηmid_extend :
      ∀ q ∈ Set.Ioc βmid (min τ (βmid + ηmid)),
        A k + (seed₃ + q) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0)
    (hτ₃_not_lt_initial :
      ¬ f (A k + (seedMid + τ₃) • ((‖A.d k‖)⁻¹ • A.d k)) < f A.x0)
    (hpkg₄ : badSeedPackage (k := k) A αbar δloc (seedMid + τ₃) seed₃ gap₃)
    (hseedMid_lt_seed₃ : seedMid < seed₃)
    (hgap₃_lt_τ₃ : gap₃ < τ₃) :
    A k + (seedMid + τ₃) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0 := by
  let u : E := (‖A.d k‖)⁻¹ • A.d k
  have hτ₃_target :
      τ₃ ∈ Set.Ioc (seed₃ - seedMid) (min τ₃ (seed₃ - seedMid + δloc / 2)) := by
    simpa using
      (secondEqCapShiftedSeedData
        (A := A) (k := k) (αbar := αbar) (δloc := δloc) (seedMid := seedMid)
        (τ₃ := τ₃) (seed₃ := seed₃) (gap₃ := gap₃)
        hpkg₄ hseedMid_lt_seed₃ hgap₃_lt_τ₃).2.2.2.2.2.2.2
  have hgap_target :
      (seed₃ - seedMid) + τ ∈
        Set.Ioc (seed₃ - seedMid) (min τ₃ (seed₃ - seedMid + δloc / 2)) := by
    constructor
    · linarith [hτ.1]
    · refine le_min ?_ ?_
      · have hendpoint₃ : seed₃ + gap₃ = seedMid + τ₃ := by
          rcases hpkg₄ with ⟨_, _, hendpoint₃, _, _, _, _, _⟩
          exact hendpoint₃
        have hτ₃_eq : τ₃ = (seed₃ - seedMid) + τ := by
          rw [hτ_eq_gap₃]
          linarith
        rw [hτ₃_eq]
      · have hτ_short : τ ∈ Set.Ioc (0 : ℝ) (δloc / 2) := by
          simpa [hτ_eq_gap₃] using
            (show gap₃ ∈ Set.Ioc (0 : ℝ) (δloc / 2) from hpkg₄.2.1)
        linarith [hτ_short.2]
  have hmid_reseeded :
      let seedMid' : ℝ := (seedMid + (seed₃ - seedMid)) + βmid
      seedMid' ∈ Set.Icc (0 : ℝ) αbar ∧
        seedMid' + (τ - βmid) ≤ αbar ∧
        A k + seedMid' • u ∈ initialSublevelSet f A.x0 ∧
        f (A k + seedMid' • u) < f A.x0 ∧
        τ - βmid ∈ Set.Ioc (0 : ℝ) (δloc / 2) ∧
        (∃ η > 0, ∀ q ∈ Set.Ioc (0 : ℝ) (min (τ - βmid) η),
          A k + (seedMid' + q) • u ∈ initialSublevelSet f A.x0) := by
    have hleft_shifted :
        ∀ q ∈ Set.Icc (0 : ℝ) τ, q < τ →
          A k + ((seedMid + (seed₃ - seedMid)) + q) • u ∈ initialSublevelSet f A.x0 := by
      intro q hq hq_lt
      have hshift_eq : seedMid + (seed₃ - seedMid) = seed₃ := by
        ring
      simpa [u, hshift_eq, add_assoc, add_left_comm, add_comm] using hleft q hq hq_lt
    have hβmid_prefix_shifted :
        ∀ q ∈ Set.Icc (0 : ℝ) βmid,
          A k + ((seedMid + (seed₃ - seedMid)) + q) • u ∈ initialSublevelSet f A.x0 := by
      intro q hq
      have hshift_eq : seedMid + (seed₃ - seedMid) = seed₃ := by
        ring
      simpa [u, hshift_eq, add_assoc, add_left_comm, add_comm] using hβmid_prefix q hq
    have hβmid_lt_initial_shifted :
        f (A k + ((seedMid + (seed₃ - seedMid)) + βmid) • u) < f A.x0 := by
      -- Rewrite the midpoint strict slack into the shifted coordinate expected by the reseeding API.
      simpa [u, add_assoc, add_left_comm, add_comm] using hβmid_lt_initial
    have hτ_shifted :
        τ ∈ Set.Ioc (0 : ℝ) (((seed₃ - seedMid) + τ) - (seed₃ - seedMid)) := by
      simpa [hτ_eq_gap₃] using hτ
    have hseed_shift_eq : seedMid + (seed₃ - seedMid) = seed₃ := by
      ring
    have hseed_shifted :
        seedMid + (seed₃ - seedMid) ∈ Set.Icc (0 : ℝ) αbar := by
      simpa [hseed_shift_eq] using hseed₃
    have hseed_shifted_mem :
        A k + (seedMid + (seed₃ - seedMid)) • u ∈ initialSublevelSet f A.x0 := by
      simpa [u, hseed_shift_eq, add_assoc, add_left_comm, add_comm] using hseed₃_mem
    have hseed_shifted_lt_initial :
        f (A k + (seedMid + (seed₃ - seedMid)) • u) < f A.x0 := by
      simpa [u, hseed_shift_eq, add_assoc, add_left_comm, add_comm] using hseed₃_lt_initial
    -- Package the midpoint reseeding data; the remaining blocker is only the endpoint owner.
    have hgap_target' :
        (seed₃ - seedMid) + τ ∈
          Set.Ioc (seed₃ - seedMid)
            (min (seedMid + τ₃ - seedMid) (seed₃ - seedMid + δloc / 2)) := by
      have hshift_eq : seedMid + τ₃ - seedMid = τ₃ := by
        ring
      simpa [hshift_eq] using hgap_target
    simpa [u, add_assoc, add_left_comm, add_comm] using
      midpointSeedReseededData
        A μ αbar ε hε hRule h_hasGradient h_gradUniform hμ h_angle hgrad_ne hεpos
        hαbar_spec
        hkε hδloc_pos hδloc_spec hendpoint_le_alpha hseed_shifted hseed_shifted_mem
        hseed_shifted_lt_initial
        hgap_target' hτ_shifted hleft_shifted hβmid hβmid_prefix_shifted
        hβmid_lt_initial_shifted
        hηmid_pos
        (by
          intro q hq
          have hshift_eq : seedMid + (seed₃ - seedMid) = seed₃ := by
            ring
          have hq' : q ∈ Set.Ioc βmid (min τ (βmid + ηmid)) := by
            refine ⟨hq.1, le_min ?_ ?_⟩
            · have hq_le :
                q ≤ ((seed₃ - seedMid) + τ) - (seed₃ - seedMid) :=
                  le_trans hq.2 (min_le_left _ _)
              linarith
            · exact le_trans hq.2 (min_le_right _ _)
          have hηmid_mem :
              A k + ((seedMid + (seed₃ - seedMid)) + q) • ((‖A.d k‖)⁻¹ • A.d k) ∈
                initialSublevelSet f A.x0 := by
            simpa [hshift_eq, add_assoc, add_left_comm, add_comm] using hηmid_extend q hq'
          exact hηmid_mem)
  have hβmid_pos : 0 < βmid := by
    -- The midpoint remains strictly to the right of `τ / 2`.
    have hτ_half_lt_βmid : τ / 2 < βmid := lt_of_le_of_lt (le_max_left _ _) hβmid.1
    linarith [hτ.1]
  have hτ_short : τ ∈ Set.Ioc (0 : ℝ) (δloc / 2) := by
    -- In the equality branch, the descended bad time is exactly the residual gap `gap₃`.
    simpa [hτ_eq_gap₃] using
      (show gap₃ ∈ Set.Ioc (0 : ℝ) (δloc / 2) from hpkg₄.2.1)
  let seedMid' : ℝ := (seedMid + (seed₃ - seedMid)) + βmid
  have hmid_reseeded' :
      seedMid' ∈ Set.Icc (0 : ℝ) αbar ∧
        seedMid' + (τ - βmid) ≤ αbar ∧
        A k + seedMid' • u ∈ initialSublevelSet f A.x0 ∧
        f (A k + seedMid' • u) < f A.x0 ∧
        τ - βmid ∈ Set.Ioc (0 : ℝ) (δloc / 2) ∧
        (∃ η > 0, ∀ q ∈ Set.Ioc (0 : ℝ) (min (τ - βmid) η),
          A k + (seedMid' + q) • u ∈ initialSublevelSet f A.x0) := by
    -- Rewrite the midpoint reseeding data into the concrete absolute seed `seedMid'`.
    simpa [seedMid', u, add_assoc, add_left_comm, add_comm] using hmid_reseeded
  rcases hmid_reseeded' with ⟨hseedMid', hseedMid'_cap_le_alpha, hseedMid'_mem,
    hseedMid'_lt_initial, hshort_gap, hpost_seed⟩
  have hseedMid'_eq : seedMid' = seed₃ + βmid := by
    -- The reseeded midpoint is the descended seed shifted by the midpoint offset `βmid`.
    dsimp [seedMid']
    ring
  have hseed₃_cap_le_alpha : seed₃ + τ ≤ αbar := by
    -- The original seed plus the descended gap reaches the same endpoint as the bad package.
    rcases hpkg₄ with ⟨_, _, hendpoint₃, _, _, _, _, _⟩
    rw [hτ_eq_gap₃]
    linarith
  have hendpoint_reseeded_bad :
      A k + (seedMid' + (τ - βmid)) • u ∉ initialSublevelSet f A.x0 := by
    have hrewrite : seedMid' + (τ - βmid) = seed₃ + gap₃ := by
      rw [hseedMid'_eq]
      rw [hτ_eq_gap₃]
      ring
    -- The reseeded local cap ends at the same bad endpoint as the descended package.
    have hendpoint_nonmem₃ :
        A k + (seed₃ + gap₃) • u ∉ initialSublevelSet f A.x0 := by
      rcases hpkg₄ with ⟨_, _, _, _, _, _, _, hendpoint_nonmem₃⟩
      simpa [u] using hendpoint_nonmem₃
    simpa [u, hrewrite, add_assoc, add_left_comm, add_comm] using hendpoint_nonmem₃
  have hpkg_reseeded :
      badSeedPackage (k := k) A αbar δloc (seedMid' + (τ - βmid)) seedMid' (τ - βmid) := by
    -- Package the midpoint-reseeded local data as one earlier fixed-endpoint bad package.
    exact midpointReseededBadPackage
      (A := A) (k := k) (αbar := αbar) (δloc := δloc) (seed₃ := seed₃)
      (seedMid' := seedMid') (τ := τ) (βmid := βmid) hseedMid'_eq hseedMid'
      hseedMid'_mem hseedMid'_lt_initial hshort_gap hpost_seed hleft hβmid_pos.le
      hendpoint_reseeded_bad
  exact False.elim <|
    midpointReseededEqCapContradiction
      A μ αbar ε hε hRule h_hasGradient h_gradUniform hμ h_angle hgrad_ne hεpos
      hαbar_spec hkε hδloc_pos hδloc_spec hseed₃ hseed₃_mem hseed₃_lt_initial
      hseed₃_cap_le_alpha hτ_short hleft hβmid_pos.le hβmid hβmid_prefix
      hβmid_lt_initial hηmid_pos hηmid_extend hseedMid'_eq hseedMid'_cap_le_alpha
      hpkg_reseeded

/-- Helper for Chapter02 Theorem 2.5.4: the descended equality branch should already force the
shared endpoint `seedMid + τ₃` back into the initial sublevel set before the fixed-endpoint
package adapter is used again. -/
lemma secondEqCapEndpointMem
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
    {seedMid τ₃ seed₃ gap₃ δloc : ℝ}
    (hδloc_pos : 0 < δloc)
    (hδloc_spec :
      ∀ ⦃y z : E⦄,
        y ∈ initialSublevelSet f A.x0 →
        z ∈ initialSublevelSet f A.x0 →
        dist y z ≤ δloc →
        ‖g y - g z‖ ≤ (ε * Real.sin μ) / 4)
    (hendpoint_le_alpha : seedMid + τ₃ ≤ αbar)
    (hseedMid : seedMid ∈ Set.Icc (0 : ℝ) αbar)
    (hseedMid_mem :
      A k + seedMid • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0)
    (hseedMid_lt_initial :
      f (A k + seedMid • ((‖A.d k‖)⁻¹ • A.d k)) < f A.x0)
    (hτ₃_short : τ₃ ∈ Set.Ioc (0 : ℝ) (δloc / 2))
    (hleft₃ :
      ∀ t ∈ Set.Icc (0 : ℝ) τ₃, t < τ₃ →
        A k + (seedMid + t) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0)
    (hτ₃_not_lt_initial :
      ¬ f (A k + (seedMid + τ₃) • ((‖A.d k‖)⁻¹ • A.d k)) < f A.x0)
    (hpkg₄ : badSeedPackage (k := k) A αbar δloc (seedMid + τ₃) seed₃ gap₃)
    (hseedMid_lt_seed₃ : seedMid < seed₃)
    (hgap₃_lt_τ₃ : gap₃ < τ₃) :
    A k + (seedMid + τ₃) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0 := by
  -- Route correction: the remaining blocker is no longer the outer package adapter. The only
  -- open work is this descended equality branch, now isolated at the exact fixed target
  -- `seedMid + τ₃`.
  let u : E := (‖A.d k‖)⁻¹ • A.d k
  have hpkg₄_data := hpkg₄
  rcases hpkg₄_data with ⟨_, _, hendpoint₃, _, _, _, _, hendpoint_nonmem₃⟩
  obtain ⟨hseed₃, hcap₃_le_alpha, hseed₃_mem, hseed₃_lt_initial, hgap₃, hseed₃_local⟩ :=
    badSeedPackageLocalCapData
      (A := A) (k := k) (hendAbs_le_alpha := hendpoint_le_alpha) hpkg₄
  obtain ⟨hβ₃_open, hshift_eq, hτ₃_eq_shift, _, _, _, _, _⟩ :=
    secondEqCapShiftedSeedData
      (A := A) (k := k) (αbar := αbar) (δloc := δloc) (seedMid := seedMid)
      (τ₃ := τ₃) (seed₃ := seed₃) (gap₃ := gap₃) hpkg₄ hseedMid_lt_seed₃ hgap₃_lt_τ₃
  have hendpoint_bad₃ :
      A k + (seed₃ + gap₃) • u ∉ initialSublevelSet f A.x0 := by
    simpa [u] using hendpoint_nonmem₃
  obtain ⟨τ, βmid, hτ, hτ_eq, hleft, hτ_not_lt_initial, hβmid, hβmid_prefix,
      hβmid_lt_initial, ηmid, hηmid_pos, hηmid_extend⟩ :=
    seededPrefixFirstBadTimeData
      A μ αbar ε hε hRule h_hasGradient hμ h_angle hgrad_ne hεpos hαbar_spec
      hkε hδloc_pos hδloc_spec hseed₃ hcap₃_le_alpha hseed₃_mem hseed₃_lt_initial hgap₃
      hseed₃_local hendpoint_bad₃
  rcases lt_or_eq_of_le hτ.2 with hτ_lt_gap₃ | hτ_eq_gap₃
  · have hτ_abs_lt_outer : (seed₃ - seedMid) + τ < τ₃ := by
      -- The first bad time for the descended package still lies strictly before the original
      -- outer endpoint, so the old strict-left prefix closes this branch immediately.
      rw [hτ₃_eq_shift]
      linarith
    have hτ_outer_mem :
        A k + (seedMid + (τ + (seed₃ - seedMid))) • u ∈ initialSublevelSet f A.x0 := by
      -- Transport the inner first-bad-time endpoint back to the original shifted prefix.
      simpa [add_assoc, add_left_comm, add_comm] using
        hleft₃
          ((seed₃ - seedMid) + τ)
          ⟨add_nonneg hβ₃_open.1.le hτ.1.le, hτ_abs_lt_outer.le⟩
          hτ_abs_lt_outer
    have hτ_mem :
        A k + (seed₃ + τ) • u ∈ initialSublevelSet f A.x0 := by
      have hrewrite : seedMid + (τ + (seed₃ - seedMid)) = seed₃ + τ := by
        ring
      simpa [u, hrewrite, add_assoc, add_left_comm, add_comm] using hτ_outer_mem
    have hτ_prefix :
        ∀ q ∈ Set.Icc (0 : ℝ) τ,
          A k + (seed₃ + q) • u ∈ initialSublevelSet f A.x0 := by
      intro q hq
      rcases eq_or_lt_of_le hq.2 with hq_eq | hq_lt
      · -- Close the endpoint case with the transported outer prefix.
        simpa [u, hq_eq] using hτ_mem
      · -- Every strict-left point is already part of the descended package prefix.
        exact hleft q hq hq_lt
    have hτ_lt_delta : τ < δloc := by
      -- The descended first-bad-time endpoint still lies inside the same short cap.
      linarith [hτ.2, hgap₃.2]
    have hτ_lt_initial :
        f (A k + (seed₃ + τ) • u) < f A.x0 := by
      -- Once the endpoint itself is back in the sublevel set, the descended strict-good seed
      -- transfers strict slack to that endpoint.
      simpa [u] using
        shiftedGoodPrefixEndpoint_strictSlack_lt_initial
          A μ αbar ε δloc hε hRule h_hasGradient hμ h_angle hgrad_ne hεpos hαbar_spec
          hkε hδloc_spec hseed₃ hseed₃_mem hseed₃_lt_initial ⟨hτ.1, hτ_lt_delta⟩ hτ_prefix
    exact False.elim <| hτ_not_lt_initial hτ_lt_initial
  · -- Route correction: isolate the equality branch into its own declaration so the midpoint
    -- reseeding contradiction uses a fresh elaboration budget.
    have hηmid_extend_target :
        ∀ q ∈ Set.Ioc βmid (min τ (βmid + ηmid)),
          A k + (seed₃ + q) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0 := by
      intro q hq
      have hq' : q ∈ Set.Ioc βmid (min gap₃ (βmid + ηmid)) := by
        simpa [hτ_eq_gap₃] using hq
      exact hηmid_extend q hq'
    exact secondEqCapEndpointMemOfEqCapCase
      A μ αbar ε hε hRule h_hasGradient h_gradUniform hμ h_angle hgrad_ne hεpos
      hαbar_spec hkε hδloc_pos hδloc_spec hendpoint_le_alpha hseed₃ hseed₃_mem
      hseed₃_lt_initial hτ₃_short hleft hτ hτ_eq_gap₃ hβmid hβmid_prefix
      hβmid_lt_initial hηmid_pos hηmid_extend_target hτ₃_not_lt_initial hpkg₄
      hseedMid_lt_seed₃ hgap₃_lt_τ₃

/-- Helper for Chapter02 Theorem 2.5.4: a midpoint first-bad-time package should already force
its endpoint `τ` back into the initial sublevel set. This is the primitive bridge still needed
to remove the remaining owner cycle. -/
lemma shiftedMidpointPackageBridgesTau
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
    {γ δloc s β t τ βmid ηmid : ℝ}
    (hδloc_pos : 0 < δloc)
    (hδloc_spec :
      ∀ ⦃y z : E⦄,
        y ∈ initialSublevelSet f A.x0 →
        z ∈ initialSublevelSet f A.x0 →
        dist y z ≤ δloc →
        ‖g y - g z‖ ≤ (ε * Real.sin μ) / 4)
    (hs_le_alpha : s ≤ αbar)
    (hγβ : γ + β ∈ Set.Icc (0 : ℝ) αbar)
    (hseed_mem :
      A k + (γ + β) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0)
    (hseed_lt_initial :
      f (A k + (γ + β) • ((‖A.d k‖)⁻¹ • A.d k)) < f A.x0)
    (ht : t ∈ Set.Ioc β (min (s - γ) (β + δloc / 2)))
    (hτ : τ ∈ Set.Ioc (0 : ℝ) (t - β))
    (hleft :
      ∀ q ∈ Set.Icc (0 : ℝ) τ, q < τ →
        A k + ((γ + β) + q) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0)
    (hβmid : βmid ∈ Set.Ioo (max (τ / 2) (τ - δloc / 2)) τ)
    (hβmid_prefix :
      ∀ q ∈ Set.Icc (0 : ℝ) βmid,
        A k + ((γ + β) + q) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0)
    (hβmid_lt_initial :
      f (A k + ((γ + β) + βmid) • ((‖A.d k‖)⁻¹ • A.d k)) < f A.x0)
    (hηmid_pos : 0 < ηmid)
    (hηmid_extend :
      ∀ q ∈ Set.Ioc βmid (min (t - β) (βmid + ηmid)),
        A k + ((γ + β) + q) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0) :
    A k + ((γ + β) + τ) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0 := by
  -- Route correction: keep the midpoint transport and the strict-inner branch here, and isolate
  -- only the equality branch that still needs an earlier fixed-endpoint contradiction owner.
  let u : E := (‖A.d k‖)⁻¹ • A.d k
  by_contra hτ_bad
  let seedMid : ℝ := (γ + β) + βmid
  have hτ_le_cap : τ ≤ t - β := hτ.2
  have hβmid_pos : 0 < βmid := by
    -- The midpoint lies strictly to the right of `τ / 2`.
    have hτ_half_lt_beta : τ / 2 < βmid := lt_of_le_of_lt (le_max_left _ _) hβmid.1
    linarith [hτ.1]
  have hshort_gap : τ - βmid ∈ Set.Ioc (0 : ℝ) (δloc / 2) := by
    -- The residual midpoint gap stays inside the strict half-radius cap.
    exact ⟨(midpointResidualGap_mem_shortCap hβmid).1, (midpointResidualGap_mem_shortCap hβmid).2.le⟩
  have hseedMid : seedMid ∈ Set.Icc (0 : ℝ) αbar := by
    constructor
    · -- The reseeded midpoint parameter remains nonnegative.
      dsimp [seedMid]
      exact add_nonneg hγβ.1 hβmid_pos.le
    · -- The midpoint lies before the concrete target `t`, which itself lies before `s`.
      dsimp [seedMid]
      have hseed_lt_t : γ + β + βmid < γ + t := by
        linarith [hβmid.2, hτ.2]
      have hγt_le_s : γ + t ≤ s := by
        have ht_le_gap : t ≤ s - γ := le_trans ht.2 (min_le_left _ _)
        linarith
      exact le_trans hseed_lt_t.le (le_trans hγt_le_s hs_le_alpha)
  have hseedMid_mem :
      A k + seedMid • u ∈ initialSublevelSet f A.x0 := by
    -- The midpoint prefix already certifies the reseeded base point itself.
    simpa [seedMid, u, add_assoc, add_left_comm, add_comm] using
      hβmid_prefix βmid ⟨hβmid_pos.le, le_rfl⟩
  have hseedMid_lt_initial :
      f (A k + seedMid • u) < f A.x0 := by
    -- The midpoint strict slack becomes the reseeded base strict slack.
    simpa [seedMid, u, add_assoc, add_left_comm, add_comm] using hβmid_lt_initial
  have hseedMid_cap_le_alpha : seedMid + (τ - βmid) ≤ αbar := by
    -- The reseeded cap lands back at the same outer endpoint `γ + β + τ`.
    dsimp [seedMid]
    have hseedCap_le_t : γ + β + τ ≤ γ + t := by
      linarith
    have hγt_le_s : γ + t ≤ s := by
      have ht_le_gap : t ≤ s - γ := le_trans ht.2 (min_le_left _ _)
      linarith
    have hrewrite : ((γ + β) + βmid) + (τ - βmid) = γ + β + τ := by
      ring
    rw [hrewrite]
    exact le_trans hseedCap_le_t (le_trans hγt_le_s hs_le_alpha)
  have hpost_seed :
      ∃ η > 0, ∀ q ∈ Set.Ioc (0 : ℝ) (min (τ - βmid) η),
        A k + (seedMid + q) • u ∈ initialSublevelSet f A.x0 := by
    refine ⟨ηmid, hηmid_pos, ?_⟩
    intro q hq
    -- Translate the midpoint neighborhood to the local coordinate anchored at `seedMid`.
    exact postMidpointNeighborhoodToLocalSeed
      (A := A) (k := k) (γ := γ) (β := β) (τ := τ) (βmid := βmid)
      (cap := t - β) (ηmid := ηmid) hτ_le_cap hηmid_extend q hq
  obtain ⟨τ₂, βmid₂, hτ₂, hτ₂_eq, hleft₂, hτ₂_not_lt_initial, hβmid₂, hβmid₂_prefix,
      hβmid₂_lt_initial, η₂, hη₂_pos, hη₂_extend⟩ :=
    seededPrefixFirstBadTimeData
      A μ αbar ε hε hRule h_hasGradient hμ h_angle hgrad_ne hεpos hαbar_spec
      hkε hδloc_pos hδloc_spec hseedMid hseedMid_cap_le_alpha hseedMid_mem
      hseedMid_lt_initial hshort_gap hpost_seed <| by
        simpa [u, seedMid, add_assoc, add_left_comm, add_comm] using hτ_bad
  rcases eq_or_lt_of_le hτ₂.2 with hτ₂_eq_cap | hτ₂_lt_cap
  · -- Route correction: package the second midpoint data directly as one fixed-endpoint bad-seed
    -- package, then discharge the branch through the fixed-endpoint contradiction owner.
    have hτ₂_short : τ₂ ∈ Set.Ioc (0 : ℝ) (δloc / 2) := by
      simpa [hτ₂_eq_cap] using hshort_gap
    have hendpoint₂_bad :
        A k + (seedMid + τ₂) • u ∉ initialSublevelSet f A.x0 := by
      simpa [u, seedMid, add_assoc, add_left_comm, add_comm, hτ₂_eq_cap] using hτ_bad
    have hendpoint₂_le_alpha : seedMid + τ₂ ≤ αbar := by
      simpa [hτ₂_eq_cap] using hseedMid_cap_le_alpha
    have hpost_seed₂ :
        ∃ η > 0, ∀ q ∈ Set.Ioc (0 : ℝ) (min τ₂ η),
          A k + (seedMid + q) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0 := by
      rcases hpost_seed with ⟨η, hη_pos, hη_mem⟩
      refine ⟨η, hη_pos, ?_⟩
      intro q hq
      have hq' : q ∈ Set.Ioc (0 : ℝ) (min (τ - βmid) η) := by
        simpa [hτ₂_eq_cap] using hq
      simpa [u] using hη_mem q hq'
    obtain ⟨τ₃, seed₃, gap₃, hτ₃, hτ₃_eq, hleft₃, hτ₃_not_lt_initial, hpkg₄,
        hseedMid_lt_seed₃, hgap₃_lt_τ₃⟩ :=
      secondEqCapDescendedPackage
        A μ αbar ε hε hRule h_hasGradient h_gradUniform hμ h_angle hgrad_ne hεpos
        hαbar_spec hkε hδloc_pos hδloc_spec hseedMid hendpoint₂_le_alpha hseedMid_mem
        hseedMid_lt_initial hτ₂_short hleft₂ hpost_seed₂ hendpoint₂_bad
    have hendpoint₃_le_alpha : seedMid + τ₃ ≤ αbar := by
      -- The descended equality-branch endpoint stays below the same admissible cap.
      exact le_trans (by linarith [hτ₃.2]) hendpoint₂_le_alpha
    have hτ₃_short : τ₃ ∈ Set.Ioc (0 : ℝ) (δloc / 2) := by
      -- The descended first-bad-time endpoint stays inside the same short half-radius cap.
      refine ⟨hτ₃.1, ?_⟩
      exact le_trans hτ₃.2 hτ₂_short.2
    -- Route correction: the equality branch now targets its own descended fixed endpoint
    -- directly instead of looping back through the later contradiction wrapper.
    have hendpoint₃_mem :
        A k + (seedMid + τ₃) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0 := by
      exact secondEqCapEndpointMem
        A μ αbar ε hε hRule h_hasGradient h_gradUniform hμ h_angle hgrad_ne hεpos
        hαbar_spec hkε hδloc_pos hδloc_spec hendpoint₃_le_alpha hseedMid hseedMid_mem
        hseedMid_lt_initial
        hτ₃_short hleft₃ hτ₃_not_lt_initial hpkg₄ hseedMid_lt_seed₃ hgap₃_lt_τ₃
    have hendpoint₃_eq : seed₃ + gap₃ = seedMid + τ₃ := by
      rcases hpkg₄ with ⟨_, _, hendpoint₃_eq, _, _, _, _, _⟩
      exact hendpoint₃_eq
    have hendpoint₃_mem' :
        A k + (seed₃ + gap₃) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0 := by
      simpa [hendpoint₃_eq, add_assoc, add_left_comm, add_comm] using hendpoint₃_mem
    exact badSeedPackageFalseOfEndpointMem (A := A) (hpkg := hpkg₄) hendpoint₃_mem'
  · have hτ₂_abs_lt_τ : βmid + τ₂ < τ := by
      -- A strict inner first-bad-time stays strictly to the left of the outer endpoint `τ`.
      linarith [hτ₂_lt_cap, hβmid.2]
    have hτ₂_abs_prefix :
        ∀ q ∈ Set.Icc (0 : ℝ) (βmid + τ₂),
          A k + ((γ + β) + q) • u ∈ initialSublevelSet f A.x0 := by
      intro q hq
      exact hleft q ⟨hq.1, le_trans hq.2 hτ₂_abs_lt_τ.le⟩
        (lt_of_le_of_lt hq.2 hτ₂_abs_lt_τ)
    have hτ₂_abs_lt_delta : βmid + τ₂ < δloc := by
      -- The absolute inner endpoint still lies inside the quarter-gap radius.
      have hτ_le_half : τ ≤ δloc / 2 := by
        have ht_le_shift : t ≤ β + δloc / 2 := le_trans ht.2 (min_le_right _ _)
        linarith
      have hτ₂_abs_lt_half : βmid + τ₂ < δloc / 2 := lt_of_lt_of_le hτ₂_abs_lt_τ hτ_le_half
      linarith
    have hτ₂_abs_lt_initial :
        f (A k + ((γ + β) + (βmid + τ₂)) • u) < f A.x0 := by
      -- Pull the strict inner endpoint back to the original shifted strict-left prefix.
      simpa [u] using
        shiftedGoodPrefixEndpoint_strictSlack_lt_initial
          A μ αbar ε δloc hε hRule h_hasGradient hμ h_angle hgrad_ne hεpos hαbar_spec
          hkε hδloc_spec hγβ hseed_mem hseed_lt_initial
          ⟨add_pos hβmid_pos hτ₂.1, hτ₂_abs_lt_delta⟩ hτ₂_abs_prefix
    have hτ₂_not_lt_initial_abs :
        ¬ f (A k + (seedMid + τ₂) • u) < f A.x0 := by
      simpa [u, seedMid, add_assoc, add_left_comm, add_comm] using hτ₂_not_lt_initial
    exact hτ₂_not_lt_initial_abs <| by
      simpa [u, seedMid, add_assoc, add_left_comm, add_comm] using hτ₂_abs_lt_initial

/-- Helper for Chapter02 Theorem 2.5.4: once a strict-good local seed already has one
strict-good interior point `β` with its verified left prefix and a seeded right extension, the
remaining half-radius cap should be bridged from that midpoint package directly. -/
lemma strictGoodSeedLocalHalfRadiusBridgeCore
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
    {seedAbs gap β δloc : ℝ}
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
    (hβ_open : β ∈ Set.Ioo (0 : ℝ) gap)
    (hβ_prefix :
      ∀ t ∈ Set.Icc (0 : ℝ) β,
        A k + (seedAbs + t) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0)
    (hβ_lt_initial :
      f (A k + (seedAbs + β) • ((‖A.d k‖)⁻¹ • A.d k)) < f A.x0)
    (hβ_extend :
      ∃ η > 0, ∀ t ∈ Set.Ioc β (min gap (β + η)),
        A k + (seedAbs + t) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0) :
    ∀ t ∈ Set.Ioc β (min gap (β + δloc / 2)),
      A k + (seedAbs + t) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0 := by
  intro t ht
  let u : E := (‖A.d k‖)⁻¹ • A.d k
  obtain ⟨hseedβ, hseedβ_mem, ht_gap, hseedβ_local⟩ :=
    shiftedStrictGoodSeedTargetData
      (A := A) (k := k) (αbar := αbar) (seedAbs := seedAbs) (gap := gap) (β := β) (t := t)
      (δloc := δloc) hseedAbs hcap_le_alpha hβ_open hβ_prefix hβ_extend ht
  by_contra ht_bad
  obtain ⟨τ, βmid, hτ, hτ_eq, hleft, hτ_not_lt_initial, hβmid, hβmid_prefix,
      hβmid_lt_initial, ηmid, hηmid_pos, hηmid_extend⟩ :=
    strictGoodSeedMidpointData
      A μ αbar ε hε hRule h_hasGradient hμ h_angle hgrad_ne hεpos hαbar_spec
      hkε hδloc_pos hδloc_spec hcap_le_alpha hseedβ hseedβ_mem hβ_lt_initial hβ_open
      hseedβ_local ht_gap <| by
        simpa [u, add_assoc, add_left_comm, add_comm] using ht_bad
  have hτ_short : τ ∈ Set.Ioc (0 : ℝ) (δloc / 2) := by
    -- The first-bad-time endpoint stays inside the same half-radius cap as the original target.
    refine ⟨hτ.1, ?_⟩
    exact le_trans hτ.2 <| le_trans ht_gap.2 (min_le_right _ _)
  have hτ_lt_delta : τ < δloc := by
    -- The half-radius bound is the only arithmetic needed to invoke strict endpoint slack.
    linarith [hτ_short.2, hδloc_pos]
  have hseedβ_localτ :
      ∃ η > 0, ∀ q ∈ Set.Ioc (0 : ℝ) (min τ η),
        A k + ((seedAbs + β) + q) • u ∈ initialSublevelSet f A.x0 := by
    rcases hseedβ_local with ⟨η, hη_pos, hη_extend⟩
    refine ⟨η, hη_pos, ?_⟩
    intro q hq
    have hq_shift :
        q ∈ Set.Ioc (0 : ℝ) (min (gap - β) η) := by
      refine ⟨hq.1, le_min ?_ ?_⟩
      · have ht_gap_le : t - β ≤ gap - β := le_trans ht_gap.2 (min_le_left _ _)
        exact le_trans (le_trans hq.2 (min_le_left _ _)) (le_trans hτ.2 ht_gap_le)
      · exact le_trans hq.2 (min_le_right _ _)
    -- Restrict the shifted local neighborhood from the original target cap down to the midpoint
    -- endpoint `τ`.
    exact hη_extend q hq_shift
  have hτ_mem :
      A k + ((seedAbs + β) + τ) • u ∈ initialSublevelSet f A.x0 := by
    -- Route correction: the owner cycle is cut here by isolating the primitive midpoint bridge.
    simpa [u] using
      shiftedMidpointPackageBridgesTau
        A μ αbar ε hε hRule h_hasGradient h_gradUniform hμ h_angle hgrad_ne hεpos
        hαbar_spec
        hkε hδloc_pos hδloc_spec hcap_le_alpha hseedβ hseedβ_mem hβ_lt_initial
        (by simpa using ht) hτ
        hleft hβmid hβmid_prefix hβmid_lt_initial hηmid_pos hηmid_extend
  have hτ_prefix :
      ∀ q ∈ Set.Icc (0 : ℝ) τ,
        A k + ((seedAbs + β) + q) • u ∈ initialSublevelSet f A.x0 := by
    intro q hq
    rcases eq_or_lt_of_le hq.2 with hq_eq | hq_lt
    · -- The missing midpoint bridge closes the endpoint itself.
      simpa [hq_eq] using hτ_mem
    · -- Every strict-left point still comes from the first-bad-time prefix.
      exact hleft q hq hq_lt
  have hτ_lt_initial :
      f (A k + ((seedAbs + β) + τ) • u) < f A.x0 := by
    -- Once the endpoint is back in the sublevel set, the original strict-good seed transfers
    -- strict slack all the way to `τ`.
    simpa [u] using
      shiftedGoodPrefixEndpoint_strictSlack_lt_initial
        A μ αbar ε δloc hε hRule h_hasGradient hμ h_angle hgrad_ne hεpos hαbar_spec
        hkε hδloc_spec hseedβ hseedβ_mem hβ_lt_initial ⟨hτ.1, hτ_lt_delta⟩ hτ_prefix
  exact hτ_not_lt_initial hτ_lt_initial

end Theorem254Support

/-- Helper for Chapter02 Theorem 2.5.4: a strict-good absolute seed together with one
right-neighborhood witness should already bridge any fixed target inside the half-radius cap. This
is the non-circular owner shared by the primitive local cap bridge and the later shifted theorem. -/
lemma strictGoodSeedBridgesFullShortCap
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
    (hγ_lt_a : γ < a)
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
    -- Convert the absolute right-neighborhood into the local seeded coordinates used by the
    -- first-bad-time package extractor.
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
  have hβmid_pos : 0 < βmid := by
    -- The midpoint extracted from the first-bad-time package lies strictly to the right of `τ / 2`.
    have hτ_half_lt_βmid : τ / 2 < βmid := lt_of_le_of_lt (le_max_left _ _) hβmid.1
    linarith [hτ.1]
  have hβmid_open : βmid ∈ Set.Ioo (0 : ℝ) (s - γ) := by
    refine ⟨hβmid_pos, ?_⟩
    exact lt_of_lt_of_le hβmid.2 hτ.2
  have hτ_target :
      τ ∈ Set.Ioc βmid (min (s - γ) (βmid + δloc / 2)) := by
    refine ⟨hβmid.2, le_min hτ.2 ?_⟩
    have hτ_minus_lt_beta : τ - δloc / 2 < βmid := lt_of_le_of_lt (le_max_right _ _) hβmid.1
    linarith
  have hτ_mem :
      A k + (γ + τ) • u ∈ initialSublevelSet f A.x0 := by
    -- Consume the canonical half-radius bridge at the extracted midpoint.
    simpa [u, add_assoc, add_left_comm, add_comm] using
      Theorem254Support.strictGoodSeedLocalHalfRadiusBridgeCore
        A μ αbar ε hε hRule h_hasGradient h_gradUniform hμ h_angle hgrad_ne hεpos
        hαbar_spec hkε hδloc_pos hδloc_spec hγ
        (by
          have hrewrite : γ + (s - γ) = s := by ring
          rw [hrewrite]
          exact hs_le_alpha)
        hy hγ_lt_initial hβmid_open hβmid_prefix hβmid_lt_initial
        ⟨ηmid, hηmid_pos, hηmid_extend⟩ τ hτ_target
  have hτ_prefix :
      ∀ t ∈ Set.Icc (0 : ℝ) τ,
        A k + (γ + t) • u ∈ initialSublevelSet f A.x0 := by
    intro t ht
    rcases eq_or_lt_of_le ht.2 with h_eq | h_lt
    · -- The midpoint bridge closes the endpoint case itself.
      simpa [h_eq] using hτ_mem
    · -- Every strict-left point still comes from the first-bad-time prefix.
      exact hleft t ht h_lt
  have hτ_lt_delta : τ < δloc := by
    -- The extracted first-bad-time endpoint stays inside the original half-radius window.
    linarith [hτ.2, hgap.2]
  have hτ_lt_initial :
      f (A k + (γ + τ) • u) < f A.x0 := by
    -- Once the first-bad-time endpoint is back inside the sublevel set, strict slack propagates
    -- from the original strict-good seed all the way to `τ`.
    simpa [u] using
      shiftedGoodPrefixEndpoint_strictSlack_lt_initial
        A μ αbar ε δloc hε hRule h_hasGradient hμ h_angle hgrad_ne hεpos hαbar_spec
        hkε hδloc_spec hγ hy hγ_lt_initial ⟨hτ.1, hτ_lt_delta⟩ hτ_prefix
  exact hτ_not_lt_initial hτ_lt_initial

end Theorem254
