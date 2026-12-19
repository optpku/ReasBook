/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter02.Theorem_2_5_4.ShiftedMidpointBridgeCore

open Filter Convex

section Theorem254

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {f : E → ℝ}
variable {g : E → E}
namespace Theorem254Bridge

/-- Helper for Chapter02 Theorem 2.5.4: an acyclic owner should bridge the remaining half-radius
cap from one strict-good interior point `β` and its midpoint package data, without importing the
later rescue surface. -/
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
      Theorem254Support.shiftedMidpointPackageBridgesTau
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

end Theorem254Bridge

/-- Helper for Chapter02 Theorem 2.5.4: convert a local seeded right-neighborhood at `seedAbs`
into the absolute right-neighborhood expected by the canonical fixed-target bridge owner. -/
private lemma seededLocalNeighborhoodToAbsolute
    (A : InexactLineSearchMethod f g)
    {k : ℕ}
    {seedAbs gap η αbar : ℝ}
    (_hgap_pos : 0 < gap)
    (_hcap_le_alpha : seedAbs + gap ≤ αbar)
    (hseed_local :
      ∀ q ∈ Set.Ioc (0 : ℝ) (min gap η),
        A k + (seedAbs + q) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0) :
    ∀ s' ∈ Set.Ioc seedAbs (min (seedAbs + gap) (seedAbs + η)),
      A k + s' • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0 := by
  intro s' hs'
  have hs'_le_gap : s' ≤ seedAbs + gap := by
    exact le_trans hs'.2 (min_le_left _ _)
  have hs'_le_eta : s' ≤ seedAbs + η := by
    exact le_trans hs'.2 (min_le_right _ _)
  have hq_mem : s' - seedAbs ∈ Set.Ioc (0 : ℝ) (min gap η) := by
    refine ⟨?_, le_min ?_ ?_⟩
    · linarith [hs'.1]
    · linarith
    · linarith
  -- Rewrite the absolute target back to the local seeded coordinate.
  simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using
    hseed_local (s' - seedAbs) hq_mem

/-- Helper for Chapter02 Theorem 2.5.4: the shifted strict-good seed `seedAbs + β` still stays
inside the admissible absolute interval `[0, αbar]`. -/
private lemma seedPlusBeta_mem_Icc
    {seedAbs β gap αbar : ℝ}
    (hseedAbs : seedAbs ∈ Set.Icc (0 : ℝ) αbar)
    (hβ_open : β ∈ Set.Ioo (0 : ℝ) gap)
    (hcap_le_alpha : seedAbs + gap ≤ αbar) :
    seedAbs + β ∈ Set.Icc (0 : ℝ) αbar := by
  constructor
  · linarith [hseedAbs.1, hβ_open.1]
  · have hβ_le_gap : β ≤ gap := hβ_open.2.le
    linarith

/-- Helper for Theorem 2 5 4: a strict-good absolute seed together with one right-neighborhood
witness already bridges any fixed target inside the half-radius cap. This keeps `BadSeedCore`
on the acyclic rescue surface while reusing the midpoint half-radius owner. -/
private lemma strictGoodSeedBridgesFullShortCapLocal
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
    -- Convert the original absolute right-neighborhood into the local seeded coordinates.
    exact strictGoodSeedNeighborhoodToLocalSeed
      (A := A) (γ := γ) (a := a) (η := η) (s := s) (δloc := δloc) hη_extend hs q hq
  obtain ⟨τ, βmid, hτ, _, hleft, hτ_not_lt_initial, hβmid, hβmid_prefix,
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
    -- The outer midpoint lies strictly to the right of `τ / 2`.
    have hτ_half_lt_βmid : τ / 2 < βmid := lt_of_le_of_lt (le_max_left _ _) hβmid.1
    linarith [hτ.1]
  have hβmid_open : βmid ∈ Set.Ioo (0 : ℝ) (s - γ) := by
    refine ⟨hβmid_pos, ?_⟩
    exact lt_of_lt_of_le hβmid.2 hτ.2
  have hγβmid : γ + βmid ∈ Set.Icc (0 : ℝ) αbar := by
    constructor
    · exact add_nonneg hγ.1 hβmid_pos.le
    · have hγβmid_le_s : γ + βmid ≤ s := by
        linarith [hβmid.2, hτ.2]
      exact le_trans hγβmid_le_s hs_le_alpha
  have hτ_target :
      τ ∈ Set.Ioc βmid (min (s - γ) (βmid + δloc / 2)) := by
    refine ⟨hβmid.2, le_min hτ.2 ?_⟩
    have hτ_minus_lt_beta : τ - δloc / 2 < βmid := lt_of_le_of_lt (le_max_right _ _) hβmid.1
    linarith
  have hτ_mem :
      A k + (γ + τ) • u ∈ initialSublevelSet f A.x0 := by
    -- Route correction: the midpoint half-radius bridge is the direct acyclic owner here.
    simpa [u, add_assoc, add_left_comm, add_comm] using
      Theorem254Bridge.strictGoodSeedLocalHalfRadiusBridgeCore
        A μ αbar ε hε hRule h_hasGradient h_gradUniform hμ h_angle hgrad_ne hεpos
        hαbar_spec
        hkε hδloc_pos hδloc_spec hγ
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
    · simpa [h_eq] using hτ_mem
    · exact hleft t ht h_lt
  have hτ_lt_delta : τ < δloc := by
    linarith [hτ.2, hgap.2]
  have hτ_lt_initial :
      f (A k + (γ + τ) • u) < f A.x0 := by
    -- Once the outer first-bad-time endpoint is back in the sublevel set, the original strict
    -- seed transfers strict endpoint slack all the way to `τ`.
    simpa [u] using
      shiftedGoodPrefixEndpoint_strictSlack_lt_initial
        A μ αbar ε δloc hε hRule h_hasGradient hμ h_angle hgrad_ne hεpos hαbar_spec
        hkε hδloc_spec hγ hy hγ_lt_initial ⟨hτ.1, hτ_lt_delta⟩ hτ_prefix
  exact hτ_not_lt_initial hτ_lt_initial

/-- Helper for Chapter02 Theorem 2.5.4: a strict-good local seed together with a seeded right
neighborhood should force the whole remaining half-radius cap point back into the initial
sublevel set. This is the primitive local cap-reaching owner. -/
lemma strictSlackLocalSeedCapBridge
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
  rcases hseed_local with ⟨η, hη_pos, hη_local⟩
  have hη_extend :
      ∀ s' ∈ Set.Ioc seedAbs (min (seedAbs + gap) (seedAbs + η)),
        A k + s' • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0 := by
    -- Convert the seeded local neighborhood to the absolute coordinates used upstream.
    exact seededLocalNeighborhoodToAbsolute
      (A := A) (k := k) hgap.1 hcap_le_alpha hη_local
  have hseed_lt_cap : seedAbs < seedAbs + gap := by
    linarith [hgap.1]
  have htarget :
      seedAbs + gap ∈ Set.Ioc seedAbs (min (seedAbs + gap) (seedAbs + δloc / 2)) := by
    refine ⟨hseed_lt_cap, le_min le_rfl ?_⟩
    linarith [hgap.2]
  -- Route correction: reuse the upstream absolute fixed-target bridge instead of the stale
  -- `Theorem254Acyclic` half-radius owner.
  simpa using
    strictGoodSeedBridgesFullShortCapLocal
      A μ αbar ε hε hRule h_hasGradient h_gradUniform hμ h_angle hgrad_ne hεpos
      hαbar_spec hkε hδloc_pos hδloc_spec hseedAbs hseed_mem hseed_lt_initial
      hseed_lt_cap hcap_le_alpha hη_pos hη_extend (s := seedAbs + gap) htarget

/-- Helper for Chapter02 Theorem 2.5.4: once a reseeded local ray already has a strict-good
point `β` together with its verified left prefix and a short right extension, reseed at `β`
and reduce the target point to the primitive local cap-reaching owner. -/
lemma strictGoodSeedLocalHalfRadiusBridge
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
    (_hseed_mem :
      A k + seedAbs • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0)
    (_hseed_lt_initial :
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
  have hseedβ :
      seedAbs + β ∈ Set.Icc (0 : ℝ) αbar := by
    -- The reseeded strict-good point stays within the admissible absolute cap.
    exact seedPlusBeta_mem_Icc hseedAbs hβ_open hcap_le_alpha
  have htarget_gap : t - β ∈ Set.Ioc (0 : ℝ) (δloc / 2) := by
    refine ⟨by linarith [ht.1], ?_⟩
    have ht_le_shift : t ≤ β + δloc / 2 := le_trans ht.2 (min_le_right _ _)
    linarith
  have hseedβ_mem :
      A k + (seedAbs + β) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0 := by
    -- The shifted seed is already part of the verified prefix.
    exact hβ_prefix β ⟨hβ_open.1.le, le_rfl⟩
  have htarget_le_alpha : (seedAbs + β) + (t - β) ≤ αbar := by
    have ht_le_gap : t ≤ gap := le_trans ht.2 (min_le_left _ _)
    linarith [hcap_le_alpha]
  have hseedβ_local :
      ∃ η > 0, ∀ q ∈ Set.Ioc (0 : ℝ) (min (t - β) η),
        A k + ((seedAbs + β) + q) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0 := by
    rcases hβ_extend with ⟨η, hη_pos, hη_extend⟩
    refine ⟨η, hη_pos, ?_⟩
    intro q hq
    have hq_abs : β + q ∈ Set.Ioc β (min gap (β + η)) := by
      refine ⟨by linarith [hq.1], le_min ?_ ?_⟩
      · have hq_le_target : q ≤ t - β := le_trans hq.2 (min_le_left _ _)
        have ht_le_gap : t ≤ gap := le_trans ht.2 (min_le_left _ _)
        linarith
      · have hq_le_eta : q ≤ η := le_trans hq.2 (min_le_right _ _)
        linarith
    -- Rewrite the shifted local coordinate back to the original absolute parameter `β + q`.
    simpa [add_assoc, add_left_comm, add_comm] using hη_extend (β + q) hq_abs
  have htarget_mem :
      A k + ((seedAbs + β) + (t - β)) • ((‖A.d k‖)⁻¹ • A.d k) ∈
        initialSublevelSet f A.x0 := by
    -- Apply the primitive local cap bridge to the shifted strict-good seed `seedAbs + β`.
    exact strictSlackLocalSeedCapBridge
      A μ αbar ε hε hRule h_hasGradient h_gradUniform hμ h_angle hgrad_ne hεpos
      hαbar_spec hkε hδloc_pos hδloc_spec hseedβ htarget_le_alpha hseedβ_mem hβ_lt_initial
      htarget_gap hseedβ_local
  simpa [add_assoc, add_left_comm, add_comm] using htarget_mem

/-- Helper for Chapter02 Theorem 2.5.4: a strict-good shifted seed together with a seeded local
right neighborhood should force the whole remaining half-radius cap point back into the initial
sublevel set. This isolates the last non-circular post-midpoint cap-reaching step. -/
lemma strictSlackLocalSeedReachesCap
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
  -- Route correction: this theorem is now just the public local-cap owner name. The remaining
  -- first-exit work is isolated in `strictSlackLocalSeedCapBridge`.
  exact strictSlackLocalSeedCapBridge
    A μ αbar ε hε hRule h_hasGradient h_gradUniform hμ h_angle hgrad_ne hεpos
    hαbar_spec
    hkε hδloc_pos hδloc_spec hseedAbs hcap_le_alpha hseed_mem hseed_lt_initial hgap
    hseed_local

/-- Helper for Chapter02 Theorem 2.5.4: once the local cap-reaching owner is available, a fixed
bad-endpoint package rebuilds endpoint membership by direct specialization. -/
lemma badSeedPackageEndpointMem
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
    A k + (seed + gap) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0 := by
  rcases badSeedPackageLocalCapData (A := A) (k := k) hendAbs_le_alpha hpkg with
    ⟨hseed, hcap_le_alpha, hseed_mem, hseed_lt_initial, hgap, hseed_local⟩
  rcases hpkg with ⟨_, _, hendpoint, _, _, _, _, _⟩
  -- Route correction: once the midpoint equality branch is isolated separately, this package
  -- theorem is the advertised one-line specialization of the primitive local cap bridge.
  simpa [hendpoint] using
    strictSlackLocalSeedReachesCap
      A μ αbar ε hε hRule h_hasGradient h_gradUniform hμ h_angle hgrad_ne hεpos
      hαbar_spec hkε hδloc_pos hδloc_spec hseed hcap_le_alpha hseed_mem hseed_lt_initial
      hgap hseed_local

/-- Helper for Chapter02 Theorem 2.5.4: once endpoint membership is isolated as its own bridge,
the fixed-endpoint contradiction wrapper is immediate. -/
lemma fixedEndpointBadSeedImpossibleCore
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
    False := by
  -- The contradiction is now just the stored endpoint nonmembership against the rebuilt endpoint
  -- membership.
  exact badSeedPackageFalseOfEndpointMem (A := A) (hpkg := hpkg) <|
    badSeedPackageEndpointMem
      A μ αbar ε hε hRule h_hasGradient h_gradUniform hμ h_angle hgrad_ne hεpos
      hαbar_spec hkε hδloc_pos hδloc_spec hendAbs_le_alpha hpkg

/-- Helper for Chapter02 Theorem 2.5.4: once the primitive local cap owner is available, any
fixed bad-endpoint package contradicts that owner immediately by rebuilding endpoint membership. -/
lemma fixedEndpointBadSeedImpossibleOfCapBridge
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
    False := by
  -- Reuse the already packaged endpoint-membership contradiction instead of rebuilding it.
  exact fixedEndpointBadSeedImpossibleCore
    A μ αbar ε hε hRule h_hasGradient h_gradUniform hμ h_angle hgrad_ne hεpos
    hαbar_spec hkε hδloc_pos hδloc_spec hendAbs_le_alpha hpkg

/-- Helper for Chapter02 Theorem 2.5.4: a genuinely fixed bad endpoint should be impossible. The
current frontier has reduced this theorem to the primitive local cap contradiction already proved
in `fixedEndpointBadSeedImpossibleOfCapBridge`. -/
lemma fixedEndpointBadSeedImpossible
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
    False := by
  -- The fixed-endpoint contradiction is just the canonical endpoint-membership contradiction.
  exact fixedEndpointBadSeedImpossibleCore
    A μ αbar ε hε hRule h_hasGradient h_gradUniform hμ h_angle hgrad_ne hεpos
    hαbar_spec hkε hδloc_pos hδloc_spec hendAbs_le_alpha hpkg

end Theorem254
