/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter02.Theorem_2_5_4.SeededBadTimeCore

open Filter Convex

section Theorem254

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {f : E → ℝ}
variable {g : E → E}

/-- Helper for Chapter02 Theorem 2.5.4: a strict-good suffix base together with one local
right-neighborhood witness already determines the first-bad-time package on that suffix. This
owner stays upstream because it depends only on `SeededBadTimeCore` APIs. -/
lemma strictGoodSuffixFirstBadPackageCore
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
    ∃ τ ∈ Set.Ioc (0 : ℝ) gap,
      τ = sSup {β : ℝ | β ∈ Set.Icc (0 : ℝ) gap ∧
        ∀ t ∈ Set.Icc (0 : ℝ) β,
          A k + (seedAbs + t) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0} ∧
      (∀ t ∈ Set.Icc (0 : ℝ) τ, t < τ →
        A k + (seedAbs + t) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0) ∧
      ¬ f (A k + (seedAbs + τ) • ((‖A.d k‖)⁻¹ • A.d k)) < f A.x0 ∧
      badSeedPackage (k := k) A αbar δloc (seedAbs + τ) seedAbs τ := by
  obtain ⟨τ, βmid, hτ, hτ_eq, hleft, hτ_not_lt_initial, hβmid, hβmid_prefix,
      hβmid_lt_initial, ηmid, hηmid_pos, hηmid_extend⟩ :=
    seededPrefixFirstBadTimeData
      A μ αbar ε hε hRule h_hasGradient hμ h_angle hgrad_ne hεpos hαbar_spec
      hkε hδloc_pos hδloc_spec hseedAbs hcap_le_alpha hseed_mem hseed_lt_initial hgap
      hseed_local hgap_bad
  have hτ_open : τ ∈ Set.Ioo (0 : ℝ) δloc := by
    -- The first bad suffix endpoint remains inside the ambient short-radius window.
    refine ⟨hτ.1, ?_⟩
    linarith [hτ.2, hgap.2, hδloc_pos]
  have hseed_zero : seedAbs + (0 : ℝ) ∈ Set.Icc (0 : ℝ) αbar := by
    -- Rewriting the seed at local time `0` matches the original strict-good suffix base.
    simpa using hseedAbs
  have hseed_zero_mem :
      A k + (seedAbs + (0 : ℝ)) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0 := by
    -- The same rewrite identifies the packaged base membership.
    simpa using hseed_mem
  have hseed_zero_lt_initial :
      f (A k + (seedAbs + (0 : ℝ)) • ((‖A.d k‖)⁻¹ • A.d k)) < f A.x0 := by
    -- The packaged base strict slack is unchanged at local time `0`.
    simpa using hseed_lt_initial
  have hτ_nonmem_zero :
      A k + ((seedAbs + (0 : ℝ)) + τ) • ((‖A.d k‖)⁻¹ • A.d k) ∉
        initialSublevelSet f A.x0 := by
    -- Endpoint membership would upgrade the first-bad-time obstruction to strict endpoint slack.
    exact midpointEndpointNonmemOfNonStrictSlack
      A μ αbar ε δloc hε hRule h_hasGradient hμ h_angle hgrad_ne hεpos hαbar_spec
      hkε hδloc_spec hseed_zero hseed_zero_mem hseed_zero_lt_initial hτ_open
      (by
        intro q hq hq_lt
        simpa [add_assoc] using hleft q hq hq_lt)
      (by simpa [add_assoc] using hτ_not_lt_initial)
  have hτ_nonmem :
      A k + (seedAbs + τ) • ((‖A.d k‖)⁻¹ • A.d k) ∉ initialSublevelSet f A.x0 := by
    -- Collapse the redundant zero-shift packaging back to the original suffix endpoint.
    simpa [add_assoc] using hτ_nonmem_zero
  refine ⟨τ, hτ, hτ_eq, hleft, hτ_not_lt_initial, ?_⟩
  -- Package the first bad suffix endpoint as the canonical fixed-endpoint bad package.
  simpa [add_assoc] using
    midpointTauBadSeedPackage
      (A := A) (k := k) (seedAbs := seedAbs) (β := 0) (τ := τ)
      (hseedβ := hseed_zero) (hseedβ_mem := hseed_zero_mem)
      (hβ_lt_initial := hseed_zero_lt_initial)
      (hτ_short := by
        refine ⟨hτ.1, ?_⟩
        linarith [hτ.2, hgap.2])
      (hleft := by
        intro q hq hq_lt
        simpa [add_assoc] using hleft q hq hq_lt)
      (hseedβ_local := by
        rcases hseed_local with ⟨η, hη_pos, hη_mem⟩
        refine ⟨η, hη_pos, ?_⟩
        intro q hq
        have hq_gap : q ∈ Set.Ioc (0 : ℝ) (min gap η) := by
          refine ⟨hq.1, le_min ?_ ?_⟩
          · exact le_trans (le_trans hq.2 (min_le_left _ _)) hτ.2
          · exact le_trans hq.2 (min_le_right _ _)
        -- Restrict the original suffix neighborhood down to the shorter first-bad-time cap.
        simpa [add_assoc] using hη_mem q hq_gap)
      hτ_nonmem_zero

/-- Helper for Chapter02 Theorem 2.5.4: package the first-bad suffix endpoint together with the
midpoint witness data returned by `seededPrefixFirstBadTimeData`. This keeps the first-bad-time
geometry and the canonical `badSeedPackage` in one early owner. -/
lemma strictGoodSuffixFirstBadDataCore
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
      (∃ ηmid > 0, ∀ t ∈ Set.Ioc βmid (min gap (βmid + ηmid)),
        A k + (seedAbs + t) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0) ∧
      badSeedPackage (k := k) A αbar δloc (seedAbs + τ) seedAbs τ := by
  obtain ⟨τ, βmid, hτ, hτ_eq, hleft, hτ_not_lt_initial, hβmid, hβmid_prefix,
      hβmid_lt_initial, ηmid, hηmid_pos, hηmid_extend⟩ :=
    seededPrefixFirstBadTimeData
      A μ αbar ε hε hRule h_hasGradient hμ h_angle hgrad_ne hεpos hαbar_spec
      hkε hδloc_pos hδloc_spec hseedAbs hcap_le_alpha hseed_mem hseed_lt_initial hgap
      hseed_local hgap_bad
  have hτ_open : τ ∈ Set.Ioo (0 : ℝ) δloc := by
    -- The first bad suffix endpoint remains inside the ambient short-radius window.
    refine ⟨hτ.1, ?_⟩
    linarith [hτ.2, hgap.2, hδloc_pos]
  have hseed_zero : seedAbs + (0 : ℝ) ∈ Set.Icc (0 : ℝ) αbar := by
    -- Rewriting the seed at local time `0` matches the original strict-good suffix base.
    simpa using hseedAbs
  have hseed_zero_mem :
      A k + (seedAbs + (0 : ℝ)) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0 := by
    -- The same rewrite identifies the packaged base membership.
    simpa using hseed_mem
  have hseed_zero_lt_initial :
      f (A k + (seedAbs + (0 : ℝ)) • ((‖A.d k‖)⁻¹ • A.d k)) < f A.x0 := by
    -- The packaged base strict slack is unchanged at local time `0`.
    simpa using hseed_lt_initial
  have hτ_nonmem_zero :
      A k + ((seedAbs + (0 : ℝ)) + τ) • ((‖A.d k‖)⁻¹ • A.d k) ∉
        initialSublevelSet f A.x0 := by
    -- Endpoint membership would upgrade the first-bad-time obstruction to strict endpoint slack.
    exact midpointEndpointNonmemOfNonStrictSlack
      A μ αbar ε δloc hε hRule h_hasGradient hμ h_angle hgrad_ne hεpos hαbar_spec
      hkε hδloc_spec hseed_zero hseed_zero_mem hseed_zero_lt_initial hτ_open
      (by
        intro q hq hq_lt
        simpa [add_assoc] using hleft q hq hq_lt)
      (by simpa [add_assoc] using hτ_not_lt_initial)
  have hpkgτ :
      badSeedPackage (k := k) A αbar δloc (seedAbs + τ) seedAbs τ := by
    -- Package the first bad suffix endpoint once so later owners can consume one canonical
    -- `badSeedPackage` instead of rebuilding it from the midpoint data.
    simpa [add_assoc] using
      midpointTauBadSeedPackage
        (A := A) (k := k) (seedAbs := seedAbs) (β := 0) (τ := τ)
        (hseedβ := hseed_zero) (hseedβ_mem := hseed_zero_mem)
        (hβ_lt_initial := hseed_zero_lt_initial)
        (hτ_short := by
          refine ⟨hτ.1, ?_⟩
          linarith [hτ.2, hgap.2])
        (hleft := by
          intro q hq hq_lt
          simpa [add_assoc] using hleft q hq hq_lt)
        (hseedβ_local := by
          rcases hseed_local with ⟨η, hη_pos, hη_mem⟩
          refine ⟨η, hη_pos, ?_⟩
          intro q hq
          have hq_gap : q ∈ Set.Ioc (0 : ℝ) (min gap η) := by
            refine ⟨hq.1, le_min ?_ ?_⟩
            · exact le_trans (le_trans hq.2 (min_le_left _ _)) hτ.2
            · exact le_trans hq.2 (min_le_right _ _)
          -- Restrict the original suffix neighborhood down to the shorter first-bad-time cap.
          simpa [add_assoc] using hη_mem q hq_gap)
        hτ_nonmem_zero
  -- Keep the midpoint witness data and the packaged endpoint obstruction in one upstream owner.
  exact ⟨τ, βmid, hτ, hτ_eq, hleft, hτ_not_lt_initial, hβmid, hβmid_prefix,
    hβmid_lt_initial, ⟨ηmid, hηmid_pos, hηmid_extend⟩, hpkgτ⟩

end Theorem254
