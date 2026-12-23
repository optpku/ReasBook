/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Mathlib.Order.Filter.AtTopBot.Basic
import SunYuanOptimizationTheoryMethods.Chapter02.Theorem_2_5_4.SeededBadTimeCore
import SunYuanOptimizationTheoryMethods.Chapter02.Theorem_2_5_4.FirstBadTimeCore

open Filter Convex

section Theorem254

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {f : E → ℝ}
variable {g : E → E}

namespace Theorem254Support

/-- Helper for Theorem 2 5 4: an original-ray fixed-endpoint bad package already determines the
midpoint data extracted by `seededPrefixFirstBadTimeData`. -/
lemma firstBadTimeMidpointDataBridgeCore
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
    -- Normalize the extracted first-bad-time package back to the original fixed endpoint.
    rw [hτ'_eq, ← hτ_eq]
  -- Keep only the midpoint witness data needed by later endpoint-reconstruction owners.
  subst hτ'_eq_tau
  exact ⟨βmid, ηmid, hβmid, hβmid_prefix, hβmid_lt_initial, hηmid_pos, hηmid_extend⟩

/-- Helper for Theorem 2 5 4: the recovered midpoint data repackage to one reseeded strict-good
local-cap datum at the midpoint seed `seedAbs + βmid`. -/
lemma midpointSeedReseededCoreData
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
    · -- The midpoint lies strictly to the right of `τ / 2`, so it is positive.
      have hτ_half_lt_βmid : τ / 2 < βmid := lt_of_le_of_lt (le_max_left _ _) hβmid.1
      linarith [hτ_half_lt_βmid, hβmid.2]
    · exact hβmid.2
  have hτ_target : τ ∈ Set.Ioc βmid (min τ (βmid + δloc / 2)) := by
    refine ⟨hβmid.2, le_min le_rfl ?_⟩
    -- The midpoint sits to the right of `τ - δloc / 2`, so the fixed target `τ` remains inside
    -- the reseeded local half-cap.
    have hτ_minus_lt_beta : τ - δloc / 2 < βmid :=
      lt_of_le_of_lt (le_max_right _ _) hβmid.1
    linarith
  -- Repackage the midpoint data directly at the stable `shiftedStrictGoodSeedTargetData`
  -- surface so later owners can work from the reseeded local ray.
  exact shiftedStrictGoodSeedTargetData
    (A := A) (k := k) (αbar := αbar) (seedAbs := seedAbs) (gap := τ) (β := βmid)
    (t := τ) (δloc := δloc) hseedAbs hτ_endpoint_le_alpha hβmid_open hβmid_prefix
    (by
      refine ⟨ηmid, hηmid_pos, ?_⟩
      intro q hq
      exact hηmid_extend q hq)
    hτ_target

/-- Helper for Theorem 2 5 4: the midpoint right-neighborhood transports to the local ray
reseeded at `seed₃ + βmid`. -/
lemma midpointSuffixLocalSeedCore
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

/-- Helper for Theorem 2 5 4: one midpoint witness on the original ray should already force the
fixed endpoint `seedAbs + τ` back into the initial sublevel set on the acyclic support surface. -/
lemma midpointEndpointMemOfMidpointDataCore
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
  -- Route correction: reuse the completed first-bad-time midpoint owner so this support file
  -- exposes the same endpoint-reconstruction surface without reopening the long reseeding proof.
  exact _root_.midpointEndpointMemOfMidpointData
    A μ αbar ε hε hRule h_hasGradient h_gradUniform hμ h_angle hgrad_ne hεpos
    hαbar_spec hkε hδloc_pos hδloc_spec hseedAbs hτ_endpoint_le_alpha hseed_mem
    hseed_lt_initial hτ_short hleft hβmid hβmid_prefix hβmid_lt_initial hηmid_pos
    hηmid_extend

/-- Helper for Theorem 2 5 4: the original first-bad-time package should rebuild endpoint
membership on the outer ray through the earlier acyclic midpoint endpoint owner. -/
lemma firstBadTimeEndpointMemAcyclicCore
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
    firstBadTimeMidpointDataBridgeCore
      A μ αbar ε hε hRule h_hasGradient hμ h_angle hgrad_ne hεpos hαbar_spec
      hkε hδloc_pos hδloc_spec hseedAbs hτ_endpoint_le_alpha hseed_mem hseed_lt_initial
      hτ_short hτ_eq hpkgτ
  -- Reuse the extracted midpoint data and keep the unresolved work isolated to the earlier
  -- midpoint endpoint reconstruction theorem above.
  exact midpointEndpointMemOfMidpointDataCore
    A μ αbar ε hε hRule h_hasGradient h_gradUniform hμ h_angle hgrad_ne hεpos
    hαbar_spec hkε hδloc_pos hδloc_spec hseedAbs hτ_endpoint_le_alpha hseed_mem
    hseed_lt_initial hτ_short hleft hβmid hβmid_prefix hβmid_lt_initial hηmid_pos
    hηmid_extend

end Theorem254Support
end Theorem254
