/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter02.Theorem_2_5_4.PrefixBridgeCore
import SunYuanOptimizationTheoryMethods.Chapter02.Theorem_2_5_4.FirstBadTimeCore
import SunYuanOptimizationTheoryMethods.Chapter02.Theorem_2_5_4.ObjectiveDropCore

open Filter Convex

section Theorem254

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {f : E → ℝ}
variable {g : E → E}

/-- Helper for Chapter02 Theorem 2.5.4: a strict-left good point on the normalized Goldstein ray
bridges the whole half-radius cap once the remaining obstruction is reduced to the shifted
first-exit contradiction. This lightweight owner is the Goldstein-only bridge needed by the
public wrapper theorem. -/
lemma goldsteinStrictLeftPointBridgesToCapHalfRadiusLite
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
  have hγ_le_a : γ ≤ a := hγ_lt_a.le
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
  have hβmid_pos : 0 < βmid := by
    -- The extracted midpoint lies strictly to the right of `τ / 2`.
    have hτ_half_lt_βmid : τ / 2 < βmid := lt_of_le_of_lt (le_max_left _ _) hβmid.1
    linarith [hτ.1]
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
    -- Route correction: bridge the first-bad-time endpoint directly from the midpoint package,
    -- so this Goldstein wrapper no longer depends on `GoldsteinLocalBridgeCore`.
    simpa [u, add_assoc, add_left_comm, add_comm] using
      midpointEndpointMemOfMidpointData
        A μ αbar ε hε hRule h_hasGradient h_gradUniform hμ h_angle hgrad_ne hεpos
        hαbar_spec hkε hδloc_pos hδloc_spec hγ hτ_endpoint_le_alpha hy
        hγ_lt_initial hτ_short hleft hβmid hβmid_prefix hβmid_lt_initial
        hηmid_pos hηmid_extend_short
  have hτ_prefix :
      ∀ t ∈ Set.Icc (0 : ℝ) τ,
        A k + (γ + t) • u ∈ initialSublevelSet f A.x0 := by
    intro t ht
    rcases eq_or_lt_of_le ht.2 with h_eq | h_lt
    · -- The midpoint endpoint bridge closes the endpoint case itself.
      simpa [h_eq, u, add_assoc, add_left_comm, add_comm] using hτ_mem
    · -- Every strict-left point is still covered by the first-bad-time prefix.
      exact hleft t ht h_lt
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

/-- Helper for Chapter02 Theorem 2.5.4: once the accepted normalized-ray good-prefix `sSup`
reaches a strict-left point below the suffix start `a`, the remaining bridge should force the
prefix to continue up to `a`. -/
lemma goldsteinGoodPrefixSup_reachesCapLite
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
    exact goldsteinStrictLeftPointBridgesToCapHalfRadiusLite
      A μ αbar ε hε hRule h_hasGradient h_gradUniform hμ h_angle hgrad_ne hεpos
      hαbar_spec hkε hδloc_pos hδloc_spec hγ_memαbar hγ_mem hγ_lt_initial hγ_lt_a
      (le_trans ha.2 hβ_le) hη_pos hη_extend <| by
        simpa [b] using hs
  have hb_le_τ : b ≤ τ := by
    rw [hτ_eq]
    exact le_csSup hS_bdd (by simpa using hb_good)
  exact (not_lt_of_ge hb_le_τ hτ_lt_b).elim

/-- Helper for Chapter02 Theorem 2.5.4: once the good-prefix supremum reaches the strict suffix
interval, the endpoint itself already lies in the initial sublevel set. -/
lemma goldsteinAcceptedPrefixSup_mem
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
    exact goldsteinGoodPrefixSup_reachesCapLite
      A μ αbar ε hε hRule h_hasGradient h_gradUniform hμ h_angle hgrad_ne hεpos
      hαbar_spec hkε Good hS_nonempty hS_bdd hτ_eq hGood_bounds hGood_prefix hmkGood
      ha ⟨hτ_pos, hτ_le⟩ hβ_le hτ_lt_a
  -- Once `τ` enters the strict suffix interval, suffix membership gives the endpoint directly.
  exact hsuffix_mem τ ⟨ha_le_τ, hτ_le⟩

end Theorem254
