/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter02.Theorem_2_5_4.GoldsteinLocalBridgeCore
import SunYuanOptimizationTheoryMethods.Chapter02.Theorem_2_5_4.GoldsteinConvergenceLite

open Filter Convex

namespace GoldsteinLocal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {f : E → ℝ}
variable {g : E → E}

lemma postMidpointEndpointMem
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
    {seedAbs gap δloc τ βmid ηmid : ℝ}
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
    (hτ : τ ∈ Set.Ioc (0 : ℝ) gap)
    (hleft :
      ∀ t ∈ Set.Icc (0 : ℝ) τ, t < τ →
        A k + (seedAbs + t) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0)
    (hβmid : βmid ∈ Set.Ioo (max (τ / 2) (τ - δloc / 2)) τ)
    (hβmid_prefix :
      ∀ t ∈ Set.Icc (0 : ℝ) βmid,
        A k + (seedAbs + t) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0)
    (hβmid_lt_initial :
      f (A k + (seedAbs + βmid) • ((‖A.d k‖)⁻¹ • A.d k)) < f A.x0)
    (hηmid_pos : 0 < ηmid)
    (hηmid_extend :
      ∀ t ∈ Set.Ioc βmid (min gap (βmid + ηmid)),
        A k + (seedAbs + t) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0) :
    A k + (seedAbs + τ) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0 := by
  have hβmid_open : βmid ∈ Set.Ioo (0 : ℝ) gap := by
    refine ⟨?_, ?_⟩
    · have hτ_half_lt_βmid : τ / 2 < βmid := lt_of_le_of_lt (le_max_left _ _) hβmid.1
      linarith [hτ.1]
    · exact lt_of_lt_of_le hβmid.2 hτ.2
  have hτ_target : τ ∈ Set.Ioc βmid (min gap (βmid + δloc / 2)) := by
    refine ⟨hβmid.2, le_min hτ.2 ?_⟩
    have hτ_lt_shift : τ < βmid + δloc / 2 := by
      linarith [lt_of_le_of_lt (le_max_right _ _) hβmid.1]
    exact hτ_lt_shift.le
  -- This exported wrapper is the endpoint specialization of the earlier half-radius bridge.
  exact strictGoodSeedLocalHalfRadiusBridgeCore
    A μ αbar ε hε hRule h_hasGradient h_gradUniform hμ h_angle hgrad_ne hεpos
    hαbar_spec
    hkε hδloc_pos hδloc_spec hseedAbs hcap_le_alpha hseed_mem hseed_lt_initial hβmid_open
    hβmid_prefix hβmid_lt_initial ⟨ηmid, hηmid_pos, hηmid_extend⟩ τ hτ_target

/-- Helper for Chapter02 Theorem 2.5.4: a concrete strict-good shifted seed `β` should bridge
every fixed target in the half-radius cap `(β, min (s - γ) (β + δloc / 2)]`. This is the single
remaining owner of the post-midpoint contradiction after deleting the obsolete duplicate chain. -/
lemma shiftedConcretePointBridgesTargetHalfRadius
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
    {γ δloc s β : ℝ}
    (hδloc_pos : 0 < δloc)
    (hδloc_spec :
      ∀ ⦃y z : E⦄,
        y ∈ initialSublevelSet f A.x0 →
        z ∈ initialSublevelSet f A.x0 →
        dist y z ≤ δloc →
        ‖g y - g z‖ ≤ (ε * Real.sin μ) / 4)
    (hs_le_alpha : s ≤ αbar)
    (hγβ : γ + β ∈ Set.Icc (0 : ℝ) αbar)
    (hβ : β ∈ Set.Ioo (0 : ℝ) (s - γ))
    (hβ_prefix :
      ∀ t ∈ Set.Icc (0 : ℝ) β,
        A k + (γ + t) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0)
    (hβ_lt_initial :
      f (A k + (γ + β) • ((‖A.d k‖)⁻¹ • A.d k)) < f A.x0)
    (hβ_extend :
      ∃ η > 0, ∀ t ∈ Set.Ioc β (min (s - γ) (β + η)),
        A k + (γ + t) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0) :
    ∀ t ∈ Set.Ioc β (min (s - γ) (β + δloc / 2)),
      A k + (γ + t) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0 := by
  intro t ht
  -- This companion now forwards directly to the fixed-target owner.
  exact shiftedConcretePointTargetMem
    A μ αbar ε hε hRule h_hasGradient h_gradUniform hμ h_angle hgrad_ne hεpos
    hαbar_spec
    hkε hδloc_pos hδloc_spec hs_le_alpha hγβ hβ hβ_prefix hβ_lt_initial hβ_extend ht

/-- Helper for Chapter02 Theorem 2.5.4: once a concrete strict-left shifted point `β` is known
good, already lies strictly below the initial objective level, and has a short seeded right
extension, the remaining local first-exit argument should propagate the shifted prefix across the
whole half-radius cap `(β, min (s - γ) (β + δloc / 2)]`. -/
lemma strictGoodSeedBridgesToCapHalfRadius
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
  -- Route correction: this later public owner now delegates to the earlier fixed-target bridge.
  exact strictGoodSeedBridgesFullShortCap
    A μ αbar ε hε hRule h_hasGradient h_gradUniform hμ h_angle hgrad_ne hεpos
    hαbar_spec
    hkε hδloc_pos hδloc_spec hγ hy hγ_lt_initial hγ_lt_a ha_le hη_pos hη_extend hs

/-- Helper for Chapter02 Theorem 2.5.4: once a concrete strict-left shifted point `β` is known
good, already lies strictly below the initial objective level, and has a short seeded right
extension, the remaining local first-exit argument should propagate the shifted prefix across the
whole half-radius cap `(β, min (s - γ) (β + δloc / 2)]`. -/
lemma shiftedConcretePointBridgeToHalfRadius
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
    (hαbar_spec :
      ∀ ⦃y z : E⦄,
        y ∈ initialSublevelSet f A.x0 →
        z ∈ initialSublevelSet f A.x0 →
        dist y z ≤ αbar →
        ‖g y - g z‖ ≤ (ε * Real.sin μ) / 2)
    {k : ℕ}
    (hkε : ε ≤ ‖g (A k)‖)
    (hεpos : 0 < ε)
    {γ δloc s β : ℝ}
    (hδloc_pos : 0 < δloc)
    (hδloc_spec :
      ∀ ⦃y z : E⦄,
        y ∈ initialSublevelSet f A.x0 →
        z ∈ initialSublevelSet f A.x0 →
        dist y z ≤ δloc →
        ‖g y - g z‖ ≤ (ε * Real.sin μ) / 4)
    (hs_le_alpha : s ≤ αbar)
    (hγ : γ ∈ Set.Icc (0 : ℝ) αbar)
    (hy : A k + γ • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0)
    (hβ : β ∈ Set.Ioo (0 : ℝ) (s - γ))
    (hγβ : γ + β ∈ Set.Icc (0 : ℝ) αbar)
    (hβ_prefix :
      ∀ t ∈ Set.Icc (0 : ℝ) β,
        A k + (γ + t) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0)
    (hβ_lt_initial :
      f (A k + (γ + β) • ((‖A.d k‖)⁻¹ • A.d k)) < f A.x0)
    (hβ_extend :
      ∃ η > 0, ∀ t ∈ Set.Ioc β (min (s - γ) (β + η)),
        A k + (γ + t) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0) :
    ∀ t ∈ Set.Ioc β (min (s - γ) (β + δloc / 2)),
      A k + (γ + t) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0 := by
  -- This companion now forwards directly to the concrete owner theorem.
  exact shiftedConcretePointBridgesTargetHalfRadius
    A μ αbar ε hε hRule h_hasGradient h_gradUniform hμ h_angle hgrad_ne hεpos
    hαbar_spec
    hkε hδloc_pos hδloc_spec hs_le_alpha hγβ hβ hβ_prefix hβ_lt_initial hβ_extend

/-- Helper for Chapter02 Theorem 2.5.4: a strict-left good point on the normalized Goldstein ray
bridges the whole half-radius cap once the remaining obstruction is reduced to the shifted
first-exit contradiction. -/
lemma goldsteinStrictLeftPointBridgesToCapHalfRadius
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
  -- The legacy public name now forwards to the lightweight accepted-segment owner.
  exact goldsteinStrictLeftPointBridgesToCapHalfRadiusLite
    A μ αbar ε hε hRule h_hasGradient h_gradUniform hμ h_angle hgrad_ne hεpos
    hαbar_spec hkε hδloc_pos hδloc_spec hγ hy hγ_lt_initial hγ_lt_a ha_le
    hη_pos hη_extend hs

/-- Helper for Chapter02 Theorem 2.5.4: once the accepted normalized-ray good-prefix `sSup`
reaches a strict-left point below the suffix start `a`, the remaining bridge should force the
prefix to continue up to `a`. -/
lemma goldsteinGoodPrefixSup_reachesCap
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
  -- The legacy public name now forwards to the lightweight accepted-segment owner.
  exact goldsteinGoodPrefixSup_reachesCapLite
    A μ αbar ε hε hRule h_hasGradient h_gradUniform hμ h_angle hgrad_ne hεpos
    hαbar_spec hkε Good hS_nonempty hS_bdd hτ_eq hGood_bounds hGood_prefix hmkGood
    ha hτ hβ_le hτ_lt_a

/-- Helper for Chapter02 Theorem 2.5.4: once an accepted Goldstein step is small enough to stay
inside the fixed uniform-continuity radius, the whole normalized accepted segment should stay in
the initial sublevel set. -/
lemma goldsteinAcceptedSegment_memInitialSublevelSet_of_leRadius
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
  -- The legacy accepted-segment closure theorem now forwards to the lite owner.
  exact goldsteinAcceptedSegment_memInitialSublevelSet_of_leRadiusLite
    A μ ρ αbar ε hε hρ hRule hstep h_hasGradient h_gradUniform hμ h_angle hgrad_ne
    hεpos hαbar_pos hαbar_spec hkε hβ_pos hβ_le hstep_segment

/-- Helper for Chapter02 Theorem 2.5.4: along the extracted subsequence of accepted Goldstein
steps, smallness of the normalized step length eventually puts the whole accepted segment inside
the initial sublevel set. -/
lemma goldsteinEventuallyAcceptedSegment_memInitialSublevelSet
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
  -- The legacy eventual-segment theorem now forwards to the lite accepted-segment owner.
  exact goldsteinEventuallyAcceptedSegment_memInitialSublevelSetLite
    A μ ρ ε hε hρ hstep h_hasGradient h_gradUniform hμ h_angle hgrad_ne hεpos
    hβ_tendsto hφfreq hstep_segment

/-- Helper for Chapter02 Theorem 2.5.4: the Goldstein contradiction only needs a
varying-base secant approximation along accepted normalized steps tending to `0`.
This is the source-faithful bridge that replaces the stronger accepted-segment-closure route. -/
lemma acceptedNormalizedSecantApprox_eventually
    (A : InexactLineSearchMethod f g)
    (h_hasGradient :
      ∀ y ∈ initialSublevelSet f A.x0, HasGradientVectorAt f (g y) y)
    (h_gradUniform : UniformContinuousOn g (initialSublevelSet f A.x0))
    (hmem : ∀ k : ℕ, A k ∈ initialSublevelSet f A.x0)
    (β : ℕ → ℝ)
    (u : ℕ → E)
    {φ : ℕ → ℕ}
    (hβ_tendsto : Tendsto β atTop (nhds (0 : ℝ)))
    (hβ_pos : ∀ n : ℕ, 0 < β n)
    (hu_norm : ∀ n : ℕ, ‖u n‖ = 1)
    (hsegment_eventually :
      ∃ N0, ∀ n ≥ N0, ∀ s ∈ Set.Icc (0 : ℝ) (β n),
        A (φ n) + s • u n ∈ initialSublevelSet f A.x0)
    (hstep_segment : ∀ n : ℕ, A (φ n + 1) = A (φ n) + β n • u n) :
    ∀ ε' > 0, ∃ N, ∀ n ≥ N,
      |((f (A (φ n + 1)) - f (A (φ n))) / β n) -
          inner ℝ (g (A (φ n))) (u n)| < ε' := by
  -- The legacy secant approximation theorem now forwards to the canonical secant owner.
  exact acceptedNormalizedSecantApprox_eventuallyLite
    A h_hasGradient h_gradUniform hmem β u hβ_tendsto hβ_pos hu_norm
    hsegment_eventually hstep_segment

/-- Helper for Chapter02 Theorem 2.5.4: the Goldstein branch should reduce the nonstationary,
bounded-below case to a first-order contradiction on a short normalized ray inside the initial
sublevel set. -/
lemma goldsteinBranch_gradientTendstoZero_of_notAtBot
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
  -- The legacy convergence theorem now forwards to the lite Goldstein owner.
  exact goldsteinBranch_gradientTendstoZero_of_notAtBotLite
    A μ ρ hε hρ hstep h_hasGradient h_gradUniform hμ h_angle hgrad_ne h_not_atBot

end GoldsteinLocal
