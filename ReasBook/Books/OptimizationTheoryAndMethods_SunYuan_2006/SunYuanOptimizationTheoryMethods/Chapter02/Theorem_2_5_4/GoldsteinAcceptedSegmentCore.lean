/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter02.Theorem_2_5_4.GoldsteinAcceptedEndpointCore

open Filter Convex

section Theorem254

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {f : E → ℝ}
variable {g : E → E}

/-- Helper for Chapter02 Theorem 2.5.4: every strict-left scalar below the accepted-prefix
supremum is already covered by one earlier verified good prefix. -/
lemma goldsteinAcceptedSegmentLeftPrefix_memBeforeSupLite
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

/-- Helper for Chapter02 Theorem 2.5.4: once the accepted good-prefix supremum reaches the strict
suffix interval, the supremum endpoint already lies in the initial sublevel set. -/
lemma goldsteinAcceptedSegmentSup_memLite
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
  -- Route correction: keep the accepted-segment proof thin and delegate the endpoint-membership
  -- step to the canonical accepted-prefix supremum owner.
  exact
    goldsteinAcceptedPrefixSup_mem
      A μ αbar ε hε hRule h_hasGradient h_gradUniform hμ h_angle hgrad_ne hεpos
      hαbar_spec hkε Good hS_nonempty hS_bdd hτ_eq hτ_pos hτ_le hGood_bounds
      hGood_prefix hmkGood ha hsuffix_mem hβ_le

/-- Helper for Chapter02 Theorem 2.5.4: once the accepted-prefix supremum endpoint is known to
stay in the initial sublevel set, the canonical endpoint-closure theorem forces `τ = β`. -/
lemma goldsteinAcceptedSegmentSup_eq_endpointLite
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
  -- Route correction: once the supremum endpoint is good, reuse the canonical endpoint
  -- identification theorem instead of replaying the derivative-extension contradiction inline.
  exact
    goldsteinAcceptedPrefixSup_eq_endpoint
      A μ αbar ε hε hRule h_hasGradient hμ h_angle hgrad_ne hαbar_pos hαbar_spec
      hkε Good hS_bdd hτ_eq hmkGood hk_mem hτ_mem hτ_pos hτ_le hβ_le hleft

/-- Helper for Chapter02 Theorem 2.5.4: once an accepted Goldstein step is small enough to stay
inside the fixed uniform-continuity radius, the whole normalized accepted segment should stay in
the initial sublevel set. -/
lemma goldsteinAcceptedSegment_memInitialSublevelSet_of_leRadiusLite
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
      goldsteinAcceptedSegmentLeftPrefix_memBeforeSupLite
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
    -- Route correction: split the old monolithic proof into a canonical endpoint-membership
    -- owner and a separate endpoint-identification owner.
    simpa [ray] using
      goldsteinAcceptedSegmentSup_memLite
        A μ αbar ε hε hRule h_hasGradient h_gradUniform hμ h_angle hgrad_ne hεpos
        hαbar_spec hkε Good hS_nonempty hS_bdd hτ_csSup hτ_pos hτ_le hGood_bounds
        hGood_prefix_mem hmkGood ha (by
          intro s hs
          simpa [ray] using hsuffix_mem s hs) hβ_le
  have hτ_eq : τ = β := by
    exact
      goldsteinAcceptedSegmentSup_eq_endpointLite
        A μ αbar ε hε hRule h_hasGradient hμ h_angle hgrad_ne hαbar_pos hαbar_spec
        hkε Good hS_bdd hτ_csSup hmkGood (hmem k) (by simpa [ray] using hτ_mem)
        hτ_pos hτ_le hβ_le hleft_mem
  intro s hs
  rcases eq_or_lt_of_le hs.2 with hs_eq | hs_lt
  · -- The accepted endpoint itself is the `sSup` endpoint after proving `τ = β`.
    simpa [ray, hτ_eq, hs_eq] using hτ_mem
  · -- Every strict interior point lies in an earlier good prefix below the final supremum.
    exact hleft_mem s (by simpa [hτ_eq] using hs) (by simpa [hτ_eq] using hs_lt)

/-- Helper for Chapter02 Theorem 2.5.4: along the extracted subsequence of accepted Goldstein
steps, smallness of the normalized step length eventually puts the whole accepted segment inside
the initial sublevel set. -/
lemma goldsteinEventuallyAcceptedSegment_memInitialSublevelSetLite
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
  have hβ_nonneg : 0 ≤ A.α (φ n) * ‖A.d (φ n)‖ := by
    exact mul_nonneg hα_pos.le (norm_nonneg _)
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
  -- Apply the single-step accepted-segment closure lemma once the extracted step length lies
  -- inside the fixed uniform-continuity radius.
  exact goldsteinAcceptedSegment_memInitialSublevelSet_of_leRadiusLite
    A μ ρ αbar ε hε hρ hRule hstep h_hasGradient h_gradUniform hμ h_angle hgrad_ne hεpos
    hαbar_pos hαbar_spec
    (hφfreq n) hβ_pos hβ_le (hstep_segment n) s hs

end Theorem254
