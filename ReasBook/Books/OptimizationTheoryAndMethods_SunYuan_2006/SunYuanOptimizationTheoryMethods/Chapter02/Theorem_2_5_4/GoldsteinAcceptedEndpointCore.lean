/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter02.Theorem_2_5_4.GoldsteinAcceptedSupCore

open Filter Convex

section Theorem254

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {f : E → ℝ}
variable {g : E → E}

/-- Helper for Chapter02 Theorem 2.5.4: once the good-prefix supremum endpoint is inside the
initial sublevel set, the derivative-extension argument forces that endpoint to equal the full
accepted step length `β`. -/
lemma goldsteinAcceptedPrefixSup_eq_endpoint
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

end Theorem254
