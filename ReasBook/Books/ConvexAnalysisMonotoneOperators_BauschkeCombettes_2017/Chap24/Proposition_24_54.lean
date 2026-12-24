/-
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@27b1884b425e21534fa998f6ea571f578671cc34:ReasBook/Books/ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017/README.md (Contributors).
-/

import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap16.Proposition_16_44
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap24.Example_24_34

open scoped InnerProductSpace Pointwise

namespace ERealFunction

noncomputable section

section RealInterval

variable {Ω : Set ℝ} {a b : ℝ}
variable {ψ : ℝ → Set.Ioi (⊥ : EReal)}

/-- If `ψ ∈ Γ₀(ℝ)` is finite at `0`, then adding the support function of a nonempty set
still yields a `Γ₀(ℝ)` function. -/
theorem add_supportFunction_mem_gammaZero_of_zero_mem_effectiveDomain
    (hψ : ψ ∈ Γ₀(ℝ))
    (hne : Ω.Nonempty)
    (hzero : 0 ∈ effectiveDomain ψ) :
    ψ + properIoi (σ[Ω]) (isProper_supportFunction_of_nonempty Ω hne) ∈ Γ₀(ℝ) := by
  refine pointwiseAdd_mem_gammaZero ψ
    (properIoi (σ[Ω]) (isProper_supportFunction_of_nonempty Ω hne))
    hψ
    (example_11_2_2_supportFunction_mem_gammaZero Ω hne)
    ?_
  refine ⟨0, hzero, ?_⟩
  refine mem_effectiveDomain_iff.mpr ?_
  simp [supportFunction_zero_eq_zero_of_nonempty Ω hne]

/-- If `ψ ∈ Γ₀(ℝ)` is finite at `0`, then adding the support function of the closed interval
`[a,b]` still yields a `Γ₀(ℝ)` function. -/
theorem add_supportFunction_Icc_mem_gammaZero_of_zero_mem_effectiveDomain
    (hψ : ψ ∈ Γ₀(ℝ))
    (h : a ≤ b)
    (hzero : 0 ∈ effectiveDomain ψ) :
    ψ + properIoi (σ[Set.Icc a b])
        (isProper_supportFunction_of_nonempty (Set.Icc a b) (Set.nonempty_Icc.2 h)) ∈ Γ₀(ℝ) :=
  add_supportFunction_mem_gammaZero_of_zero_mem_effectiveDomain hψ (Set.nonempty_Icc.2 h) hzero

/-- Helper for Proposition 24.54: a vanishing derivative at the interior point `0` makes `0` a
minimizer of `ψ`. -/
private theorem apply_zero_le_of_hasDerivAt_zero
    (hψ : ψ ∈ Γ₀(ℝ))
    (hzero_int : 0 ∈ interior (effectiveDomain ψ))
    (hderiv : HasDerivAt (fun y ↦ (ψ y : EReal).toReal) 0 0) (y : ℝ) :
    (ψ 0 : EReal) ≤ (ψ y : EReal) := by
  have h0 := interior_subset hzero_int
  by_cases hy : y ∈ effectiveDomain ψ
  · have hconv := hψ.2.toReal_convexOn_effectiveDomain
    have hreal : (ψ 0 : EReal).toReal ≤ (ψ y : EReal).toReal := by
      rcases lt_trichotomy y 0 with hlt | rfl | hlt
      · have hslope := hconv.slope_le_of_hasDerivAt hy h0 hlt hderiv
        rw [slope_def_field, div_le_iff₀ (by linarith)] at hslope
        linarith
      · exact le_rfl
      · have hslope := hconv.le_slope_of_hasDerivAt h0 hy hlt hderiv
        rw [slope_def_field, le_div_iff₀ (by linarith)] at hslope
        linarith
    rw [← EReal.coe_toReal (mem_effectiveDomain_iff.1 h0).ne (ψ 0).2.ne',
      ← EReal.coe_toReal (mem_effectiveDomain_iff.1 hy).ne (ψ y).2.ne']
    exact_mod_cast hreal
  · rw [top_le_iff.1 (not_lt.1 fun h ↦ hy (mem_effectiveDomain_iff.2 h))]
    exact le_top

/-- Helper for Proposition 24.54: a point `c` of `Ω` with `u p ≤ c p` for every `u` in `Ω` is a
subgradient of the support function at `p`. -/
private theorem supportFunction_supporting_line {c p : ℝ} (hc : c ∈ Ω)
    (hmax : ∀ u ∈ Ω, u * p ≤ c * p) (y : ℝ) :
    (((y - p) * c : ℝ) : EReal) + σ[Ω] p ≤ σ[Ω] y := by
  have hinner : ∀ u v : ℝ, ⟪u, v⟫_ℝ = u * v := fun u v ↦ by simp [mul_comm]
  have hp : σ[Ω] p ≤ ((c * p : ℝ) : EReal) := by
    rw [supportFunction_eq_sSup_image]
    refine sSup_le ?_
    rintro _ ⟨u, hu, rfl⟩
    change ((⟪u, p⟫_ℝ : ℝ) : EReal) ≤ _
    rw [hinner]
    exact_mod_cast hmax u hu
  have hy : ((c * y : ℝ) : EReal) ≤ σ[Ω] y := by
    rw [supportFunction_eq_sSup_image, ← hinner]
    exact le_sSup ⟨c, hc, rfl⟩
  calc
    (((y - p) * c : ℝ) : EReal) + σ[Ω] p ≤ (((y - p) * c : ℝ) : EReal) + ((c * p : ℝ) : EReal) :=
      add_le_add le_rfl hp
    _ = ((c * y : ℝ) : EReal) := by
      rw [← EReal.coe_add]
      congr 1
      ring
    _ ≤ σ[Ω] y := hy

/-- Proposition 24.54: let `Ω` be a nonempty closed interval in `ℝ`, bounded or not, let `ψ ∈ Γ₀(ℝ)`
be differentiable at `0` with derivative `0`, and set `φ = ψ + σ_Ω`. Then `Prox_φ` is the
composition of `Prox_ψ` with the soft thresholder on `Ω`. Differentiability at `0` is expressed by
`0 ∈ interior (effectiveDomain ψ)` together with `HasDerivAt ... 0 0`. -/
theorem proximityOperator_add_supportFunction_eq_proximityOperator_comp_softThresholder
    (hψ : ψ ∈ Γ₀(ℝ))
    (hne : Ω.Nonempty) (hcl : IsClosed Ω) (hconv : Convex ℝ Ω)
    (hzero_int : 0 ∈ interior (effectiveDomain ψ))
    (hderiv : HasDerivAt (fun y ↦ (ψ y : EReal).toReal) 0 0) :
    Prox[
      ψ + properIoi (σ[Ω]) (isProper_supportFunction_of_nonempty Ω hne),
      add_supportFunction_mem_gammaZero_of_zero_mem_effectiveDomain
        hψ hne (interior_subset hzero_int)
    ] = Prox[ψ, hψ] ∘ softThresholder Ω := by
  have hinner : ∀ u v : ℝ, ⟪u, v⟫_ℝ = u * v := fun u v ↦ by simp [mul_comm]
  funext ξ
  symm
  rw [Function.comp_apply]
  refine (eq_proximityOperator_iff_sub_mem_subdifferential
    (add_supportFunction_mem_gammaZero_of_zero_mem_effectiveDomain hψ hne
      (interior_subset hzero_int)) ξ _).2 ?_
  have hsub := (eq_proximityOperator_iff_sub_mem_subdifferential hψ
    (softThresholder Ω ξ) (Prox[ψ, hψ] (softThresholder Ω ξ))).1 rfl
  generalize Prox[ψ, hψ] (softThresholder Ω ξ) = p at hsub ⊢
  have hline : ∀ y : ℝ, (((y - p) * (softThresholder Ω ξ - p) : ℝ) : EReal) +
      (ψ p : EReal) ≤ (ψ y : EReal) := fun y ↦ by
    rw [← hinner]
    exact (mem_subdifferential_iff _ _ _).1 hsub y
  -- Compare with the minimizer `0`: `p` and the thresholded point have the same sign.
  have hsign : 0 ≤ (softThresholder Ω ξ - p) * p := by
    have h0 := interior_subset hzero_int
    have hp0 := apply_zero_le_of_hasDerivAt_zero hψ hzero_int hderiv p
    have hle := (hline 0).trans hp0
    have h0top := (mem_effectiveDomain_iff.1 h0).ne
    have hptop : (ψ p : EReal) ≠ ⊤ := by
      intro htop
      have := hline 0
      rw [htop, EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)] at this
      exact h0top (top_le_iff.1 this)
    rw [← EReal.coe_toReal hptop (ψ p).2.ne', ← EReal.coe_add, EReal.coe_le_coe_iff] at hle
    linarith
  -- The thresholded part `ξ - s` is a subgradient of the support function at `p`.
  have hsupp : ∀ y : ℝ, (((y - p) * (ξ - softThresholder Ω ξ) : ℝ) : EReal) +
      σ[Ω] p ≤ σ[Ω] y := by
    -- It is the projection of `ξ` onto `Ω`, characterized by a variational inequality.
    have hproj : ξ - softThresholder Ω ξ =
        P[Ω, isChebyshev_of_nonempty_isClosed_convex hne hcl hconv] ξ := by
      rw [softThresholder_eq_sub_projectionPoint hne hcl hconv, sub_sub_cancel]
    obtain ⟨hmem, hvar⟩ :=
      (eq_projectionPoint_iff_mem_and_inner_sub_right_nonpos_of_nonempty_isClosed_convex
        hne hcl hconv).1 hproj
    refine supportFunction_supporting_line hmem fun u hu ↦ ?_
    have hu' := hvar u hu
    rw [hinner, sub_sub_cancel] at hu'
    generalize ξ - softThresholder Ω ξ = c at hu'
    generalize softThresholder Ω ξ = s at hsign hu'
    -- Unless `p = 0`, the sign condition `p² ≤ s p` makes `s` and `p` have the same strict sign.
    rcases lt_trichotomy p 0 with hp | rfl | hp
    · have hs : s < 0 := by nlinarith [mul_pos (neg_pos.2 hp) (neg_pos.2 hp)]
      have huc : 0 ≤ u - c := by
        by_contra hlt
        nlinarith [mul_pos (neg_pos.2 (not_le.1 hlt)) (neg_pos.2 hs)]
      nlinarith
    · simp
    · have hs : 0 < s := by nlinarith [mul_pos hp hp]
      have huc : u - c ≤ 0 := by
        by_contra hlt
        nlinarith [mul_pos (not_le.1 hlt) hs]
      nlinarith
  rw [mem_subdifferential_iff]
  intro y
  change ((⟪y - p, ξ - p⟫_ℝ : ℝ) : EReal) + ((ψ p : EReal) + σ[Ω] p) ≤ (ψ y : EReal) + σ[Ω] y
  have hsplit : ((⟪y - p, ξ - p⟫_ℝ : ℝ) : EReal) =
      (((y - p) * (softThresholder Ω ξ - p) : ℝ) : EReal) +
        (((y - p) * (ξ - softThresholder Ω ξ) : ℝ) : EReal) := by
    rw [hinner, ← EReal.coe_add]
    congr 1
    ring
  rw [hsplit, add_add_add_comm]
  exact add_le_add (hline y) (hsupp y)

/-- Proposition 24.54 for a bounded interval `Ω = [a,b]` with `a ≤ b`. -/
theorem proximityOperator_add_supportFunction_Icc_eq_proximityOperator_comp_intervalSoftThresholder
    (hψ : ψ ∈ Γ₀(ℝ))
    (h : a ≤ b)
    (hzero_int : 0 ∈ interior (effectiveDomain ψ))
    (hderiv : HasDerivAt (fun y ↦ (ψ y : EReal).toReal) 0 0) :
    Prox[
      ψ + properIoi (σ[Set.Icc a b])
        (isProper_supportFunction_of_nonempty (Set.Icc a b) (Set.nonempty_Icc.2 h)),
      add_supportFunction_Icc_mem_gammaZero_of_zero_mem_effectiveDomain
        hψ h (interior_subset hzero_int)
    ] = Prox[ψ, hψ] ∘ intervalSoftThresholder a b := by
  rw [← softThresholder_Icc_eq_intervalSoftThresholder h]
  exact proximityOperator_add_supportFunction_eq_proximityOperator_comp_softThresholder hψ
    (Set.nonempty_Icc.2 h) isClosed_Icc (convex_Icc a b) hzero_int hderiv

end RealInterval

end

end ERealFunction
