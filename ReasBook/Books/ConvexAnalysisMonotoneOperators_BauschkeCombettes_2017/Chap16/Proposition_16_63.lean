/-
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@27b1884b425e21534fa998f6ea571f578671cc34:ReasBook/Books/ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017/README.md (Contributors).
-/

import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap13.Proposition_13_50
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap13.Proposition_13_15
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap13.Proposition_13_16
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap16.Definition_16_1
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap16.Proposition_16_4

open MeasureTheory
open scoped InnerProductSpace

universe u v

namespace ERealFunction

noncomputable section

section SubdifferentialCalculus

variable {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω}
variable {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace H] [BorelSpace H] [TopologicalSpace.SeparableSpace H]
  [μ.IsComplete] [SigmaFinite μ]

-- Proposition 16.63 (1): the `Γ₀`-membership clause for `integralFunctional μ φ` is already the
-- canonical theorem `integralFunctional_mem_gammaZero`.

/-- Helper for Proposition 16.63: the Fenchel--Young inequality in the form of the supremum that
defines the conjugate. -/
private theorem inner_sub_le_conjugate
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : E → Set.Ioi (⊥ : EReal)) (y u : E) :
    ((⟪y, u⟫_ℝ : ℝ) : EReal) - (f y : EReal) ≤ conjugate f.asEReal u := by
  rw [conjugate_apply]
  exact le_iSup (fun z : E ↦ ((⟪z, u⟫_ℝ : ℝ) : EReal) - f.asEReal z) y

/-- Helper for Proposition 16.63: on a nonempty effective domain, subgradient membership implies
Fenchel--Young contact equality and conversely. -/
private theorem mem_subdifferential_iff_fenchel_young_eq_of_nonempty_effectiveDomain
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : E → Set.Ioi (⊥ : EReal)) (x : E) (hdom : (effectiveDomain f).Nonempty) (u : E) :
    u ∈ (∂ f) x ↔
      (f x : EReal) + conjugate f.asEReal u =
        ((⟪x, u⟫_ℝ : ℝ) : EReal) := by
  -- This is the content of Proposition 16.10. It is proved here directly, because importing
  -- `Chap16/Proposition_16_10` conflicts with the Chapter 13 owner of `gammaZeroConjugate`.
  obtain ⟨w, hw⟩ := hdom
  have hw_top : (f w : EReal) ≠ ⊤ := (mem_effectiveDomain_iff.1 hw).ne
  constructor
  · intro hu
    have hsub : ∀ y : E, ((⟪y - x, u⟫_ℝ : ℝ) : EReal) + (f x : EReal) ≤ (f y : EReal) :=
      (mem_subdifferential_iff f x u).1 hu
    -- Testing the subgradient inequality at a finite point shows that `f x` is finite.
    have hx_top : (f x : EReal) ≠ ⊤ := by
      intro htop
      have hle := hsub w
      rw [htop, EReal.coe_add_top, top_le_iff] at hle
      exact hw_top hle
    have hx_real : (((f x : EReal).toReal : ℝ) : EReal) = f x :=
      EReal.coe_toReal hx_top (f x).2.ne'
    have hconj : conjugate f.asEReal u = ((⟪x, u⟫_ℝ - (f x : EReal).toReal : ℝ) : EReal) := by
      refine le_antisymm ?_ ?_
      · rw [conjugate_apply]
        refine iSup_le fun y ↦ ?_
        rw [Function.asEReal_apply]
        by_cases hy_top : (f y : EReal) = ⊤
        · rw [hy_top, EReal.sub_top]
          exact bot_le
        · have hle := hsub y
          rw [← hx_real, ← EReal.coe_toReal hy_top (f y).2.ne', ← EReal.coe_add,
            EReal.coe_le_coe_iff, inner_sub_left] at hle
          rw [← EReal.coe_toReal hy_top (f y).2.ne', ← EReal.coe_sub, EReal.coe_le_coe_iff]
          linarith
      · have hle := inner_sub_le_conjugate f x u
        rwa [← hx_real, ← EReal.coe_sub] at hle
    rw [hconj, ← hx_real, ← EReal.coe_add, EReal.toReal_coe]
    congr 1
    ring
  · intro heq
    -- The conjugate is not `⊥`, so the contact equality forces both terms to be finite.
    have hconj_bot : conjugate f.asEReal u ≠ ⊥ := by
      refine ne_of_gt (lt_of_lt_of_le ?_ (inner_sub_le_conjugate f w u))
      rw [← EReal.coe_toReal hw_top (f w).2.ne', ← EReal.coe_sub]
      exact EReal.bot_lt_coe _
    have hx_top : (f x : EReal) ≠ ⊤ := by
      intro htop
      rw [htop, EReal.top_add_of_ne_bot hconj_bot] at heq
      exact EReal.coe_ne_top _ heq.symm
    have hconj_top : conjugate f.asEReal u ≠ ⊤ := by
      intro htop
      rw [htop, EReal.add_top_of_ne_bot (f x).2.ne'] at heq
      exact EReal.coe_ne_top _ heq.symm
    rw [← EReal.coe_toReal hx_top (f x).2.ne', ← EReal.coe_toReal hconj_top hconj_bot,
      ← EReal.coe_add, EReal.coe_eq_coe_iff] at heq
    refine (mem_subdifferential_iff f x u).2 fun y ↦ ?_
    change ((⟪y - x, u⟫_ℝ : ℝ) : EReal) + (f x : EReal) ≤ (f y : EReal)
    by_cases hy_top : (f y : EReal) = ⊤
    · rw [hy_top]
      exact le_top
    · have hle := inner_sub_le_conjugate f y u
      rw [← EReal.coe_toReal hy_top (f y).2.ne', ← EReal.coe_toReal hconj_top hconj_bot,
        ← EReal.coe_sub, EReal.coe_le_coe_iff] at hle
      rw [← EReal.coe_toReal hx_top (f x).2.ne', ← EReal.coe_toReal hy_top (f y).2.ne',
        ← EReal.coe_add, EReal.coe_le_coe_iff, inner_sub_left]
      linarith

/-- Helper for Proposition 16.63: a point of the effective domain of `integralFunctional μ φ`
lies in the integral branch of `pointwiseIntegralFunctional φ`. -/
private theorem integralFunctional_branch_of_mem_effectiveDomain
    (φ : H → Set.Ioi (⊥ : EReal)) {x : Ω →₂[μ] H}
    (hx : x ∈ effectiveDomain (integralFunctional μ φ)) :
    Integrable (fun ω ↦ EReal.toReal (φ (x ω))) μ ∧
      ∀ᵐ ω ∂μ, (φ (x ω) : EReal) < ⊤ := by
  -- Rewrite the `integralFunctional` effective-domain condition back to the Chapter 8 branch.
  have hx' : x ∈ pointwiseIntegralFunctionalDomain φ := by
    simpa only [pointwiseIntegralFunctionalDomain, Set.mem_setOf_eq, mem_effectiveDomain_iff,
      integralFunctional_coe μ] using hx
  rw [pointwiseIntegralFunctionalDomain_eq] at hx'
  exact hx'

/-- Helper for Proposition 16.63: on the effective domain, `integralFunctional μ φ` is the real
integral of the pointwise `toReal` integrand. -/
private theorem integralFunctional_apply_eq_integral_toReal_of_mem_effectiveDomain
    (φ : H → Set.Ioi (⊥ : EReal)) {x : Ω →₂[μ] H}
    (hx : x ∈ effectiveDomain (integralFunctional μ φ)) :
    (integralFunctional μ φ x : EReal) =
      ((∫ ω, EReal.toReal (φ (x ω)) ∂μ : ℝ) : EReal) := by
  -- The effective-domain hypothesis selects the integral branch in the definition.
  have hbranch := integralFunctional_branch_of_mem_effectiveDomain (μ := μ) φ hx
  rw [integralFunctional_coe μ φ, pointwiseIntegralFunctional, if_pos hbranch]

/-- Helper for Proposition 16.63: almost-everywhere pointwise subgradient membership is equivalent
to almost-everywhere Fenchel--Young equality. -/
private theorem ae_mem_subdifferential_iff_ae_fenchelYoung_eq
    (φ : H → Set.Ioi (⊥ : EReal)) (hφ : φ ∈ Γ₀(H)) {x u : Ω →₂[μ] H} :
    (∀ᵐ ω ∂μ, u ω ∈ (∂ φ) (x ω)) ↔
      ∀ᵐ ω ∂μ,
        (φ (x ω) : EReal) + ((gammaZeroConjugate φ hφ) (u ω) : EReal) =
          ((⟪x ω, u ω⟫_ℝ : ℝ) : EReal) := by
  -- Apply the Fenchel--Young bridge at every point; the packaged conjugate is `conjugate φ`.
  exact Filter.eventually_congr (Filter.Eventually.of_forall fun ω ↦
    mem_subdifferential_iff_fenchel_young_eq_of_nonempty_effectiveDomain φ (x ω)
      hφ.2.nonempty (u ω))

/-- Helper for Proposition 16.63: coercing the packaged conjugate of `integralFunctional μ φ`
to `EReal` recovers the integral functional induced by `gammaZeroConjugate φ hφ`. -/
private theorem integralFunctionalGammaZeroConjugate_asEReal_eq
    (φ : H → Set.Ioi (⊥ : EReal)) (hφ : φ ∈ Γ₀(H))
    (hfinite_or_nonneg :
      μ Set.univ < ⊤ ∨ ((φ 0 : EReal) = 0 ∧ ∀ z : H, (φ 0 : EReal) ≤ (φ z : EReal)))
    (hF : integralFunctional μ φ ∈ Γ₀(Ω →₂[μ] H)) :
    Function.asEReal ((integralFunctional μ φ)∗[hF]) =
      integralFunctional μ (gammaZeroConjugate φ hφ) := by
  -- The Chapter 13 conjugation theorem is already stated on the `EReal`-valued coercions.
  funext u
  simpa [Function.asEReal] using congrFun
    (conjugate_integralFunctional_eq_integralFunctional_gammaZeroConjugate
      (μ := μ) (φ := φ) (hφ := hφ) hfinite_or_nonneg) u

/-- Helper for Proposition 16.63: the real Fenchel--Young defect is nonnegative whenever both
terms are finite. -/
private theorem fenchelYoungDefect_nonneg
    (φ : H → Set.Ioi (⊥ : EReal)) (hφ : φ ∈ Γ₀(H)) (x u : H)
    (hx : (φ x : EReal) < ⊤)
    (hu : (((gammaZeroConjugate φ hφ) u : Set.Ioi (⊥ : EReal)) : EReal) < ⊤) :
    0 ≤ EReal.toReal (φ x) +
      EReal.toReal ((((gammaZeroConjugate φ hφ) u : Set.Ioi (⊥ : EReal)) : EReal)) -
        ⟪x, u⟫_ℝ := by
  -- The Fenchel--Young inequality between finite values is an inequality of real numbers.
  have hle : ((⟪x, u⟫_ℝ : ℝ) : EReal) - (φ x : EReal) ≤ (gammaZeroConjugate φ hφ u : EReal) :=
    inner_sub_le_conjugate φ x u
  rw [← EReal.coe_toReal hx.ne (φ x).2.ne',
    ← EReal.coe_toReal hu.ne (gammaZeroConjugate φ hφ u).2.ne', ← EReal.coe_sub,
    EReal.coe_le_coe_iff] at hle
  linarith

/-- Helper for Proposition 16.63: a zero real Fenchel--Young defect forces pointwise
Fenchel--Young equality once both terms are finite. -/
private theorem fenchelYoung_eq_of_fenchelYoungDefect_eq_zero
    (φ : H → Set.Ioi (⊥ : EReal)) (hφ : φ ∈ Γ₀(H)) {x u : H}
    (hx : (φ x : EReal) < ⊤)
    (hu : (((gammaZeroConjugate φ hφ) u : Set.Ioi (⊥ : EReal)) : EReal) < ⊤)
    (hdefect :
      EReal.toReal (φ x) +
          EReal.toReal ((((gammaZeroConjugate φ hφ) u : Set.Ioi (⊥ : EReal)) : EReal)) -
            ⟪x, u⟫_ℝ =
        0) :
    (φ x : EReal) + ((gammaZeroConjugate φ hφ) u : EReal) =
      ((⟪x, u⟫_ℝ : ℝ) : EReal) := by
  -- Both terms are finite, so the equality can be read off in the real numbers.
  rw [← EReal.coe_toReal hx.ne (φ x).2.ne',
    ← EReal.coe_toReal hu.ne (gammaZeroConjugate φ hφ u).2.ne', ← EReal.coe_add,
    EReal.coe_eq_coe_iff]
  linarith

/-- Helper for Proposition 16.63: global subgradient membership is the Fenchel--Young contact
equality between `integralFunctional μ φ` and the integral functional of the conjugate. -/
private theorem integralFunctional_fenchelYoung_eq_of_mem_subdifferential
    (φ : H → Set.Ioi (⊥ : EReal)) (hφ : φ ∈ Γ₀(H))
    (hfinite_or_nonneg :
      μ Set.univ < ⊤ ∨ ((φ 0 : EReal) = 0 ∧ ∀ z : H, (φ 0 : EReal) ≤ (φ z : EReal)))
    {x u : Ω →₂[μ] H} (hu : u ∈ (∂ integralFunctional μ φ) x) :
    (integralFunctional μ φ x : EReal) + integralFunctional μ (gammaZeroConjugate φ hφ) u =
      ((⟪x, u⟫_ℝ : ℝ) : EReal) := by
  have hF : integralFunctional μ φ ∈ Γ₀(Ω →₂[μ] H) :=
    integralFunctional_mem_gammaZero μ φ hφ hfinite_or_nonneg
  have heq := (mem_subdifferential_iff_fenchel_young_eq_of_nonempty_effectiveDomain
    (integralFunctional μ φ) x hF.2.nonempty u).1 hu
  -- Proposition 13.50 identifies the conjugate of the integral functional.
  rwa [congrFun (conjugate_integralFunctional_eq_integralFunctional_gammaZeroConjugate
    (μ := μ) (φ := φ) (hφ := hφ) hfinite_or_nonneg) u] at heq

/-- Helper for Proposition 16.63: global subgradient membership puts the dual point inside the
effective domain of the conjugate integral functional. -/
private theorem effectiveDomain_integralFunctional_gammaZeroConjugate_of_mem_subdifferential
    (φ : H → Set.Ioi (⊥ : EReal)) (hφ : φ ∈ Γ₀(H))
    (hfinite_or_nonneg :
      μ Set.univ < ⊤ ∨ ((φ 0 : EReal) = 0 ∧ ∀ z : H, (φ 0 : EReal) ≤ (φ z : EReal)))
    {x u : Ω →₂[μ] H} (hu : u ∈ (∂ integralFunctional μ φ) x) :
    u ∈ effectiveDomain (integralFunctional μ (gammaZeroConjugate φ hφ)) := by
  -- In the contact equality the sum is a real number, so neither term can be `⊤`.
  have heq := integralFunctional_fenchelYoung_eq_of_mem_subdifferential φ hφ hfinite_or_nonneg hu
  rw [mem_effectiveDomain_iff, lt_top_iff_ne_top]
  intro htop
  rw [htop, EReal.add_top_of_ne_bot (integralFunctional μ φ x).2.ne'] at heq
  exact EReal.coe_ne_top _ heq.symm

/-- Helper for Proposition 16.63: global subgradient membership makes the real Fenchel--Young
defect integrate to zero. -/
private theorem integralFenchelYoungDefect_integral_eq_zero_of_mem_subdifferential
    (φ : H → Set.Ioi (⊥ : EReal)) (hφ : φ ∈ Γ₀(H))
    (hfinite_or_nonneg :
      μ Set.univ < ⊤ ∨ ((φ 0 : EReal) = 0 ∧ ∀ z : H, (φ 0 : EReal) ≤ (φ z : EReal)))
    {x u : Ω →₂[μ] H} (hx : x ∈ effectiveDomain (integralFunctional μ φ))
    (hu_eff : u ∈ effectiveDomain (integralFunctional μ (gammaZeroConjugate φ hφ)))
    (hu : u ∈ (∂ integralFunctional μ φ) x) :
    ∫ ω,
        (EReal.toReal (φ (x ω)) +
            EReal.toReal (((gammaZeroConjugate φ hφ) (u ω) : Set.Ioi (⊥ : EReal)) : EReal) -
          ⟪x ω, u ω⟫_ℝ) ∂μ =
      0 := by
  -- All three terms are integrable, so the integral of the defect is the defect of the integrals.
  have hx_int := (integralFunctional_branch_of_mem_effectiveDomain φ hx).1
  have hu_int := (integralFunctional_branch_of_mem_effectiveDomain _ hu_eff).1
  have heq := integralFunctional_fenchelYoung_eq_of_mem_subdifferential φ hφ hfinite_or_nonneg hu
  rw [integralFunctional_apply_eq_integral_toReal_of_mem_effectiveDomain φ hx,
    integralFunctional_apply_eq_integral_toReal_of_mem_effectiveDomain _ hu_eff,
    ← EReal.coe_add, EReal.coe_eq_coe_iff, L2.inner_def] at heq
  have hsum_int : Integrable (fun ω ↦ EReal.toReal (φ (x ω)) +
      EReal.toReal (((gammaZeroConjugate φ hφ) (u ω) : Set.Ioi (⊥ : EReal)) : EReal)) μ :=
    hx_int.add hu_int
  rw [integral_sub hsum_int (L2.integrable_inner x u), integral_add hx_int hu_int]
  exact sub_eq_zero.2 heq

/-- Helper for Proposition 16.63: a nonnegative real Fenchel--Young defect with integral `0`
vanishes almost everywhere, hence yields pointwise Fenchel--Young equality almost everywhere. -/
private theorem ae_fenchelYoung_eq_of_integralFenchelYoungDefect_eq_zero
    (φ : H → Set.Ioi (⊥ : EReal)) (hφ : φ ∈ Γ₀(H)) {x u : Ω →₂[μ] H}
    (hfinite_x : ∀ᵐ ω ∂μ, (φ (x ω) : EReal) < ⊤)
    (hfinite_u :
      ∀ᵐ ω ∂μ,
        ((((gammaZeroConjugate φ hφ) (u ω) : Set.Ioi (⊥ : EReal)) : EReal)) < ⊤)
    (hdefect_int :
      Integrable
        (fun ω ↦
          EReal.toReal (φ (x ω)) +
            EReal.toReal (((gammaZeroConjugate φ hφ) (u ω) : Set.Ioi (⊥ : EReal)) : EReal) -
              ⟪x ω, u ω⟫_ℝ) μ)
    (hdefect_nonneg :
      0 ≤ᵐ[μ]
        fun ω ↦
          EReal.toReal (φ (x ω)) +
            EReal.toReal (((gammaZeroConjugate φ hφ) (u ω) : Set.Ioi (⊥ : EReal)) : EReal) -
              ⟪x ω, u ω⟫_ℝ)
    (hdefect_zero :
      ∫ ω,
          (EReal.toReal (φ (x ω)) +
              EReal.toReal (((gammaZeroConjugate φ hφ) (u ω) : Set.Ioi (⊥ : EReal)) : EReal) -
            ⟪x ω, u ω⟫_ℝ) ∂μ =
        0) :
    ∀ᵐ ω ∂μ,
      (φ (x ω) : EReal) + ((gammaZeroConjugate φ hφ) (u ω) : EReal) =
        ((⟪x ω, u ω⟫_ℝ : ℝ) : EReal) := by
  have hdefect_zero_ae :
      (fun ω ↦
        EReal.toReal (φ (x ω)) +
          EReal.toReal (((gammaZeroConjugate φ hφ) (u ω) : Set.Ioi (⊥ : EReal)) : EReal) -
            ⟪x ω, u ω⟫_ℝ) =ᵐ[μ] 0 := by
    exact (MeasureTheory.integral_eq_zero_iff_of_nonneg_ae hdefect_nonneg hdefect_int).1
      hdefect_zero
  -- After the defect vanishes almost everywhere, convert the real identity back to `EReal`.
  filter_upwards [hdefect_zero_ae, hfinite_x, hfinite_u] with ω hω hxω huω
  exact fenchelYoung_eq_of_fenchelYoungDefect_eq_zero
    (φ := φ) hφ hxω huω hω

/-- Helper for Proposition 16.63: global subgradient membership for `integralFunctional μ φ`
implies almost-everywhere pointwise subgradient membership for `φ`. -/
private theorem ae_mem_subdifferential_of_mem_subdifferential_integralFunctional
    (φ : H → Set.Ioi (⊥ : EReal)) (hφ : φ ∈ Γ₀(H))
    (hfinite_or_nonneg :
      μ Set.univ < ⊤ ∨ ((φ 0 : EReal) = 0 ∧ ∀ z : H, (φ 0 : EReal) ≤ (φ z : EReal)))
    {x u : Ω →₂[μ] H} (hx : x ∈ effectiveDomain (integralFunctional μ φ))
    (hu : u ∈ (∂ integralFunctional μ φ) x) :
    ∀ᵐ ω ∂μ, u ω ∈ (∂ φ) (x ω) := by
  have hu_eff :=
    effectiveDomain_integralFunctional_gammaZeroConjugate_of_mem_subdifferential φ hφ
      hfinite_or_nonneg hu
  obtain ⟨hx_int, hx_top⟩ := integralFunctional_branch_of_mem_effectiveDomain φ hx
  obtain ⟨hu_int, hu_top⟩ := integralFunctional_branch_of_mem_effectiveDomain _ hu_eff
  -- The defect is nonnegative, integrable, and has integral `0`, so it vanishes almost everywhere.
  refine (ae_mem_subdifferential_iff_ae_fenchelYoung_eq φ hφ).2
    (ae_fenchelYoung_eq_of_integralFenchelYoungDefect_eq_zero φ hφ hx_top hu_top
      ((hx_int.add hu_int).sub (L2.integrable_inner x u)) ?_
      (integralFenchelYoungDefect_integral_eq_zero_of_mem_subdifferential φ hφ hfinite_or_nonneg
        hx hu_eff hu))
  filter_upwards [hx_top, hu_top] with ω hxω huω
  exact fenchelYoungDefect_nonneg φ hφ (x ω) (u ω) hxω huω

/-- Helper for Proposition 16.63: almost-everywhere pointwise subgradient membership for `φ`
integrates to global subgradient membership for `integralFunctional μ φ`. -/
private theorem mem_subdifferential_integralFunctional_of_ae_mem_subdifferential
    (φ : H → Set.Ioi (⊥ : EReal)) (hφ : φ ∈ Γ₀(H))
    {x u : Ω →₂[μ] H} (hx : x ∈ effectiveDomain (integralFunctional μ φ))
    (hu : ∀ᵐ ω ∂μ, u ω ∈ (∂ φ) (x ω)) :
    u ∈ (∂ integralFunctional μ φ) x := by
  refine (mem_subdifferential_iff _ x u).2 fun y ↦ ?_
  change ((⟪y - x, u⟫_ℝ : ℝ) : EReal) + (integralFunctional μ φ x : EReal) ≤
    (integralFunctional μ φ y : EReal)
  by_cases hy : y ∈ effectiveDomain (integralFunctional μ φ)
  · -- Integrate the pointwise subgradient inequality between finite values.
    obtain ⟨hx_int, hx_top⟩ := integralFunctional_branch_of_mem_effectiveDomain φ hx
    obtain ⟨hy_int, hy_top⟩ := integralFunctional_branch_of_mem_effectiveDomain φ hy
    rw [integralFunctional_apply_eq_integral_toReal_of_mem_effectiveDomain φ hx,
      integralFunctional_apply_eq_integral_toReal_of_mem_effectiveDomain φ hy, ← EReal.coe_add,
      EReal.coe_le_coe_iff, L2.inner_def, ← integral_add (L2.integrable_inner (y - x) u) hx_int]
    refine integral_mono_ae ((L2.integrable_inner (y - x) u).add hx_int) hy_int ?_
    filter_upwards [hu, hx_top, hy_top, Lp.coeFn_sub y x] with ω huω hxω hyω hsubω
    have hle : ((⟪y ω - x ω, u ω⟫_ℝ : ℝ) : EReal) + (φ (x ω) : EReal) ≤ (φ (y ω) : EReal) :=
      (mem_subdifferential_iff φ (x ω) (u ω)).1 huω (y ω)
    rw [← EReal.coe_toReal hxω.ne (φ (x ω)).2.ne', ← EReal.coe_toReal hyω.ne (φ (y ω)).2.ne',
      ← EReal.coe_add, EReal.coe_le_coe_iff] at hle
    rw [hsubω]
    exact hle
  · -- Outside the effective domain the right-hand side is `⊤`.
    rw [mem_effectiveDomain_iff, not_lt, top_le_iff] at hy
    rw [hy]
    exact le_top

/-- Proposition 16.63 (2): let `φ ∈ Γ₀(H)` and assume either `μ Set.univ < ⊤` or
`(φ 0 : EReal) = 0` together with `φ 0 ≤ φ z` for every `z : H`. Then for every
`x ∈ effectiveDomain (integralFunctional μ φ)`, the subdifferential of the integral functional is
exactly the set of `L²` fields whose values belong almost everywhere to the pointwise
subdifferential of `φ`. Proposition 13.50 already supplies the `Γ₀`-membership clause for
`integralFunctional μ φ`. -/
theorem subdifferential_integralFunctional_eq_ae_subdifferential
    (φ : H → Set.Ioi (⊥ : EReal)) (hφ : φ ∈ Γ₀(H))
    (hfinite_or_nonneg :
      μ Set.univ < ⊤ ∨ ((φ 0 : EReal) = 0 ∧ ∀ z : H, (φ 0 : EReal) ≤ (φ z : EReal)))
    {x : Ω →₂[μ] H} (hx : x ∈ effectiveDomain (integralFunctional μ φ)) :
    (∂ integralFunctional μ φ) x =
      {u : Ω →₂[μ] H | ∀ᵐ ω ∂μ, u ω ∈ (∂ φ) (x ω)} := by
  -- The two directions are proved separately so Lean does not have to elaborate the full
  -- bidirectional Fenchel--Young argument in one declaration.
  ext u
  rw [Set.mem_setOf_eq]
  constructor
  · intro hu
    exact ae_mem_subdifferential_of_mem_subdifferential_integralFunctional
      (μ := μ) (φ := φ) hφ hfinite_or_nonneg hx hu
  · intro hu
    exact mem_subdifferential_integralFunctional_of_ae_mem_subdifferential
      (μ := μ) (φ := φ) hφ hx hu

/-- Membership in the subdifferential of `integralFunctional μ φ` is equivalent to almost
everywhere pointwise membership in the subdifferential of `φ`. -/
theorem mem_subdifferential_integralFunctional_iff_ae_mem_subdifferential
    (φ : H → Set.Ioi (⊥ : EReal)) (hφ : φ ∈ Γ₀(H))
    (hfinite_or_nonneg :
      μ Set.univ < ⊤ ∨ ((φ 0 : EReal) = 0 ∧ ∀ z : H, (φ 0 : EReal) ≤ (φ z : EReal)))
    {x u : Ω →₂[μ] H} (hx : x ∈ effectiveDomain (integralFunctional μ φ)) :
    u ∈ (∂ integralFunctional μ φ) x ↔
      ∀ᵐ ω ∂μ, u ω ∈ (∂ φ) (x ω) := by
  -- Evaluate the set equality from Proposition 16.63(2) at the point `u`.
  simpa [subdifferential_integralFunctional_eq_ae_subdifferential
    (μ := μ) (φ := φ) hφ hfinite_or_nonneg hx] using
    (show u ∈ (∂ integralFunctional μ φ) x ↔
      u ∈ {u : Ω →₂[μ] H | ∀ᵐ ω ∂μ, u ω ∈ (∂ φ) (x ω)} from Iff.rfl)

end SubdifferentialCalculus

end

end ERealFunction
