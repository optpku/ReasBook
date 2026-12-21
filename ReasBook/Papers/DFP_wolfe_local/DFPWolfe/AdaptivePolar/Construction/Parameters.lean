/-
Copyright (c) 2026 Zichen Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang
-/
module

public import DFPWolfe.AdaptivePolar.Construction.Wolfe
import all DFPWolfe.Support.FixedPolar.SingleStepLimit
import all ReasLib.LinearAlgebra.Matrix.RealSymmetric2

/-!
# Section 3.1. Prescribing both strong Wolfe parameters
-/

@[expose] public section
noncomputable section

open Filter
open scoped Matrix Topology ContDiff

namespace DFPWolfe.AdaptivePolar

open DFP.Polar.General
open DFPWolfe.Support.FixedPolar.SingleStepLimit
open DFP.Polar (polarUnit)

namespace GeneralWolfe

/-- Helper for eq:general-parameter-prescription. For any fixed positive
diagonal, coincident coefficients attain every curvature ratio in `(0,1)`. -/
theorem existsCommonCoefficient {γ w : ℝ} (hγ : 0 < γ) (hw : w ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ o > 0, o / (o + 1 / (γ * o)) = w := by
  have hw₀ := hw.1
  have hw₁ := sub_pos.mpr hw.2
  let o := Real.sqrt (w / ((1 - w) * γ))
  have ht := div_pos hw₀ (mul_pos hw₁ hγ)
  have ho : 0 < o := Real.sqrt_pos.2 ht
  have hs : o ^ 2 * ((1 - w) * γ) = w := by
    rw [Real.sq_sqrt ht.le, div_mul_cancel₀ _ (mul_pos hw₁ hγ).ne']
  refine ⟨o, ho, ?_⟩
  rw [div_eq_iff (add_pos ho (one_div_pos.mpr (mul_pos hγ ho))).ne']
  field_simp
  linarith only [hs]

/-- Helper for eq:general-parameter-prescription. Increasing the even
coefficient slightly preserves both strict curvature margins at fixed `γ`. -/
theorem existsReference {γ c₁ c₂ : ℝ} (hγ : 0 < γ)
    (hc₁ : 0 < c₁) (hc₁₂ : c₁ < c₂) (hc₂ : c₂ < 1) :
    ∃ p : Reference, p.γ = γ ∧ p.evenWeight ∈ Set.Ioo c₁ c₂ ∧
      p.oddWeight ∈ Set.Ioo c₁ c₂ := by
  obtain ⟨w, hw₁, hw₂⟩ := exists_between hc₁₂
  obtain ⟨o, ho, heq⟩ := existsCommonCoefficient hγ ⟨hc₁.trans hw₁, hw₂.trans hc₂⟩
  have hq := add_pos ho (one_div_pos.mpr (mul_pos hγ ho))
  have he : ContinuousAt (fun e : ℝ ↦ o / (e + 1 / (γ * e))) o :=
    continuousAt_const.div (continuousAt_id.add
      (continuousAt_const.div (continuousAt_const.mul continuousAt_id) (mul_pos hγ ho).ne')) hq.ne'
  have hodd : ContinuousAt (fun e : ℝ ↦ e / (o + 1 / (γ * o))) o :=
    continuousAt_id.div continuousAt_const hq.ne'
  have hw : Set.Ioo c₁ c₂ ∈ 𝓝 (o / (o + 1 / (γ * o))) := by
    rw [heq]
    exact Ioo_mem_nhds hw₁ hw₂
  have both := (he.eventually hw).and (hodd.eventually hw)
  obtain ⟨e, ⟨hE, hO⟩, hoe⟩ :=
    ((both.filter_mono (nhdsWithin_le_nhds : 𝓝[>] o ≤ 𝓝 o)).and
      self_mem_nhdsWithin).exists
  have hreturn := sub_pos.mpr ((div_lt_one hq).mp (hO.2.trans hc₂))
  let p : Reference := ⟨γ, e, o, hγ, ho, hoe, hreturn⟩
  refine ⟨p, rfl, ?_, ?_⟩
  · rw [Reference.evenWeight, p.evenSlope]
    exact hE
  · rw [Reference.oddWeight, Estimates.slope_eq_original,
      slope_cycleState p.gamma_pos.ne' p.odd_pos.ne']
    exact hO

/-- Helper for thm:main. The manuscript permits a common diagonal of `9/4`
for every admissible pair of Wolfe constants. -/
theorem prescribedReference {c₁ c₂ : ℝ}
    (hc₁ : 0 < c₁) (hc₁₂ : c₁ < c₂) (hc₂ : c₂ < 1) :
    ∃ p : Reference, p.γ = 9 / 4 ∧ p.evenWeight ∈ Set.Ioo c₁ c₂ ∧
      p.oddWeight ∈ Set.Ioo c₁ c₂ :=
  existsReference concrete.gamma_pos hc₁ hc₁₂ hc₂

/-- Helper for thm:main. A reference with the prescribed Wolfe margins
and the same first diagonal as in the concrete example. -/
def parameters (c₁ c₂ : ℝ) (hc₁ : 0 < c₁) (hc₁₂ : c₁ < c₂) (hc₂ : c₂ < 1) : Reference :=
  (prescribedReference hc₁ hc₁₂ hc₂).choose

/-- Helper for eq:general-parameter-prescription. The selected weights
both lie strictly between the two Wolfe constants. -/
theorem parameters_spec {c₁ c₂ : ℝ}
    (hc₁ : 0 < c₁) (hc₁₂ : c₁ < c₂) (hc₂ : c₂ < 1) :
    let p := parameters c₁ c₂ hc₁ hc₁₂ hc₂
    p.γ = 9 / 4 ∧ p.evenWeight ∈ Set.Ioo c₁ c₂ ∧ p.oddWeight ∈ Set.Ioo c₁ c₂ :=
  (prescribedReference hc₁ hc₁₂ hc₂).choose_spec

open DFP.Polar.General.RadiusBounds

/-- Helper for thm:main. The strict Wolfe inequalities after clearing
the positive scale factors in the two polar endpoint ratios. -/
def wolfeMargin (c₁ c₂ a t q ζ η : ℝ) : Prop :=
  c₁ * (2 * ζ * q * a * Real.sinc (a * t) * radiusAtSlope a t q) <
      2 * radiusCoefficient a t q + t ^ 2 * radiusCoefficient a t q ^ 2 ∧
    η * |q * Real.cos (a * t) - a * Real.sinc (a * t)| <
      c₂ * (ζ * q * radiusAtSlope a t q)

/-- Helper for thm:main. Positive radial coefficients and a strict limiting
curvature ratio imply both cleared Wolfe inequalities at zero scale. -/
theorem baseWolfeMargin {c₁ c₂ q a m : ℝ}
    (hq : 0 < q) (ha : 0 < a) (hm : 0 < m) (hqa : q - a = m)
    (hc₁ : c₁ < (1 + m / q) / 2) (hc₂ : m / q < c₂) :
    c₁ * (2 * q * a) < 2 * (a * q - a ^ 2 / 2) ∧ m < c₂ * q := by
  have htwo : 0 < (2 : ℝ) := by norm_num
  have hratio : ((1 + m / q) / 2) * (2 * q) = q + m := by
    field_simp [hq.ne']
  have hscale : 0 < 2 * q := mul_pos htwo hq
  have hscaled := mul_lt_mul_of_pos_right hc₁ hscale
  rw [hratio] at hscaled
  have horder : 2 * c₁ * q < q + m := by nlinarith only [hscaled]
  have hcurvature := mul_lt_mul_of_pos_right hc₂ hq
  have hcurvature' : m < c₂ * q := by
    have hmul : m / q * q < c₂ * q := hcurvature
    rwa [div_mul_cancel₀ _ hq.ne'] at hmul
  constructor
  · calc
      c₁ * (2 * q * a) = (2 * c₁ * q) * a := by ring
      _ < (q + m) * a := mul_lt_mul_of_pos_right horder ha
      _ = 2 * (a * q - a ^ 2 / 2) := by
        rw [← hqa]
        ring
  · exact hcurvature'

/-- Helper for thm:main. The canceled radial and Wolfe observables vary
continuously at the zero-scale reference for arbitrary incoming states. -/
theorem nearbyWolfeMargin {E : Type*} [TopologicalSpace E] {z : E}
    {a t q ζ η : E → ℝ} (ha : ContinuousAt a z) (ht : ContinuousAt t z)
    (hq : ContinuousAt q z) (hζ : ContinuousAt ζ z) (hη : ContinuousAt η z)
    (ht₀ : t z = 0)
    (hζ₀ : ζ z = 1) (hη₀ : η z = 1)
    {c₁ c₂ : ℝ}
    (hA : c₁ * (2 * ζ z * q z * a z) <
      2 * (a z * q z - a z ^ 2 / 2))
    (hC : η z * |q z - a z| < c₂ * (ζ z * q z)) :
    ∀ᶠ y in 𝓝 z,
      wolfeMargin c₁ c₂ (a y) (t y) (q y) (ζ y) (η y) := by
  let d := fun y ↦ radiusCoefficient (a y) (t y) (q y)
  let w := fun y ↦ radiusAtSlope (a y) (t y) (q y)
  let s := fun y ↦ Real.sinc (a y * t y)
  have hd : ContinuousAt d z := by
    simp only [d, radiusCoefficient_def]
    fun_prop
  have hw : ContinuousAt w z := by
    simp only [w, radiusAtSlope_def]
    fun_prop
  have hs : ContinuousAt s z :=
    Real.continuous_sinc.continuousAt.comp (ha.mul ht)
  have hAleft : ContinuousAt
      (fun y ↦ c₁ * (2 * ζ y * q y * a y * s y * w y)) z := by
    fun_prop
  have hAright : ContinuousAt
      (fun y ↦ 2 * d y + (t y) ^ 2 * d y ^ 2) z := by
    fun_prop
  have hCleft : ContinuousAt
      (fun y ↦ η y * |q y * Real.cos (a y * t y) - a y * s y|) z := by
    fun_prop
  have hCright : ContinuousAt
      (fun y ↦ c₂ * (ζ y * q y * w y)) z := by
    fun_prop
  have hscaleA : d z = a z * q z - a z ^ 2 / 2 := by
    simp only [d, ht₀]
    exact radiusCoefficient_zero _ _
  have hscaleW : w z = 1 := by
    simp only [w, radiusAtSlope_def, ht₀, mul_zero, Real.cos_zero, Real.sin_zero,
      mul_zero, add_zero]
  have hs0 : s z = 1 := by
    simp only [s, ht₀, mul_zero, Real.sinc_zero]
  have hAlim : (fun y ↦ c₁ * (2 * ζ y * q y * a y * s y * w y)) z <
      (fun y ↦ 2 * d y + (t y) ^ 2 * d y ^ 2) z := by
    simpa [hscaleA, hscaleW, hs0, hζ₀, hη₀, ht₀] using hA
  have hClim : (fun y ↦ η y * |q y * Real.cos (a y * t y) - a y * s y|) z <
      (fun y ↦ c₂ * (ζ y * q y * w y)) z := by
    simpa [hscaleW, hs0, hζ₀, hη₀, ht₀] using hC
  filter_upwards [hAleft.eventually_lt hAright hAlim,
    hCleft.eventually_lt hCright hClim] with y hAy hCy
  exact ⟨hAy, hCy⟩

/-- Helper for thm:main. Both prescribed reference phases satisfy the
strict zero-scale Wolfe inequalities for every requested parameter pair. -/
theorem parameters_baseMargins {c₁ c₂ : ℝ}
    (hc₁ : 0 < c₁) (hc₁₂ : c₁ < c₂) (hc₂ : c₂ < 1) :
    let p := parameters c₁ c₂ hc₁ hc₁₂ hc₂
    c₁ < (1 + p.evenWeight) / 2 ∧ p.evenWeight < c₂ ∧
      c₁ < (1 + p.oddWeight) / 2 ∧ p.oddWeight < c₂ := by
  obtain ⟨_, hE, hO⟩ := parameters_spec hc₁ hc₁₂ hc₂
  refine ⟨?_, hE.2, ?_, hO.2⟩
  · linarith only [hE.1, hc₁₂, hc₂]
  · linarith only [hO.1, hc₁₂, hc₂]

/-- Helper for thm:main. The two incoming slopes, the adaptive turn and the
odd multiplier are continuous at the limiting boundary. The intervening matrix
is the output of the first stage evaluated with the same cycle scale. -/
private theorem phaseContinuity (p : Reference) {β : ℝ} (hβ : 0 < β) :
    let z₀ : Reference.Boundary := (0, p.center)
    ContinuousAt (fun z : Reference.Boundary ↦ Normalized.slope (p.γ, z.2)) z₀ ∧
    ContinuousAt (fun z : Reference.Boundary ↦ p.firstTurn z.2) z₀ ∧
    ContinuousAt (fun z : Reference.Boundary ↦
      Normalized.slope (p.oddOutput z.2 (Reference.inputs β z.1))) z₀ ∧
    p.oddOutput z₀.2 (Reference.inputs β z₀.1) = cycleState p.γ p.o ∧
    ContinuousAt (fun z : Reference.Boundary ↦ Real.exp (-(z.1 ^ (1 + β)))) z₀ ∧
    Real.exp (-(z₀.1 ^ (1 + β))) = 1 := by
  intro z₀
  have hstate : ContinuousAt (fun z : Reference.Boundary ↦ (p.γ, z.2)) z₀ :=
    continuousAt_const.prodMk continuousAt_snd
  have hq : ContinuousAt (fun z : Reference.Boundary ↦ Normalized.slope (p.γ, z.2)) z₀ := by
    simp only [Normalized.slope_def]
    have hc : p.center.1 ≠ 0 := (mul_pos p.gamma_pos (p.odd_pos.trans p.lt)).ne'
    exact hstate.snd.snd.div hstate.snd.fst hc
  have ha : ContinuousAt (fun z : Reference.Boundary ↦ p.firstTurn z.2) z₀ :=
    hq.sub continuousAt_const
  have hβ₀ : 0 < 1 + β := by linarith
  have hz₀ : z₀.1 = 0 := rfl
  have hpow : ContinuousAt (fun z : Reference.Boundary ↦ z.1 ^ (1 + β)) z₀ := by
    fun_prop (disch := positivity)
  have hpow₀ : z₀.1 ^ (1 + β) = 0 := by
    rw [hz₀]
    exact Real.zero_rpow hβ₀.ne'
  have hζ : ContinuousAt
      (fun z : Reference.Boundary ↦ Real.exp (-(z.1 ^ (1 + β)))) z₀ := by
    exact Real.continuous_exp.continuousAt.comp hpow.neg
  have hζ₀ : Real.exp (-(z₀.1 ^ (1 + β))) = 1 := by
    rw [hpow₀, neg_zero, Real.exp_zero]
  obtain ⟨hy, hy₀⟩ := p.oddOutputAtCenter hβ
  have hr : ContinuousAt
      (fun z : Reference.Boundary ↦
        Normalized.slope (p.oddOutput z.2 (Reference.inputs β z.1))) z₀ := by
    simp only [Normalized.slope_def]
    have hc : (p.oddOutput z₀.2
        (Reference.inputs β z₀.1)).2.1 ≠ 0 := by
      rw [hy₀, cycleState_apply]
      exact (mul_pos p.gamma_pos p.odd_pos).ne'
    exact hy.snd.snd.div hy.snd.fst hc
  exact ⟨hq, ha, hr, hy₀, hζ, hζ₀⟩

/-- Helper for lem:fixed-geometry. Both limiting inequalities persist near
the reference state for any Wolfe constants strictly inside the margins
determined by the two reference curvature ratios. -/
theorem phaseMargins (p : Reference) {c₁ c₂ β : ℝ} (hβ : 0 < β)
    (hbase : c₁ < (1 + p.evenWeight) / 2 ∧ p.evenWeight < c₂ ∧
      c₁ < (1 + p.oddWeight) / 2 ∧ p.oddWeight < c₂) :
    ∀ᶠ z : Reference.Boundary in 𝓝 ((0, p.center) : Reference.Boundary),
      wolfeMargin c₁ c₂ (p.firstTurn z.2) z.1 (Normalized.slope (p.γ, z.2))
        1 (Real.exp (-(z.1 ^ (1 + β)))) ∧
      wolfeMargin c₁ c₂ p.secondTurn z.1
        (Normalized.slope (p.oddOutput z.2 (Reference.inputs β z.1)))
        (Real.exp (-(z.1 ^ (1 + β)))) 1 := by
  let z₀ : Reference.Boundary := (0, p.center)
  obtain ⟨hq, ha, hr, hy, hζ, hζ₀⟩ := phaseContinuity p hβ
  have ht : ContinuousAt (fun z : Reference.Boundary ↦ z.1) z₀ := continuousAt_fst
  have hone : ContinuousAt (fun _ : Reference.Boundary ↦ (1 : ℝ)) z₀ := continuousAt_const
  have hb : ContinuousAt (fun _ : Reference.Boundary ↦ p.secondTurn) z₀ := continuousAt_const
  have he : Normalized.slope (p.γ, p.center) - p.firstTurn p.center = p.o := by
    rw [Reference.firstTurn, sub_sub_cancel]
  have ho : Normalized.slope (cycleState p.γ p.o) - p.secondTurn = p.e := by
    rw [Estimates.slope_eq_original, slope_cycleState p.gamma_pos.ne' p.odd_pos.ne',
      Reference.secondTurn, sub_sub_cancel]
  have hm := baseWolfeMargin p.referenceSlopes.1 p.firstTurn_pos p.odd_pos he hbase.1 hbase.2.1
  have hreturn : 0 < p.secondTurn := p.return_pos
  have hn := baseWolfeMargin p.referenceSlopes.2 hreturn (p.odd_pos.trans p.lt) ho
    hbase.2.2.1 hbase.2.2.2
  apply Eventually.and
  · apply nearbyWolfeMargin ha ht hq hone hζ rfl rfl hζ₀
    · simpa only [mul_one] using hm.1
    · rw [hζ₀, one_mul, one_mul, he, abs_of_pos p.odd_pos]
      exact hm.2
  · apply nearbyWolfeMargin hb ht hr hζ hone rfl hζ₀ rfl
    · rw [hy, hζ₀, mul_one]
      exact hn.1
    · rw [hy, hζ₀, one_mul, one_mul, ho, abs_of_pos (p.odd_pos.trans p.lt)]
      exact hn.2

/-- Helper for thm:main. The first reference phase has uniform strict Wolfe
margins near its zero-scale boundary, including every nearby incoming matrix. -/
theorem eventuallyEvenWolfeMargin {c₁ c₂ β : ℝ}
    (hc₁ : 0 < c₁) (hc₁₂ : c₁ < c₂) (hc₂ : c₂ < 1) (hβ : 0 < β) :
    ∀ᶠ z : Reference.Boundary in 𝓝 ((0, (parameters c₁ c₂ hc₁ hc₁₂ hc₂).center) : Reference.Boundary),
      wolfeMargin c₁ c₂
        ((parameters c₁ c₂ hc₁ hc₁₂ hc₂).firstTurn z.2) z.1
        (Normalized.slope ((parameters c₁ c₂ hc₁ hc₁₂ hc₂).γ, z.2))
        1 (Real.exp (-(z.1 ^ (1 + β)))) := by
  exact (phaseMargins _ hβ (parameters_baseMargins hc₁ hc₁₂ hc₂)).mono fun _ h ↦ h.1

/-- Helper for thm:main. The returning reference phase has uniform strict
Wolfe margins near its zero-scale boundary after its actual first update. -/
theorem eventuallyOddWolfeMargin {c₁ c₂ β : ℝ}
    (hc₁ : 0 < c₁) (hc₁₂ : c₁ < c₂) (hc₂ : c₂ < 1) (hβ : 0 < β) :
    ∀ᶠ z : Reference.Boundary in
      𝓝 ((0, (parameters c₁ c₂ hc₁ hc₁₂ hc₂).center) : Reference.Boundary),
      wolfeMargin c₁ c₂
        ((parameters c₁ c₂ hc₁ hc₁₂ hc₂).secondTurn) z.1
        (Normalized.slope ((parameters c₁ c₂ hc₁ hc₁₂ hc₂).oddOutput z.2
          (Reference.inputs β z.1)))
        (Real.exp (-(z.1 ^ (1 + β)))) 1 := by
  exact (phaseMargins _ hβ (parameters_baseMargins hc₁ hc₁₂ hc₂)).mono fun _ h ↦ h.2

/-- Helper for thm:main. The parameter-selected adaptive orbit is feasible
and retains both strict Wolfe margins at every cycle for small initial scale. -/
theorem continuationWithWolfeMargins {c₁ c₂ β : ℝ}
    (hc₁ : 0 < c₁) (hc₁₂ : c₁ < c₂) (hc₂ : c₂ < 1)
    (hβ : 0 < β) (hβ' : β < 1) :
    let p := parameters c₁ c₂ hc₁ hc₁₂ hc₂
    ∃ B > 0, ∃ l > 0, ∃ L > 0, ∃ ε > 0, ∀ τ₀ : ℝ, 0 < τ₀ → τ₀ < ε →
      p.Tube β τ₀ B l L ∧
      ∀ j, p.FeasibleCycle β (p.orbit β τ₀ j) ∧
        wolfeMargin c₁ c₂
          (p.firstTurn (p.orbit β τ₀ j).2) (p.orbit β τ₀ j).1
          (Normalized.slope (p.γ, (p.orbit β τ₀ j).2))
          1 (Real.exp (-((p.orbit β τ₀ j).1 ^ (1 + β)))) ∧
        wolfeMargin c₁ c₂ p.secondTurn (p.orbit β τ₀ j).1
          (Normalized.slope (p.oddOutput (p.orbit β τ₀ j).2
            (Reference.inputs β (p.orbit β τ₀ j).1)))
          (Real.exp (-((p.orbit β τ₀ j).1 ^ (1 + β)))) 1 := by
  dsimp only
  let p := parameters c₁ c₂ hc₁ hc₁₂ hc₂
  have hproperty : ∀ᶠ z : Reference.Boundary in 𝓝 ((0, p.center) : Reference.Boundary),
      0 < z.1 →
        p.FeasibleCycle β z ∧
        wolfeMargin c₁ c₂ (p.firstTurn z.2) z.1
          (Normalized.slope (p.γ, z.2)) 1 (Real.exp (-(z.1 ^ (1 + β)))) ∧
        wolfeMargin c₁ c₂ p.secondTurn z.1
          (Normalized.slope (p.oddOutput z.2 (Reference.inputs β z.1)))
          (Real.exp (-(z.1 ^ (1 + β)))) 1 := by
    filter_upwards [p.eventuallyFeasible hβ,
      eventuallyEvenWolfeMargin hc₁ hc₁₂ hc₂ hβ,
      eventuallyOddWolfeMargin hc₁ hc₁₂ hc₂ hβ] with z hf he ho
    intro hz
    exact ⟨hf hz, he, ho⟩
  obtain ⟨B, hB, l, hl, L, hL, ε, hε, horbit⟩ :=
    p.uniformOrbit hβ hβ' hproperty
  refine ⟨B, hB, l, hl, L, hL, ε, hε, ?_⟩
  intro τ₀ hτ₀ hsmall
  obtain ⟨ht, hP⟩ := horbit τ₀ hτ₀ hsmall
  refine ⟨ht, ?_⟩
  intro j
  have h := hP j (ht.pos j)
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩

/-- Helper for thm:main. The normalized Wolfe margins give the strict endpoint
inequalities in the physical polar coordinates. -/
theorem wolfeMargin_physicalEndpoints {c₁ c₂ a t q ζ η : ℝ}
    (ht : 0 < t)
    (hm : wolfeMargin c₁ c₂ a t q ζ η) :
    c₁ * (2 * ζ * (t * q) * Real.sin (a * t) *
        RadiusBounds.radiusAtSlope a t q) < RadiusBounds.radiusAtSlope a t q ^ 2 - 1 ∧
      η * |(t * q) * Real.cos (a * t) - Real.sin (a * t)| <
        c₂ * (ζ * (t * q) * RadiusBounds.radiusAtSlope a t q) := by
  obtain ⟨hA, hC⟩ := hm
  let d := RadiusBounds.radiusCoefficient a t q
  let w := RadiusBounds.radiusAtSlope a t q
  have hsq : w ^ 2 - 1 = t ^ 2 * (2 * d + t ^ 2 * d ^ 2) := by
    dsimp only [w, d]
    rw [RadiusBounds.radiusAtSlope_eq_one_add_sq]
    ring
  have hsin : Real.sin (a * t) = a * t * Real.sinc (a * t) :=
    (RadiusBounds.mul_sinc_eq_sin _).symm
  have habs : |(t * q) * Real.cos (a * t) - Real.sin (a * t)| =
      t * |q * Real.cos (a * t) - a * Real.sinc (a * t)| := by
    rw [hsin]
    have hfactor : (t * q) * Real.cos (a * t) - a * t * Real.sinc (a * t) =
        t * (q * Real.cos (a * t) - a * Real.sinc (a * t)) := by ring
    rw [hfactor, abs_mul, abs_of_pos ht]
  constructor
  · calc
      c₁ * (2 * ζ * (t * q) * Real.sin (a * t) * w) =
          (c₁ * (2 * ζ * q * a * Real.sinc (a * t) * w)) * t ^ 2 := by
            rw [hsin]
            ring
      _ < (2 * d + t ^ 2 * d ^ 2) * t ^ 2 :=
        mul_lt_mul_of_pos_right hA (sq_pos_of_pos ht)
      _ = w ^ 2 - 1 := by rw [hsq, mul_comm]
  · calc
      η * |(t * q) * Real.cos (a * t) - Real.sin (a * t)| =
          t * (η * |q * Real.cos (a * t) - a * Real.sinc (a * t)|) := by
            rw [habs]
            ring
      _ < t * (c₂ * (ζ * q * w)) := mul_lt_mul_of_pos_left hC ht
      _ = c₂ * (ζ * (t * q) * w) := by ring

/-- Helper for thm:main. A physical endpoint realization of the normalized
Wolfe margins satisfies the strong Wolfe predicate for its actual objective. -/
theorem strongWolfe_of_wolfeMargin
    {c₁ c₂ a t q ζ η θ r u : ℝ}
    {Z : Matrix (Fin 2) (Fin 2) ℝ}
    {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hc₁ : 0 < c₁) (hc₁₂ : c₁ < c₂) (hc₂ : c₂ < 1)
    (ht : 0 < t) (hδ : 0 < a * t) (hδπ : a * t < Real.pi)
    (hq : 0 < q) (hζ : 0 < ζ) (hη : 0 < η)
    (hω : DFP.Polar.omegaOf Z = t * q)
    (hRatio : DFP.Polar.radiusRatioOf Z (a * t) =
      RadiusBounds.radiusAtSlope a t q)
    (hm : wolfeMargin c₁ c₂ a t q ζ η)
    (hw : 0 < RadiusBounds.radiusAtSlope a t q) (hu : 0 < u)
    (hr : u * RadiusBounds.radiusAtSlope a t q = r)
    (hStart : HasGradientAt f (ζ • (r • polarUnit θ))
      (r • polarUnit θ))
    (hNext : HasGradientAt f (η • (u • polarUnit (θ + a * t)))
      (u • polarUnit (θ + a * t)))
    (hValueStart : f (r • polarUnit θ) = r ^ 2 / 2)
    (hValueNext : f (u • polarUnit (θ + a * t)) = u ^ 2 / 2) :
    LineSearch.IsStrongWolfe c₁ c₂ f (r • polarUnit θ)
      (u • polarUnit (θ + a * t) - r • polarUnit θ) := by
  let δ := a * t
  let w := RadiusBounds.radiusAtSlope a t q
  have hsin : 0 < Real.sin δ := Real.sin_pos_of_pos_of_lt_pi hδ hδπ
  have hphysical := wolfeMargin_physicalEndpoints ht hm
  have hrawRatio : u * DFP.Polar.radiusRatioOf Z δ = r := by
    rw [hRatio]
    exact hr
  have hStartPair := DFP.Polar.WolfeRatios.radial_start_pairing
    Z θ δ r u ζ hrawRatio
  have hNextPair := DFP.Polar.WolfeRatios.radial_end_pairing
    Z θ δ r u η hrawRatio
  have hStartPair' : inner ℝ (ζ • (r • polarUnit θ))
      (u • polarUnit (θ + δ) - r • polarUnit θ) =
        -(ζ * r * u * (t * q) * Real.sin δ) := by
    rw [hStartPair, hω]
  have hNextPair' : inner ℝ (η • (u • polarUnit (θ + δ)))
      (u • polarUnit (θ + δ) - r • polarUnit θ) =
        η * u ^ 2 * Real.sin δ * (Real.sin δ - (t * q) * Real.cos δ) := by
    rw [hNextPair, hω]
  have hStartAbs : |inner ℝ (ζ • (r • polarUnit θ))
      (u • polarUnit (θ + δ) - r • polarUnit θ)| =
        ζ * u ^ 2 * (t * q) * w * Real.sin δ := by
    have hpos : 0 < ζ * (u * RadiusBounds.radiusAtSlope a t q) * u * (t * q) * Real.sin δ := by
      positivity
    rw [hStartPair', ← hr, abs_neg, abs_of_pos hpos]
    ring
  have hNextAbs : |inner ℝ (η • (u • polarUnit (θ + δ)))
      (u • polarUnit (θ + δ) - r • polarUnit θ)| =
        η * u ^ 2 * Real.sin δ * |(t * q) * Real.cos δ - Real.sin δ| := by
    rw [hNextPair', abs_mul,
      abs_of_pos (mul_pos (mul_pos hη (sq_pos_of_pos hu)) hsin), abs_sub_comm]
  have hArmijoNum : c₁ * (ζ * r * u * (t * q) * Real.sin δ) <
      (r ^ 2 - u ^ 2) / 2 := by
    have hscaled := mul_lt_mul_of_pos_left hphysical.1
      (half_pos (sq_pos_of_pos hu))
    rw [← hr]
    linarith only [hscaled]
  have hCurvature :
      |inner ℝ (η • (u • polarUnit (θ + δ)))
        (u • polarUnit (θ + δ) - r • polarUnit θ)| ≤
        c₂ * |inner ℝ (ζ • (r • polarUnit θ))
          (u • polarUnit (θ + δ) - r • polarUnit θ)| := by
    have hscaled := mul_lt_mul_of_pos_left hphysical.2
      (mul_pos (sq_pos_of_pos hu) hsin)
    rw [hNextAbs, hStartAbs]
    linarith only [hscaled]
  have hnext : r • polarUnit θ +
      (u • polarUnit (θ + δ) - r • polarUnit θ) =
        u • polarUnit (θ + δ) := by abel
  have hNext' : HasGradientAt f (η • (u • polarUnit (θ + δ)))
      (r • polarUnit θ +
        (u • polarUnit (θ + δ) - r • polarUnit θ)) := by
    rw [hnext]
    exact hNext
  apply LineSearch.IsStrongWolfe.ofHasGradientAt hc₁ hc₁₂ hc₂ hStart hNext'
  · rw [hnext, hValueNext, hValueStart, hStartPair']
    linarith only [hArmijoNum]
  · simpa only [δ] using hCurvature

/-- Helper for thm:main. The raw matrix associated to a normalized state
provides the endpoint ratios needed by the strong Wolfe margin theorem. -/
theorem rawState_strongWolfe_of_wolfeMargin
    {c₁ c₂ a t ζ η θ r u : ℝ} {x : State}
    {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hc₁ : 0 < c₁) (hc₁₂ : c₁ < c₂) (hc₂ : c₂ < 1)
    (ht : 0 < t) (hδ : 0 < a * t) (hδπ : a * t < Real.pi)
    (hq : 0 < Normalized.slope x) (hζ : 0 < ζ) (hη : 0 < η)
    (hm : wolfeMargin c₁ c₂ a t (Normalized.slope x) ζ η)
    (hw : 0 < RadiusBounds.radiusAtSlope a t (Normalized.slope x))
    (hu : 0 < u)
    (hr : u * RadiusBounds.radiusAtSlope a t (Normalized.slope x) = r)
    (hStart : HasGradientAt f (ζ • (r • polarUnit θ))
      (r • polarUnit θ))
    (hNext : HasGradientAt f (η • (u • polarUnit (θ + a * t)))
      (u • polarUnit (θ + a * t)))
    (hValueStart : f (r • polarUnit θ) = r ^ 2 / 2)
    (hValueNext : f (u • polarUnit (θ + a * t)) = u ^ 2 / 2) :
    LineSearch.IsStrongWolfe c₁ c₂ f (r • polarUnit θ)
      (u • polarUnit (θ + a * t) - r • polarUnit θ) := by
  have hRatio : DFP.Polar.radiusRatioOf (rawMatrix x t) (a * t) =
      RadiusBounds.radiusAtSlope a t (Normalized.slope x) := by
    rw [DFP.Polar.radiusRatioOf_def, Reference.rawSlope, RadiusBounds.radiusAtSlope_def]
  exact strongWolfe_of_wolfeMargin hc₁ hc₁₂ hc₂ ht hδ hδπ hq hζ hη
    (Reference.rawSlope x t) hRatio hm hw hu hr hStart hNext hValueStart hValueNext

/-- Helper for thm:main. Feasibility supplies the positive polar slope and
radius ratio needed to apply a normalized Wolfe margin to one DFP step. -/
theorem feasibleRawState_strongWolfe_of_wolfeMargin
    {c₁ c₂ a t ζ η θ r u : ℝ} {x : State}
    {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hc₁ : 0 < c₁) (hc₁₂ : c₁ < c₂) (hc₂ : c₂ < 1) (ht : 0 < t)
    (hfeasible : Reference.Feasible (rawMatrix x t) (a * t) ζ η)
    (hζ : 0 < ζ) (hη : 0 < η)
    (hm : wolfeMargin c₁ c₂ a t (Normalized.slope x) ζ η)
    (hu : 0 < u)
    (hr : u * DFP.Polar.radiusRatioOf (rawMatrix x t) (a * t) = r)
    (hStart : HasGradientAt f (ζ • (r • polarUnit θ))
      (r • polarUnit θ))
    (hNext : HasGradientAt f (η • (u • polarUnit (θ + a * t)))
      (u • polarUnit (θ + a * t)))
    (hValueStart : f (r • polarUnit θ) = r ^ 2 / 2)
    (hValueNext : f (u • polarUnit (θ + a * t)) = u ^ 2 / 2) :
    LineSearch.IsStrongWolfe c₁ c₂ f (r • polarUnit θ)
      (u • polarUnit (θ + a * t) - r • polarUnit θ) := by
  obtain ⟨hZ, hC, hδ, hδπ, hRatioPos, _⟩ := hfeasible
  have hω : 0 < DFP.Polar.omegaOf (rawMatrix x t) := by
    rw [DFP.Polar.omegaOf_def]
    exact div_pos hZ.diag_pos hC
  have hRawSlope := Reference.rawSlope x t
  have hq : 0 < Normalized.slope x := by
    calc
      0 < DFP.Polar.omegaOf (rawMatrix x t) / t := div_pos hω ht
      _ = Normalized.slope x := by rw [hRawSlope, mul_div_cancel_left₀ _ ht.ne']
  have hRadius : DFP.Polar.radiusRatioOf (rawMatrix x t) (a * t) =
      RadiusBounds.radiusAtSlope a t (Normalized.slope x) := by
    rw [DFP.Polar.radiusRatioOf_def, hRawSlope, RadiusBounds.radiusAtSlope_def]
  have hw : 0 < RadiusBounds.radiusAtSlope a t (Normalized.slope x) := by
    rw [← hRadius]
    exact hRatioPos
  have hr' : u * RadiusBounds.radiusAtSlope a t (Normalized.slope x) = r := by
    rw [← hRadius]
    exact hr
  exact rawState_strongWolfe_of_wolfeMargin hc₁ hc₁₂ hc₂ ht hδ hδπ hq
    hζ hη hm hw hu hr' hStart hNext hValueStart hValueNext

/-- Helper for thm:main. The feasible two-stage reference cycle and its
strict margins verify strong Wolfe at both physical steps. -/
theorem cycle_strongWolfe_of_margins
    {c₁ c₂ β : ℝ} {p : Reference} {z : Reference.Boundary}
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} {θ r₀ r₁ r₂ : ℝ}
    (hc₁ : 0 < c₁) (hc₁₂ : c₁ < c₂) (hc₂ : c₂ < 1)
    (hz : 0 < z.1)
    (hfeasible : p.FeasibleCycle β z)
    (hmEven : wolfeMargin c₁ c₂ (p.firstTurn z.2) z.1
      (Normalized.slope (p.γ, z.2)) 1 (Real.exp (-(z.1 ^ (1 + β)))))
    (hmOdd : wolfeMargin c₁ c₂ p.secondTurn z.1
      (Normalized.slope (p.oddOutput z.2 (Reference.inputs β z.1)))
      (Real.exp (-(z.1 ^ (1 + β)))) 1)
    (hRadii : 0 < r₀ ∧ 0 < r₁ ∧ 0 < r₂)
    (hBalanceEven : r₁ * DFP.Polar.radiusRatioOf (p.evenMatrix z)
      (p.firstTurn z.2 * z.1) = r₀)
    (hBalanceOdd : r₂ * DFP.Polar.radiusRatioOf (p.oddMatrix β z)
      (p.secondTurn * z.1) = r₁)
    (hGradient₀ : HasGradientAt f (r₀ • polarUnit θ)
      (r₀ • polarUnit θ))
    (hGradient₁ : HasGradientAt f
      (Real.exp (-(z.1 ^ (1 + β))) •
        (r₁ • polarUnit (θ + p.firstTurn z.2 * z.1)))
      (r₁ • polarUnit (θ + p.firstTurn z.2 * z.1)))
    (hGradient₂ : HasGradientAt f (r₂ • polarUnit
      (θ + p.firstTurn z.2 * z.1 + p.secondTurn * z.1))
      (r₂ • polarUnit
        (θ + p.firstTurn z.2 * z.1 + p.secondTurn * z.1)))
    (hValue₀ : f (r₀ • polarUnit θ) = r₀ ^ 2 / 2)
    (hValue₁ : f (r₁ • polarUnit
      (θ + p.firstTurn z.2 * z.1)) = r₁ ^ 2 / 2)
    (hValue₂ : f (r₂ • polarUnit
      (θ + p.firstTurn z.2 * z.1 + p.secondTurn * z.1)) = r₂ ^ 2 / 2) :
    LineSearch.IsStrongWolfe c₁ c₂ f (r₀ • polarUnit θ)
      (r₁ • polarUnit (θ + p.firstTurn z.2 * z.1) -
        r₀ • polarUnit θ) ∧
    LineSearch.IsStrongWolfe c₁ c₂ f
      (r₁ • polarUnit (θ + p.firstTurn z.2 * z.1))
      (r₂ • polarUnit
        (θ + p.firstTurn z.2 * z.1 + p.secondTurn * z.1) -
          r₁ • polarUnit (θ + p.firstTurn z.2 * z.1)) := by
  have hg₀ : HasGradientAt f ((1 : ℝ) • (r₀ • polarUnit θ)) (r₀ • polarUnit θ) := by
    rwa [one_smul]
  have hg₂ : HasGradientAt f ((1 : ℝ) • (r₂ • polarUnit
      (θ + p.firstTurn z.2 * z.1 + p.secondTurn * z.1)))
      (r₂ • polarUnit (θ + p.firstTurn z.2 * z.1 + p.secondTurn * z.1)) := by
    rwa [one_smul]
  constructor
  · exact feasibleRawState_strongWolfe_of_wolfeMargin hc₁ hc₁₂ hc₂ hz
      hfeasible.1 one_pos (Real.exp_pos _) hmEven hRadii.2.1 hBalanceEven
      hg₀ hGradient₁ hValue₀ hValue₁
  · exact feasibleRawState_strongWolfe_of_wolfeMargin hc₁ hc₁₂ hc₂ hz
      hfeasible.2 (Real.exp_pos _) one_pos hmOdd hRadii.2.2 hBalanceOdd
      hGradient₁ hg₂ hValue₁ hValue₂

/-- Helper for thm:main. Small initial scales give a feasible reference
orbit whose strict margins verify both Wolfe checks on every realized cycle. -/
theorem continuationStrongWolfe
    {c₁ c₂ β : ℝ} (hc₁ : 0 < c₁) (hc₁₂ : c₁ < c₂) (hc₂ : c₂ < 1)
    (hβ : 0 < β) (hβ' : β < 1) :
    let p := parameters c₁ c₂ hc₁ hc₁₂ hc₂
    ∃ B > 0, ∃ l > 0, ∃ L > 0, ∃ ε > 0, ∀ τ₀ : ℝ, 0 < τ₀ → τ₀ < ε →
      p.Tube β τ₀ B l L ∧
      ∀ j (f : EuclideanSpace ℝ (Fin 2) → ℝ) (θ r₀ r₁ r₂ : ℝ),
        0 < r₀ ∧ 0 < r₁ ∧ 0 < r₂ →
        r₁ * DFP.Polar.radiusRatioOf (p.evenMatrix (p.orbit β τ₀ j))
          (p.firstTurn (p.orbit β τ₀ j).2 * (p.orbit β τ₀ j).1) = r₀ →
        r₂ * DFP.Polar.radiusRatioOf (p.oddMatrix β (p.orbit β τ₀ j))
          (p.secondTurn * (p.orbit β τ₀ j).1) = r₁ →
        HasGradientAt f (r₀ • polarUnit θ) (r₀ • polarUnit θ) →
        HasGradientAt f
          (Real.exp (-((p.orbit β τ₀ j).1 ^ (1 + β))) •
            (r₁ • polarUnit
              (θ + p.firstTurn (p.orbit β τ₀ j).2 * (p.orbit β τ₀ j).1)))
          (r₁ • polarUnit
            (θ + p.firstTurn (p.orbit β τ₀ j).2 * (p.orbit β τ₀ j).1)) →
        HasGradientAt f (r₂ • polarUnit
          (θ + p.firstTurn (p.orbit β τ₀ j).2 * (p.orbit β τ₀ j).1 +
            p.secondTurn * (p.orbit β τ₀ j).1))
          (r₂ • polarUnit
            (θ + p.firstTurn (p.orbit β τ₀ j).2 * (p.orbit β τ₀ j).1 +
              p.secondTurn * (p.orbit β τ₀ j).1)) →
        f (r₀ • polarUnit θ) = r₀ ^ 2 / 2 →
        f (r₁ • polarUnit
          (θ + p.firstTurn (p.orbit β τ₀ j).2 * (p.orbit β τ₀ j).1)) = r₁ ^ 2 / 2 →
        f (r₂ • polarUnit
          (θ + p.firstTurn (p.orbit β τ₀ j).2 * (p.orbit β τ₀ j).1 +
            p.secondTurn * (p.orbit β τ₀ j).1)) = r₂ ^ 2 / 2 →
        LineSearch.IsStrongWolfe c₁ c₂ f (r₀ • polarUnit θ)
          (r₁ • polarUnit
            (θ + p.firstTurn (p.orbit β τ₀ j).2 * (p.orbit β τ₀ j).1) -
              r₀ • polarUnit θ) ∧
        LineSearch.IsStrongWolfe c₁ c₂ f
          (r₁ • polarUnit
            (θ + p.firstTurn (p.orbit β τ₀ j).2 * (p.orbit β τ₀ j).1))
          (r₂ • polarUnit
            (θ + p.firstTurn (p.orbit β τ₀ j).2 * (p.orbit β τ₀ j).1 +
              p.secondTurn * (p.orbit β τ₀ j).1) -
            r₁ • polarUnit
              (θ + p.firstTurn (p.orbit β τ₀ j).2 * (p.orbit β τ₀ j).1)) := by
  dsimp only
  obtain ⟨B, hB, l, hl, L, hL, ε, hε, hOrbit⟩ :=
    continuationWithWolfeMargins hc₁ hc₁₂ hc₂ hβ hβ'
  refine ⟨B, hB, l, hl, L, hL, ε, hε, ?_⟩
  intro τ₀ hτ₀ hsmall
  obtain ⟨ht, hCycles⟩ := hOrbit τ₀ hτ₀ hsmall
  refine ⟨ht, ?_⟩
  intro j f θ r₀ r₁ r₂ hRadii hBalanceEven hBalanceOdd hGradient₀ hGradient₁
    hGradient₂ hValue₀ hValue₁ hValue₂
  obtain ⟨hfeasible, hmEven, hmOdd⟩ := hCycles j
  exact cycle_strongWolfe_of_margins hc₁ hc₁₂ hc₂ (ht.pos j) hfeasible hmEven hmOdd
    hRadii hBalanceEven hBalanceOdd hGradient₀ hGradient₁ hGradient₂
    hValue₀ hValue₁ hValue₂

end GeneralWolfe

namespace GeneralWolfe

open Reference
open RadiusBounds (radiusAtSlope radiusCoefficient)

/-- Helper for lem:fixed-geometry. A positive leading turn with a positive
remaining slope has a positive quadratic radial coefficient at zero scale. -/
private theorem radialLeadingPos {a q : ℝ} (ha : 0 < a) (hq : 0 < q - a) :
    0 < radiusCoefficient a 0 q := by
  rw [RadiusBounds.radiusCoefficient_zero]
  linarith only [mul_pos ha hq, sq_pos_of_pos ha]

/-- Helper for lem:fixed-geometry. Bounds for the normalized turn and radius
coefficient restore the linear and quadratic physical bounds at positive scale. -/
private theorem stepBoundsOfMargin {c₁ c₂ d D a t ζ η : ℝ} {x : State}
    (ht : 0 < t) (ha : 1 / d ≤ a) (ha' : a ≤ D)
    (hR : 1 / d ≤ radiusCoefficient a t (Normalized.slope x))
    (hR' : radiusCoefficient a t (Normalized.slope x) ≤ D)
    (hm : wolfeMargin c₁ c₂ a t (Normalized.slope x) ζ η) :
    StepBounds d D c₁ c₂ (rawMatrix x t) (a * t) ζ η t := by
  have hw : DFP.Polar.radiusRatioOf (rawMatrix x t) (a * t) =
      radiusAtSlope a t (Normalized.slope x) := by
    rw [DFP.Polar.radiusRatioOf_def, rawSlope, RadiusBounds.radiusAtSlope_def]
  obtain ⟨hA, hC⟩ := wolfeMargin_physicalEndpoints ht hm
  simp only [StepBounds, hw, rawSlope]
  refine ⟨?_, mul_le_mul_of_nonneg_right ha' ht.le, ?_, ?_, hA, hC⟩
  · simpa only [one_div, inv_mul_eq_div] using mul_le_mul_of_nonneg_right ha ht.le
  · rw [RadiusBounds.radiusAtSlope_eq_one_add_sq, add_sub_cancel_left]
    simpa only [one_div, ← div_eq_mul_inv] using
      mul_le_mul_of_nonneg_left hR (sq_nonneg t)
  · rw [RadiusBounds.radiusAtSlope_eq_one_add_sq, add_sub_cancel_left, mul_comm D]
    exact mul_le_mul_of_nonneg_left hR' (sq_nonneg t)

/-- Helper for lem:fixed-geometry. Both phases have uniform linear turn
and quadratic radius bounds near the limiting even boundary. -/
private theorem nearbyGeometricBounds {E : Type*} [TopologicalSpace E] {z : E}
    {a b q r t : E → ℝ} (ha : ContinuousAt a z) (hb : ContinuousAt b z)
    (hq : ContinuousAt q z) (hr : ContinuousAt r z) (ht : ContinuousAt t z)
    (ha₀ : 0 < a z) (hb₀ : 0 < b z) (hq₀ : 0 < q z - a z)
    (hr₀ : 0 < r z - b z) (ht₀ : t z = 0) :
    ∃ d > 0, ∃ D > 0, ∀ᶠ y in 𝓝 z,
      (1 / d ≤ a y ∧ a y ≤ D ∧ 1 / d ≤ radiusCoefficient (a y) (t y) (q y) ∧
        radiusCoefficient (a y) (t y) (q y) ≤ D) ∧
      (1 / d ≤ b y ∧ b y ≤ D ∧ 1 / d ≤ radiusCoefficient (b y) (t y) (r y) ∧
        radiusCoefficient (b y) (t y) (r y) ≤ D) := by
  let u (y : E) := radiusCoefficient (a y) (t y) (q y)
  let v (y : E) := radiusCoefficient (b y) (t y) (r y)
  have hu : ContinuousAt u z := by
    simp only [u, RadiusBounds.radiusCoefficient_def]
    fun_prop
  have hv : ContinuousAt v z := by
    simp only [v, RadiusBounds.radiusCoefficient_def]
    fun_prop
  have hu₀ : 0 < u z := by
    simp only [u, ht₀]
    exact radialLeadingPos ha₀ hq₀
  have hv₀ : 0 < v z := by
    simp only [v, ht₀]
    exact radialLeadingPos hb₀ hr₀
  let lo (y : E) := min (min (a y) (u y)) (min (b y) (v y))
  let hi (y : E) := max (max (a y) (u y)) (max (b y) (v y))
  have hlo : ContinuousAt lo z := (ha.min hu).min (hb.min hv)
  have hhi : ContinuousAt hi z := (ha.max hu).max (hb.max hv)
  have hp : 0 < lo z := lt_min (lt_min ha₀ hu₀) (lt_min hb₀ hv₀)
  have hp' : 0 < hi z := ha₀.trans_le ((le_max_left _ _).trans (le_max_left _ _))
  refine ⟨(lo z / 2)⁻¹, inv_pos.mpr (half_pos hp), hi z + 1, add_pos hp' one_pos, ?_⟩
  have h₁ : 1 / (lo z / 2)⁻¹ < lo z := by
    rw [one_div, inv_inv]
    exact half_lt_self hp
  have h₂ : hi z < hi z + 1 := lt_add_one _
  filter_upwards [hlo.eventually (Ioi_mem_nhds h₁), hhi.eventually (Iio_mem_nhds h₂)]
    with y hlow hhigh
  have hl : 1 / (lo z / 2)⁻¹ ≤ lo y := le_of_lt hlow
  have hh : hi y ≤ hi z + 1 := le_of_lt hhigh
  simp only [lo, le_min_iff] at hl
  simp only [hi, max_le_iff] at hh
  exact ⟨⟨hl.1.1, hh.1.1, hl.1.2, hh.1.2⟩, ⟨hl.2.1, hh.2.1, hl.2.2, hh.2.2⟩⟩

/-- Helper for lem:fixed-geometry. The uniform geometric bounds for an
arbitrary reference with strict limiting Wolfe margins. -/
theorem cycleBoundsOfWeights (p : Reference) {c₁ c₂ β : ℝ} (hβ : 0 < β)
    (hbase : c₁ < (1 + p.evenWeight) / 2 ∧ p.evenWeight < c₂ ∧
      c₁ < (1 + p.oddWeight) / 2 ∧ p.oddWeight < c₂) :
    ∃ d > 0, ∃ D > 0, ∀ᶠ z in 𝓝 ((0, p.center) : Boundary),
      0 < z.1 → p.CycleBounds d D c₁ c₂ β z := by
  let z₀ : Boundary := (0, p.center)
  obtain ⟨hq, ha, hr, hy, _, _⟩ := phaseContinuity p hβ
  have hb : ContinuousAt (fun _ : Boundary ↦ p.secondTurn) z₀ := continuousAt_const
  have he : 0 < Normalized.slope (p.γ, z₀.2) - p.firstTurn z₀.2 := by
    rw [firstTurn, sub_sub_cancel]
    exact p.odd_pos
  have ho : 0 < Normalized.slope (p.oddOutput z₀.2 (inputs β z₀.1)) - p.secondTurn := by
    rw [hy, Estimates.slope_eq_original, slope_cycleState p.gamma_pos.ne' p.odd_pos.ne',
      secondTurn, sub_sub_cancel]
    exact p.odd_pos.trans p.lt
  obtain ⟨d, hd, D, hD, hgeom⟩ := nearbyGeometricBounds ha hb hq hr continuousAt_fst
    p.firstTurn_pos p.return_pos he ho rfl
  refine ⟨d, hd, D, hD, ?_⟩
  filter_upwards [hgeom, phaseMargins p hβ hbase] with z hg hm ht
  obtain ⟨hE, hO⟩ := hm
  obtain ⟨⟨ha₁, ha₂, hu₁, hu₂⟩, hb₁, hb₂, hv₁, hv₂⟩ := hg
  exact ⟨stepBoundsOfMargin ht ha₁ ha₂ hu₁ hu₂ hE,
    stepBoundsOfMargin ht hb₁ hb₂ hv₁ hv₂ hO⟩

/-- Helper for thm:main. The two positive limiting turns and radial coefficients
give common geometric constants for the selected Wolfe pair. -/
theorem eventuallyCycleBounds {c₁ c₂ β : ℝ}
    (hc₁ : 0 < c₁) (hc₁₂ : c₁ < c₂) (hc₂ : c₂ < 1) (hβ : 0 < β) :
    let p := parameters c₁ c₂ hc₁ hc₁₂ hc₂
    ∃ d > 0, ∃ D > 0, ∀ᶠ z in 𝓝 ((0, p.center) : Boundary),
      0 < z.1 → p.CycleBounds d D c₁ c₂ β z := by
  exact cycleBoundsOfWeights _ hβ (parameters_baseMargins hc₁ hc₁₂ hc₂)

/-- Helper for thm:main. The selected reference realizes the prescribed
strong Wolfe pair on one adaptive DFP orbit for every sufficiently small
initial scale, with the requested uniform Hessian error. -/
theorem planarRealization {c₁ c₂ β ε : ℝ}
    (hc₁ : 0 < c₁) (hc₁₂ : c₁ < c₂) (hc₂ : c₂ < 1)
    (hβ : 0 < β) (hβ' : β < 1) (hε : 0 < ε) :
    let p := parameters c₁ c₂ hc₁ hc₁₂ hc₂
    ∃ d > 0, ∃ D > 0, ∃ κ > 0, ∀ σ : ℝ, 0 < σ → σ < κ / 4 → ∃ t > 0,
      ∀ τ : ℝ, 0 < τ → τ < t →
        Adaptive.Data p d D c₁ c₂ β τ κ ∧
        (∀ y, ‖hessian (Adaptive.objective p β τ σ) y - 1‖ ≤ ε) ∧
        Adaptive.Conclusion p c₁ c₂ β τ σ := by
  obtain ⟨d, hd, D, hD, hbounds⟩ := eventuallyCycleBounds hc₁ hc₁₂ hc₂ hβ
  have hgeo := Adaptive.geometry hd hD hβ hβ' hbounds
  exact ⟨d, hd, D, hD, Adaptive.realization hc₁ hc₁₂ hc₂ hβ hβ' hε hgeo⟩

end GeneralWolfe

end DFPWolfe.AdaptivePolar
