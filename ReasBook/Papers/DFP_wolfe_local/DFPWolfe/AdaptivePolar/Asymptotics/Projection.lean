/-
Copyright (c) 2026 Zichen Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang
-/
module

public import DFPWolfe.AdaptivePolar.Convergence.Degeneration
public import DFPWolfe.AdaptivePolar.Counterexample
import all DFPWolfe.Support.FixedPolar.SingleStepLimit
import all ReasLib.Optimization.DFP.Polar.General.Normalized
import all ReasLib.LinearAlgebra.Matrix.RealSymmetric2

/-!
# Section 4. Projection distances on the counterexample
-/

@[expose] public section
noncomputable section

open Filter
open scoped Matrix Topology ContDiff

namespace DFPWolfe.AdaptivePolar

open DFP.Polar.General
open DFPWolfe.Support.FixedPolar.SingleStepLimit
open DFP.Polar (polarUnit)

namespace Projection

/-- Helper for eq:planar-distance. Simultaneously rotating the metric,
the gradient and the line preserves the squared projection distance. -/
theorem orthogonal {ι : Type*} [Fintype ι] [DecidableEq ι]
    {R : Matrix ι ι ℝ} (hR : R ∈ Matrix.orthogonalGroup ι ℝ)
    (H : Matrix ι ι ℝ) (g v : ι → ℝ) :
    Q (R * H * R.transpose) (R *ᵥ g) (R *ᵥ v) = Q H g v := by
  simp only [Q, Matrix.conjugate_mulVec_of_mem_orthogonalGroup R H hR,
    Matrix.dotProduct_mulVec_eq_of_mem_orthogonalGroup R hR]

/-- Helper for eq:planar-distance. In the frame of the new point the
residuals satisfy `n ⬝ᵥ w = ρ` with `n = ![1, -z]`. The dual vector of the
optimal residual is a multiple of this normal. -/
theorem radialDistance {Z : Matrix (Fin 2) (Fin 2) ℝ} (hZ : Z.PosDef) (ρ z : ℝ) :
    Q Z⁻¹ (ρ • ![1, 0]) ![z, 1] = ρ ^ 2 / (![1, -z] ⬝ᵥ (Z *ᵥ ![1, -z])) := by
  let g : Fin 2 → ℝ := ρ • ![1, 0]
  let v : Fin 2 → ℝ := ![z, 1]
  let n : Fin 2 → ℝ := ![1, -z]
  have hv : v ≠ 0 := by
    intro h
    exact one_ne_zero (congrFun h 1)
  have hn : n ≠ 0 := by
    intro h
    exact one_ne_zero (congrFun h 0)
  have hω : 0 < v ⬝ᵥ (Z⁻¹ *ᵥ v) := by simpa using hZ.inv.dotProduct_mulVec_pos hv
  have hD : 0 < n ⬝ᵥ (Z *ᵥ n) := by simpa using hZ.dotProduct_mulVec_pos hn
  let t := (g ⬝ᵥ (Z⁻¹ *ᵥ v)) / (v ⬝ᵥ (Z⁻¹ *ᵥ v))
  let q := Z⁻¹ *ᵥ (g - t • v)
  have horth : v ⬝ᵥ q = 0 := by
    simp only [q, t, Matrix.mulVec_sub, Matrix.mulVec_smul, dotProduct_sub, dotProduct_smul,
      smul_eq_mul, div_mul_cancel₀ _ hω.ne', symmetry hZ.inv.isHermitian v g, sub_self]
  have hnormal : q = q 0 • n := by
    simp only [v, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, one_mul] at horth
    ext i
    fin_cases i
    · simp [n]
    · simp [n]
      linarith only [horth]
  have hρ : q 0 * (n ⬝ᵥ (Z *ᵥ n)) = ρ := by
    rw [← smul_eq_mul, ← dotProduct_smul, ← Matrix.mulVec_smul, ← hnormal]
    dsimp only [q]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv Z (isUnit_iff_ne_zero.mpr hZ.det_pos.ne'),
      Matrix.one_mulVec, dotProduct_sub]
    simp [n, g, v, dotProduct, Fin.sum_univ_two, mul_comm]
  have hq : Q Z⁻¹ g v = g ⬝ᵥ q := by
    simp only [Q, q, t, Matrix.mulVec_sub, Matrix.mulVec_smul, dotProduct_sub,
      dotProduct_smul, smul_eq_mul]
    ring
  rw [hq, hnormal, dotProduct_smul, smul_eq_mul]
  have hg : g ⬝ᵥ n = ρ := by simp [g, n, dotProduct, Fin.sum_univ_two]
  rw [hg, (eq_div_iff hD.ne').mpr hρ, div_mul_eq_mul_div, pow_two]

open DFP.Polar (rotationMatrix)
open DFP.Polar.PhysicalRealization

/-- Helper for eq:planar-distance. In the terminal polar frame the old
radial direction has angle `-δ`. -/
private theorem previousRadial (θ δ r : ℝ) :
    WithLp.ofLp (r • polarUnit θ) =
      rotationMatrix (θ + δ) *ᵥ (r • ![Real.cos δ, -Real.sin δ]) := by
  have h : rotationMatrix (θ + δ) * rotationMatrix (-δ) = rotationMatrix θ := by
    rw [← rotation_add, add_neg_cancel_right]
  rw [radial_eq, ← h, ← Matrix.mulVec_mulVec, ← radial_eq]
  congr 1
  ext i
  fin_cases i
  all_goals simp

/-- Helper for eq:planar-distance. The incoming odd secant at the next
even point is a scalar multiple of the vector with polar coordinates
`![(exp t / r - cos δ) / sin δ, 1]`. -/
theorem incomingSecant {θ δ r ρ t : ℝ} (hr : 0 < r) (hs : 0 < Real.sin δ) :
    WithLp.ofLp (ρ • polarUnit (θ + δ) - Real.exp (-t) • ((ρ * r) • polarUnit θ)) =
      rotationMatrix (θ + δ) *ᵥ
        ((Real.exp (-t) * (ρ * r) * Real.sin δ) • ![(Real.exp t / r - Real.cos δ) / Real.sin δ, 1]) := by
  rw [smul_smul, WithLp.ofLp_sub, radial_eq, previousRadial θ δ, ← Matrix.mulVec_sub]
  congr 1
  ext i
  fin_cases i
  · simp [Real.exp_neg]
    field_simp [Real.exp_pos t]
  · simp

/-- Helper for eq:planar-distance. Exact distance in the terminal frame
for one returning step with incoming multiplier `exp (-t)`. -/
theorem returningDistance {Z : Matrix (Fin 2) (Fin 2) ℝ} (hZ : Z.PosDef)
    {θ δ r ρ t : ℝ} (hr : 0 < r) (hρ : 0 < ρ) (hs : 0 < Real.sin δ) :
    let R := rotationMatrix (θ + δ)
    let g := ρ • polarUnit (θ + δ)
    let z := (Real.exp t / r - Real.cos δ) / Real.sin δ
    Q (R * Z⁻¹ * R.transpose) g.ofLp
      (g - Real.exp (-t) • ((ρ * r) • polarUnit θ)).ofLp =
        ρ ^ 2 / (![1, -z] ⬝ᵥ (Z *ᵥ ![1, -z])) := by
  have hp := mul_pos (mul_pos (Real.exp_pos (-t)) (mul_pos hρ hr)) hs
  dsimp only
  rw [incomingSecant hr hs, radial_eq, orthogonal (rotation_orthogonal _), scale _ _ _ hp.ne',
    radialDistance hZ]

end Projection

namespace Reference

open RadiusBounds (radiusAtSlope)

variable (p : Reference)

/-- Helper for eq:planar-distance. The slope of the incoming secant in
the next even frame, multiplied by the next scale. Canceling the scale
in the sine gives a smooth extension to zero. -/
def scaledSecant (x u : ℝ × ℝ) : ℝ :=
  let a := p.secondTurn
  let r := radiusAtSlope a u.1 (Normalized.slope (p.oddOutput x u))
  p.scaleRatio x u * ((Real.exp u.2 / r - Real.cos (a * u.1)) / (a * Real.sinc (a * u.1)))

/-- Helper for eq:planar-distance. The ratio of the actual terminal
distance to its leading term `ρ² τ² / γ` at the new even boundary. -/
def projectionFactor (x u : ℝ × ℝ) : ℝ :=
  let y := p.rescaled (p.output x u)
  let b := p.scaledSecant x u
  p.γ / (p.γ - 2 * y.1 * b + y.2 * b ^ 2)

/-- Helper for eq:planar-distance. On the zero-scale slice the radial
ratio is identically one, including at nonzero amplitude. -/
private theorem scaledSecantSlice (x : ℝ × ℝ) (t : ℝ) :
    p.scaledSecant x (0, t) = p.scaleRatio x (0, t) * ((Real.exp t - 1) / p.secondTurn) := by
  simp only [scaledSecant, RadiusBounds.radiusAtSlope_def, mul_zero, zero_mul,
    Real.cos_zero, Real.sinc_zero, add_zero, div_one, mul_one]

/-- Helper for eq:planar-distance. The scaled incoming slope vanishes at
the reference parameters for every incoming state. -/
theorem scaledSecant_zero (x : ℝ × ℝ) : p.scaledSecant x 0 = 0 := by
  have h := p.scaledSecantSlice x 0
  rw [Real.exp_zero, sub_self, zero_div, mul_zero] at h
  exact h

/-- Helper for eq:planar-distance. The reference value of the projection
factor is independent of the incoming free entries. -/
theorem projectionFactor_zero (x : ℝ × ℝ) : p.projectionFactor x 0 = 1 := by
  simp only [projectionFactor, scaledSecant_zero, mul_zero, sub_zero, zero_pow two_ne_zero,
    add_zero, div_self p.gamma_pos.ne']

/-- Helper for eq:planar-distance. The incoming slope is jointly analytic
near the even reference after removal of the sine singularity. -/
private theorem scaledSecantAnalytic :
    AnalyticAt ℝ (Function.uncurry p.scaledSecant) (p.center, 0) := by
  have hc : 0 < p.center.1 := mul_pos p.gamma_pos (p.odd_pos.trans p.lt)
  have hC : (p.oddOutput p.center 0).2.1 ≠ 0 := by
    rw [p.oddOutput_zero, cycleState_apply]
    exact (mul_pos p.gamma_pos p.odd_pos).ne'
  have hq := RadiusBounds.slopeAlong_analyticAt (p.oddOutput_analytic hc p.firstTurn_pos) hC
  have hs : AnalyticAt ℝ (fun z : (ℝ × ℝ) × ℝ × ℝ ↦ z.2.1) (p.center, 0) :=
    analyticAt_fst.comp analyticAt_snd
  have ht : AnalyticAt ℝ (fun z : (ℝ × ℝ) × ℝ × ℝ ↦ z.2.2) (p.center, 0) :=
    analyticAt_snd.comp analyticAt_snd
  have ha : AnalyticAt ℝ (fun _ : (ℝ × ℝ) × ℝ × ℝ ↦ p.secondTurn) (p.center, 0) :=
    analyticAt_const
  have hδ := ha.mul hs
  have hcos := Real.analyticAt_cos.comp hδ
  have hsin := Real.analyticAt_sin.comp hδ
  have hzero : p.secondTurn * (0 : ℝ) = 0 := mul_zero _
  have hsinc := Normalized.analyticAt_sinc_zero.comp_of_eq hδ hzero
  have hr := hcos.add ((hs.mul hq).mul hsin)
  unfold Function.uncurry scaledSecant
  simp only [RadiusBounds.radiusAtSlope_def]
  refine p.scaleRatioAnalytic.mul (((ht.rexp'.div hr ?_).sub hcos).div
    (ha.mul hsinc) ?_)
  · simp only [Pi.add_apply, Pi.mul_apply, Function.comp_apply, Prod.fst_zero, mul_zero,
      Real.cos_zero, zero_mul, add_zero, ne_eq, one_ne_zero, not_false_eq_true]
  · simp only [Prod.fst_zero, mul_zero, Real.sinc_zero, mul_one]
    exact p.return_pos.ne'

/-- Helper for eq:planar-distance. Both free entries after restoration of
the first diagonal vary analytically at the reference. -/
private theorem rescaledAnalytic :
    AnalyticAt ℝ (fun z : (ℝ × ℝ) × ℝ × ℝ ↦ p.rescaled (p.output z.1 z.2)) (p.center, 0) := by
  have hc : 0 < p.center.1 := mul_pos p.gamma_pos (p.odd_pos.trans p.lt)
  have hy := analyticAt_snd.comp (p.output_analytic hc p.firstTurn_pos)
  simp only [rescaled, div_eq_mul_inv]
  exact ((analyticAt_fst.comp hy).mul p.scaleRatioAnalytic).prod (analyticAt_snd.comp hy)

/-- Helper for eq:planar-distance. The normalized squared distance is
analytic because the limiting denominator is `γ > 0`. -/
private theorem projectionFactorAnalytic :
    AnalyticAt ℝ (Function.uncurry p.projectionFactor) (p.center, 0) := by
  have hb := p.scaledSecantAnalytic
  have h₁ := analyticAt_fst.comp p.rescaledAnalytic
  have h₂ := analyticAt_snd.comp p.rescaledAnalytic
  refine analyticAt_const.div ((analyticAt_const.sub ((analyticAt_const.mul h₁).mul hb)).add
    (h₂.mul (hb.pow 2))) ?_
  simp only [scaledSecant_zero, mul_zero, sub_zero, zero_pow two_ne_zero,
    add_zero]
  exact p.gamma_pos.ne'

/-- Helper for eq:planar-distance. The leading slope of the incoming
secant is the reciprocal of the second normalized turn. -/
private theorem scaledSecantDerivative :
    HasDerivAt (fun t : ℝ ↦ p.scaledSecant p.center (0, t)) (1 / p.secondTurn) 0 := by
  have h := p.scaleRatioDerivative.mul
    (((Real.hasDerivAt_exp 0).sub_const 1).div_const p.secondTurn)
  have hz : ((0, 0) : ℝ × ℝ) = 0 := rfl
  rw [hz, scaleRatio_zero, Real.exp_zero, sub_self, zero_div, mul_zero, one_mul, zero_add] at h
  simp only [scaledSecantSlice]
  exact h

/-- Helper for eq:planar-distance. At zero slope the derivative of the
normal quadratic form depends only on the limiting off-diagonal and the
derivative of the slope. -/
private theorem projectionFactorDerivative :
    HasDerivAt (fun t : ℝ ↦ p.projectionFactor p.center (0, t)) (2 * p.e / p.secondTurn) 0 := by
  let y := fun t : ℝ ↦ p.rescaled (p.output p.center (0, t))
  let b := fun t : ℝ ↦ p.scaledSecant p.center (0, t)
  let D := fun t : ℝ ↦ p.γ - 2 * (y t).1 * b t + (y t).2 * b t ^ 2
  have hy : DifferentiableAt ℝ y 0 :=
    p.rescaledAnalytic.differentiableAt.comp 0 (f := fun t : ℝ ↦ (p.center, ((0, t) : ℝ × ℝ)))
      ((differentiableAt_const p.center).prodMk
        ((differentiableAt_const (0 : ℝ)).prodMk differentiableAt_id))
  have hz : ((0, 0) : ℝ × ℝ) = 0 := rfl
  have hy₀ : (y 0).1 = p.γ * p.e := by
    simp only [y, hz, output_zero, rescaled, dilation, div_self p.gamma_pos.ne', Real.sqrt_one,
      div_one, center]
  have hb : HasDerivAt b (1 / p.secondTurn) 0 := p.scaledSecantDerivative
  have hb₀ : b 0 = 0 := p.scaledSecant_zero _
  have hD₀ : D 0 = p.γ := by simp only [D, hb₀, mul_zero, zero_pow two_ne_zero, sub_zero, add_zero]
  have hD : HasDerivAt D (-(2 * (p.γ * p.e) * (1 / p.secondTurn))) 0 := by
    have h := (((hy.fst.hasDerivAt.const_mul 2).mul hb).const_sub p.γ).add
      (hy.snd.hasDerivAt.mul (hb.pow 2))
    simp only [Pi.pow_apply, hb₀, hy₀, mul_zero, zero_add, zero_pow two_ne_zero, Nat.reduceSub, pow_one,
      zero_mul, add_zero] at h
    exact h
  have hd := (hasDerivAt_const 0 p.γ).div hD (hD₀.trans_ne p.gamma_pos.ne')
  have he : (0 * p.γ - p.γ * -(2 * (p.γ * p.e) * (1 / p.secondTurn))) / p.γ ^ 2 =
      2 * p.e / p.secondTurn := by
    have ha : 0 < p.secondTurn := p.return_pos
    field_simp [p.gamma_pos.ne']
    ring
  rw [hD₀, he] at hd
  exact hd

/-- Helper for eq:planar-distance. The first-order correction in the
distance at the outgoing even boundary, in incoming scale variables.
The quadratic remainder is uniform in the starting scale and cycle. -/
theorem projectionFactorExpansion {β : ℝ} (hβ : 0 < β) (hβ' : β < 1) :
    ∃ C > 0, ∃ ε > 0, ∀ τ : ℝ, 0 < τ → τ < ε → ∀ j,
      let z := p.orbit β τ j
      |p.projectionFactor z.2 (inputs β z.1) - 1 -
        z.1 ^ (1 + β) * (2 * p.e / p.secondTurn)| ≤ C * z.1 ^ 2 := by
  have he (s : ℝ) : p.projectionFactor p.center (-s, 0) = p.projectionFactor p.center (s, 0) := by
    simp only [projectionFactor, scaledSecant, scaleRatio, output, oddOutput,
      Normalized.stage_neg, RadiusBounds.radiusAtSlope_def, mul_neg, neg_mul, neg_neg,
      Real.sinc_neg, Real.cos_neg, Real.sin_neg]
  exact p.uniformExpansion p.projectionFactorAnalytic.contDiffAt p.projectionFactor_zero
    he p.projectionFactorDerivative hβ hβ'

end Reference

namespace Adaptive

open Reference

variable {p : Reference} {a₀ A₀ c₁ c₂ β τ κ : ℝ}

/-- Helper for eq:planar-distance. The actual projection distance `Q₂ⱼ`
of the adaptive data, defined for use at positive cycle indices. -/
def evenDistance (p : Reference) (β τ : ℝ) (j : ℕ) : ℝ :=
  let g := gradients p β τ
  Projection.Q (inverseHessian p β τ (2 * j)) (g (2 * j)).ofLp
    (g (2 * j) - g (2 * j - 1)).ofLp

/-- Helper for eq:planar-distance. The analytic extension of the slope
equals the physical secant slope times the new scale. -/
theorem Data.scaledSecant_eq (d : Data p a₀ A₀ c₁ c₂ β τ κ) (j : ℕ) :
    let z := p.orbit β τ j
    let δ := turn p β τ (2 * j + 1)
    let r := factor p β τ (2 * j + 1)
    p.scaledSecant z.2 (inputs β z.1) =
      (p.orbit β τ (j + 1)).1 * ((Real.exp (z.1 ^ (1 + β)) / r - Real.cos δ) / Real.sin δ) := by
  intro z δ r
  have hs : 0 < z.1 := by
    simpa only [b, Nat.mul_div_cancel_left _ Nat.zero_lt_two] using d.positive (2 * j)
  have hr : r = RadiusBounds.radiusAtSlope p.secondTurn z.1
      (Normalized.slope (p.oddOutput z.2 (inputs β z.1))) := by
    simp only [r, factor, matrix, turn, DFP.twoStepSequence_odd, oddMatrix,
      DFP.Polar.radiusRatioOf_def, rawSlope, RadiusBounds.radiusAtSlope_def, z]
  have hδ : δ = p.secondTurn * z.1 := DFP.twoStepSequence_odd _ _ _
  have he : Real.sin δ = z.1 * (p.secondTurn * Real.sinc δ) := by
    rw [← RadiusBounds.mul_sinc_eq_sin, ← mul_assoc, mul_comm z.1, ← hδ]
  dsimp only [scaledSecant, z]
  rw [← p.scaleRatio_eq j hs, he, hδ, hr]
  dsimp only [inputs, z]
  rw [div_mul_div_comm, ← mul_div_assoc]

/-- Helper for eq:planar-distance. Undoing the diagonal normalization
in the dual quadratic form replaces `z` by `s z`. -/
private theorem normalizedNormal (X : State) {s : ℝ} (hs : 0 < s) (ρ z : ℝ) :
    ρ ^ 2 / (![1, -z] ⬝ᵥ (rawMatrix X s *ᵥ ![1, -z])) =
      ρ ^ 2 * s ^ 2 / (X.1 - 2 * X.2.1 * (s * z) + X.2.2 * (s * z) ^ 2) := by
  rw [← mul_div_mul_right _ _ (sq_pos_of_pos hs).ne', rawEntries]
  congr 1
  simp [RealSymmetric2.matrix_eq, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  field_simp
  ring

/-- Helper for eq:planar-distance. The terminal metric and the preceding
physical secant give the normal quadratic form in the rotated even frame. -/
theorem Data.evenDistance_polar (d : Data p a₀ A₀ c₁ c₂ β τ κ) (j : ℕ) :
    let k := 2 * j + 1
    let δ := turn p β τ k
    let z := (Real.exp ((p.orbit β τ j).1 ^ (1 + β)) / factor p β τ k - Real.cos δ) / Real.sin δ
    evenDistance p β τ (j + 1) =
      radius p β τ (2 * (j + 1)) ^ 2 /
        (![1, -z] ⬝ᵥ (matrix p β τ (2 * (j + 1)) *ᵥ ![1, -z])) := by
  intro k δ z
  have hi : 2 * (j + 1) = k + 1 := by
    unfold k
    omega
  have he : multiplier p β τ (k + 1) = 1 := by
    rw [← hi, multiplier, DFP.twoStepSequence_even]
  have ho : multiplier p β τ k = Real.exp (-((p.orbit β τ j).1 ^ (1 + β))) :=
    DFP.twoStepSequence_odd _ _ _
  obtain ⟨_, _, ha, ha', hr, _⟩ := d.feasible k
  have hρ := zero_lt_one.trans (d.outside (k + 1))
  have hsin := Real.sin_pos_of_pos_of_lt_pi ha ha'
  simp only [evenDistance, hi, Nat.add_sub_cancel, inverseHessian, gradients, he, one_smul, ho,
    point, Geometry.point_def, angle_succ p β τ k, ← d.radialStep k]
  exact Projection.returningDistance (d.feasible (k + 1)).1 hr hρ hsin

/-- Helper for eq:planar-distance. The exact physical projection distance
is a leading radial and scale factor times the analytic correction. -/
theorem Data.evenDistance_eq (d : Data p a₀ A₀ c₁ c₂ β τ κ) (j : ℕ) :
    let z := p.orbit β τ j
    let s := (p.orbit β τ (j + 1)).1
    evenDistance p β τ (j + 1) =
      radius p β τ (2 * (j + 1)) ^ 2 * s ^ 2 / p.γ *
        p.projectionFactor z.2 (inputs β z.1) := by
  have hs : 0 < (p.orbit β τ (j + 1)).1 := by
    simpa only [b, Nat.mul_div_cancel_left _ Nat.zero_lt_two] using d.positive (2 * (j + 1))
  have hmat : matrix p β τ (2 * (j + 1)) =
      rawMatrix (p.γ, (p.orbit β τ (j + 1)).2) (p.orbit β τ (j + 1)).1 :=
    DFP.twoStepSequence_even _ _ _
  dsimp only
  rw [d.evenDistance_polar j, hmat, normalizedNormal _ hs, ← d.scaledSecant_eq j]
  dsimp only [projectionFactor]
  rw [← mul_div_assoc, div_mul_cancel₀ _ p.gamma_pos.ne']
  rfl

/-- Helper for eq:planar-ratio. For a bounded clock increment the
amplitude changes by at most `L` times its square. -/
private theorem amplitudeDrop {s u L : ℝ} (hβ : 0 < β) (hs : 0 < s) (hu : 0 < u)
    (hle : u ≤ s) (hincr : clock β u - clock β s ≤ L) :
    |s ^ (1 + β) - u ^ (1 + β)| ≤ L * (s ^ (1 + β)) ^ 2 := by
  have he := add_pos zero_lt_one hβ
  have ht := Real.rpow_pos_of_pos hs (1 + β)
  have hv := Real.rpow_pos_of_pos hu (1 + β)
  have h := Real.rpow_le_rpow hu.le hle he.le
  have hL : 0 ≤ L := (sub_nonneg.mpr ((inv_le_inv₀ ht hv).mpr h)).trans hincr
  have hp := mul_le_mul_of_nonneg_right hincr (mul_pos ht hv).le
  rw [clock, clock, sub_mul, mul_left_comm, inv_mul_cancel₀ hv.ne', mul_one,
    ← mul_assoc, inv_mul_cancel₀ ht.ne', one_mul] at hp
  rw [abs_of_nonneg (sub_nonneg.mpr h), pow_two]
  exact hp.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h ht.le) hL)

/-- Helper for eq:planar-ratio. A linear expansion in a slowly varying
amplitude gives a second-order bound for successive ratios. -/
private theorem correctionRatio {s t u P P' A C L : ℝ} (hA : 0 < A) (hP : 1 / 2 ≤ P)
    (ht : |t - u| ≤ L * s ^ 2) (hp : |P - 1 - t * A| ≤ C * s ^ 2)
    (hp' : |P' - 1 - u * A| ≤ C * s ^ 2) :
    |P' / P - 1| ≤ 2 * (2 * C + L * A) * s ^ 2 := by
  have hpos := (half_pos zero_lt_one).trans_le hP
  have h := mul_le_mul_of_nonneg_right ht hA.le
  rw [← abs_of_pos hA, ← abs_mul] at h
  rw [abs_of_pos hA] at h
  have hdiff : |P' - P| ≤ (2 * C + L * A) * s ^ 2 := by
    obtain ⟨hu, hv⟩ := abs_le.mp h
    obtain ⟨hx, hy⟩ := abs_le.mp hp
    obtain ⟨hx', hy'⟩ := abs_le.mp hp'
    apply abs_le.mpr
    constructor
    · linarith only [hv, hy, hx']
    · linarith only [hu, hx, hy']
  rw [div_sub_one hpos.ne', abs_div, abs_of_pos hpos]
  apply (div_le_div₀ ((abs_nonneg _).trans hdiff) hdiff (half_pos zero_lt_one) hP).trans
  apply le_of_eq
  ring

/-- Helper for eq:planar-ratio. Squaring the scale gives twice its drift.
A radial ratio and a correction ratio within quadratic errors of one do
not change this coefficient. -/
private theorem productRatioError {a r v D s t L K R P : ℝ}
    (ha : a ∈ Set.Icc 0 1) (hr : r ∈ Set.Icc 0 1) (ha' : |a - 1| ≤ L * s)
    (hd : |a - 1 + D * t| ≤ K * s ^ 2)
    (hr' : |r - 1| ≤ R * s ^ 2) (hv : |v - 1| ≤ P * s ^ 2) :
    |1 - a ^ 2 * r ^ 2 * v - 2 * D * t| ≤ (L ^ 2 + 2 * K + 2 * R + P) * s ^ 2 := by
  have hsq := sq_le_sq' (abs_le.mp ha').1 (abs_le.mp ha').2
  rw [mul_pow] at hsq
  have hfirst : |1 - a ^ 2 - 2 * D * t| ≤ (L ^ 2 + 2 * K) * s ^ 2 := by
    obtain ⟨hl, hu⟩ := abs_le.mp hd
    apply abs_le.mpr
    constructor
    · linarith only [hu, hsq]
    · linarith only [hl, sq_nonneg (a - 1), mul_nonneg (sq_nonneg L) (sq_nonneg s)]
  have hr₂ := pow_le_one₀ hr.1 hr.2 (n := 2)
  have ha₂ := pow_le_one₀ ha.1 ha.2 (n := 2)
  have hrad : |1 - r ^ 2| ≤ 2 * R * s ^ 2 := by
    rw [abs_of_nonneg (sub_nonneg.mpr hr₂)]
    linarith only [(abs_le.mp hr').1, sq_nonneg (r - 1)]
  have he : 1 - a ^ 2 * r ^ 2 * v - 2 * D * t =
      (1 - a ^ 2 - 2 * D * t) + a ^ 2 * ((1 - r ^ 2) + r ^ 2 * (1 - v)) := by ring
  rw [he, add_mul, add_mul, add_assoc ((L ^ 2 + 2 * K) * s ^ 2)]
  apply (abs_add_le _ _).trans
  refine add_le_add hfirst ?_
  rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
  apply (mul_le_of_le_one_left (abs_nonneg _) ha₂).trans
  apply (abs_add_le _ _).trans
  refine add_le_add hrad ?_
  rw [abs_mul, abs_of_nonneg (sq_nonneg _), abs_sub_comm]
  exact (mul_le_of_le_one_left (abs_nonneg _) hr₂).trans hv

/-- Helper for eq:planar-distance. Squared projection distance divided by
its predicted leading term, using the scale of the same even iterate. -/
def normalizedDistance (p : Reference) (β τ : ℝ) (j : ℕ) : ℝ :=
  evenDistance p β τ j / (radius p β τ (2 * j) ^ 2 * (p.orbit β τ j).1 ^ 2 / p.γ)

/-- Helper for eq:planar-distance. The leading radial factor is nonzero
at every even iterate. -/
private theorem Data.leadingPos (d : Data p a₀ A₀ c₁ c₂ β τ κ) (j : ℕ) :
    0 < radius p β τ (2 * j) ^ 2 * (p.orbit β τ j).1 ^ 2 / p.γ := by
  have hs : 0 < (p.orbit β τ j).1 := by
    simpa only [b, Nat.mul_div_cancel_left _ Nat.zero_lt_two] using d.positive (2 * j)
  exact div_pos (mul_pos (sq_pos_of_pos (zero_lt_one.trans (d.outside _))) (sq_pos_of_pos hs))
    p.gamma_pos

/-- Helper for eq:planar-distance. The normalized distance is the
analytic correction from the preceding cycle. -/
theorem Data.normalizedDistance_eq (d : Data p a₀ A₀ c₁ c₂ β τ κ) (j : ℕ) :
    let z := p.orbit β τ j
    normalizedDistance p β τ (j + 1) = p.projectionFactor z.2 (inputs β z.1) := by
  rw [normalizedDistance, d.evenDistance_eq j, mul_div_cancel_left₀ _ (d.leadingPos _).ne']

/-- Helper for eq:planar-ratio. The quotient of distances at consecutive
even points splits into three ratios with different orders of variation. -/
theorem Data.distanceRatio (d : Data p a₀ A₀ c₁ c₂ β τ κ) (j : ℕ) :
    evenDistance p β τ (j + 1) / evenDistance p β τ j =
      ((p.orbit β τ (j + 1)).1 / (p.orbit β τ j).1) ^ 2 *
        (radius p β τ (2 * (j + 1)) / radius p β τ (2 * j)) ^ 2 *
        (normalizedDistance p β τ (j + 1) / normalizedDistance p β τ j) := by
  have h (k) : evenDistance p β τ k =
      radius p β τ (2 * k) ^ 2 * (p.orbit β τ k).1 ^ 2 / p.γ * normalizedDistance p β τ k := by
    rw [normalizedDistance, mul_div_cancel₀ _ (d.leadingPos k).ne']
  rw [h (j + 1), h j, ← div_mul_div_comm, div_div_div_cancel_right₀ p.gamma_pos.ne',
    ← div_mul_div_comm, div_pow, div_pow, mul_comm ((p.orbit β τ (j + 1)).1 ^ 2 / _)]

/-- Helper for eq:general-radius-step-orders. The radial decrease at
every single step is bounded above and below by multiples of `bₖ²`. -/
theorem Data.radiusDrop (d : Data p a₀ A₀ c₁ c₂ β τ κ) (ha : 0 < a₀) (k : ℕ) :
    b p β τ k ^ 2 / a₀ ≤ radius p β τ k - radius p β τ (k + 1) ∧
      radius p β τ k - radius p β τ (k + 1) ≤ 2 * A₀ * b p β τ k ^ 2 := by
  have hl : b p β τ k ^ 2 / a₀ ≤ factor p β τ k - 1 := (d.margins k).2.2.1
  have hu : factor p β τ k - 1 ≤ A₀ * b p β τ k ^ 2 := (d.margins k).2.2.2.1
  have hn := (div_nonneg (sq_nonneg _) ha.le).trans hl
  have he : radius p β τ k - radius p β τ (k + 1) =
      (factor p β τ k - 1) * radius p β τ (k + 1) := by
    rw [d.balance k, sub_mul, one_mul]
  rw [he]
  constructor
  · exact hl.trans (le_mul_of_one_le_right hn (d.outside _).le)
  · rw [mul_assoc, mul_comm 2]
    exact (mul_le_mul_of_nonneg_left (d.bounded _) hn).trans (mul_le_mul_of_nonneg_right hu zero_le_two)

/-- Helper for eq:planar-ratio. Over a cycle the relative radius change
is quadratic in the common scale. -/
private theorem Data.cycleRadiusRatio (d : Data p a₀ A₀ c₁ c₂ β τ κ) (ha : 0 < a₀) (j : ℕ) :
    let r := radius p β τ (2 * (j + 1)) / radius p β τ (2 * j)
    r ∈ Set.Icc (0 : ℝ) 1 ∧ |r - 1| ≤ 4 * A₀ * (p.orbit β τ j).1 ^ 2 := by
  intro r
  have hp := zero_lt_one.trans (d.outside (2 * j))
  have hr := (d.decreasing ha).antitone (Nat.mul_le_mul_left 2 (Nat.le_succ j))
  have hu : r ≤ 1 := (div_le_one hp).mpr hr
  have he := (d.radiusDrop ha (2 * j)).2
  have ho := (d.radiusDrop ha (2 * j + 1)).2
  have hi : (2 * j + 1) / 2 = j := by omega
  have hj : 2 * j + 1 + 1 = 2 * (j + 1) := by omega
  simp only [b, Nat.mul_div_cancel_left _ Nat.zero_lt_two, hi, hj] at he ho
  refine ⟨⟨(div_pos (zero_lt_one.trans (d.outside _)) hp).le, hu⟩, ?_⟩
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hu)]
  dsimp only [r]
  rw [one_sub_div hp.ne']
  apply (div_le_self (sub_nonneg.mpr hr) (d.outside _).le).trans
  linarith only [he, ho]

/-- Helper for eq:scale-asymptotics. On a small tube the scale ratio
lies in `[0,1]` and its defect is at most `L τⱼ`. The change of amplitude
is bounded by `L τⱼ²`. -/
private theorem cycleVariation {B l L : ℝ} (hβ : 0 < β) (hβ' : β < 1)
    (hL : 0 < L) (hτ : τ ≤ 1) (ht : p.Tube β τ B l L) (j : ℕ) :
    let s := (p.orbit β τ j).1
    let u := (p.orbit β τ (j + 1)).1
    u / s ∈ Set.Icc (0 : ℝ) 1 ∧ |u / s - 1| ≤ L * s ∧
      |s ^ (1 + β) - u ^ (1 + β)| ≤ L * s ^ 2 := by
  intro s u
  have hs : 0 < s := ht.pos j
  have hu : 0 < u := ht.pos (j + 1)
  have hle : u ≤ s := ht.decreasing.antitone (Nat.le_succ j)
  have hs' : s ≤ 1 := (ht.decreasing.antitone (Nat.zero_le j)).trans hτ
  have h := scaleDrop hβ hβ' hs hs' hu hle (ht.increment j)
  have hv := (div_le_one hs).mpr hle
  refine ⟨⟨(div_pos hu hs).le, hv⟩, ?_, ?_⟩
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hv), one_sub_div hs.ne',
      div_le_iff₀ hs, mul_assoc, ← pow_two]
    exact h
  · apply (amplitudeDrop hβ hs hu hle (ht.increment j)).trans
    have hm := (amplitudeBounds hs hs' hβ hβ').2
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.rpow_nonneg hs.le _) hm 2) hL.le

/-- Helper for eq:planar-distance. The expansion at every positive even
cycle index uses its own amplitude and scale, uniformly in the initial
scale. In particular the denominator of the relative change stays away
from zero after normalization. -/
theorem distanceExpansion (p : Reference) (hβ : 0 < β) (hβ' : β < 1) :
    ∃ C > 0, ∃ ε > 0, ∀ τ : ℝ, 0 < τ → τ < ε →
      ∀ {a₀ A₀ c₁ c₂ κ : ℝ}, Data p a₀ A₀ c₁ c₂ β τ κ → ∀ j, 0 < j →
        let s := (p.orbit β τ j).1
        1 / 2 ≤ normalizedDistance p β τ j ∧
          |normalizedDistance p β τ j - 1 - s ^ (1 + β) * (2 * p.e / p.secondTurn)| ≤ C * s ^ 2 := by
  obtain ⟨C, hC, ε, hε, hp⟩ := p.projectionFactorExpansion hβ hβ'
  obtain ⟨_, _, _, _, L, hL, δ, hδ, ht⟩ := p.existsTube hβ hβ'
  let A := 2 * p.e / p.secondTurn
  have hA : 0 < A := div_pos (mul_pos zero_lt_two (p.odd_pos.trans p.lt)) p.return_pos
  have hM : 0 < 4 * (C + L * A) := by positivity
  have hη : 0 < min ε (min δ (min 1 (min ((1 / 2) / L) ((1 / 2) / C)))) := by positivity
  refine ⟨_, hM, _, hη, ?_⟩
  intro τ hτ hs a₀ A₀ c₁ c₂ κ d j hj
  obtain ⟨he, h⟩ := lt_min_iff.mp hs
  obtain ⟨hδ', h⟩ := lt_min_iff.mp h
  obtain ⟨hτ₁, hL', hC'⟩ := (lt_min_iff.mp h).imp_right lt_min_iff.mp
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  let s := (p.orbit β τ j).1
  let u := (p.orbit β τ (j + 1)).1
  have tube := ht τ hτ hδ'
  have hpos : 0 < s := tube.pos j
  have hu : 0 < u := tube.pos (j + 1)
  have hle : s ≤ τ := tube.decreasing.antitone (Nat.zero_le j)
  obtain ⟨_, hratio, hdrop⟩ := cycleVariation hβ hβ' hL hτ₁.le tube j
  have hl : L * s ≤ 1 / 2 := (le_div_iff₀' hL).mp (hle.trans hL'.le)
  have hhalf : 1 / 2 ≤ u / s := by linarith only [(abs_le.mp hratio).1, hl]
  have hsu : s ≤ 2 * u := by linarith only [(le_div_iff₀ hpos).mp hhalf]
  have hc : C * s ^ 2 ≤ 1 / 2 :=
    (le_div_iff₀' hC).mp ((sq_le hpos.le (hle.trans hτ₁.le)).trans (hle.trans hC'.le))
  have hcorr := hp τ hτ he j
  have herr : |normalizedDistance p β τ (j + 1) - 1 - s ^ (1 + β) * A| ≤ C * s ^ 2 := by
    rw [d.normalizedDistance_eq j]
    exact hcorr
  constructor
  · have hn := mul_nonneg (Real.rpow_nonneg hpos.le (1 + β)) hA.le
    linarith only [(abs_le.mp herr).1, hn, hc]
  · have hshift := mul_le_mul_of_nonneg_right hdrop hA.le
    have hsq := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hpos.le hsu 2) (add_pos hC (mul_pos hL hA)).le
    have hsplit : normalizedDistance p β τ (j + 1) - 1 - u ^ (1 + β) * A =
        normalizedDistance p β τ (j + 1) - 1 - s ^ (1 + β) * A +
          (s ^ (1 + β) - u ^ (1 + β)) * A := by ring
    rw [hsplit]
    apply (abs_add_le _ _).trans
    rw [abs_mul, abs_of_pos hA]
    linarith only [herr, hshift, hsq]

/-- Helper for eq:planar-ratio. On the adaptive examples the two-step
relative drop has leading term `2 (D / γ) tⱼ`, with a uniform quadratic
scale remainder for every positive cycle index. -/
theorem distanceRatioExpansion (p : Reference) (hβ : 0 < β) (hβ' : β < 1)
    (ha : 0 < a₀) (hA : 0 < A₀) :
    ∃ C > 0, ∃ ε > 0, ∀ τ : ℝ, 0 < τ → τ < ε →
      ∀ {c₁ c₂ κ : ℝ}, Data p a₀ A₀ c₁ c₂ β τ κ → ∀ j, 0 < j →
        let s := (p.orbit β τ j).1
        |1 - evenDistance p β τ (j + 1) / evenDistance p β τ j -
          2 * (p.drift p.center / p.γ) * s ^ (1 + β)| ≤ C * s ^ 2 := by
  obtain ⟨C, hC, ε, hε, hp⟩ := distanceExpansion p hβ hβ'
  obtain ⟨K, hK, η, hη, hd⟩ := p.scaleExpansion hβ hβ'
  obtain ⟨_, _, _, _, L, hL, δ, hδ, ht⟩ := p.existsTube hβ hβ'
  let A := 2 * p.e / p.secondTurn
  have hA' : 0 < A := div_pos (mul_pos zero_lt_two (p.odd_pos.trans p.lt)) p.return_pos
  have hM : 0 < L ^ 2 + 2 * K + 2 * (4 * A₀) + 2 * (2 * C + L * A) := by positivity
  refine ⟨_, hM, min ε (min η (min δ 1)), lt_min hε (lt_min hη (lt_min hδ zero_lt_one)), ?_⟩
  intro τ hτ hs c₁ c₂ κ d j hj
  obtain ⟨he, h⟩ := lt_min_iff.mp hs
  obtain ⟨hη', hδ', hτ'⟩ := (lt_min_iff.mp h).imp_right lt_min_iff.mp
  have tube := ht τ hτ hδ'
  obtain ⟨hu, hu', hv⟩ := cycleVariation hβ hβ' hL hτ'.le tube j
  obtain ⟨hr, hr'⟩ := d.cycleRadiusRatio ha j
  obtain ⟨hl, hc⟩ := hp τ hτ he d j hj
  have hc' := (hp τ hτ he d (j + 1) (Nat.succ_pos j)).2
  have hsq := pow_le_pow_left₀ (tube.pos (j + 1)).le (tube.decreasing.antitone (Nat.le_succ j)) 2
  have hcorr := correctionRatio hA' hl hv hc (hc'.trans (mul_le_mul_of_nonneg_left hsq hC.le))
  dsimp only
  rw [d.distanceRatio j]
  exact productRatioError hu hr hu' (hd τ hτ hη' j) hr' hcorr

/-- Helper for eq:planar-ratio. A quantity of the form `A tⱼ + O(τⱼ²)`
has the same scaled limit as `A tⱼ`, since `β < 1`. -/
private theorem indexLimit {s f : ℕ → ℝ} {T A C : ℝ} (hβ : β < 1)
    (hs : ∀ j, 0 < s j) (ht : Tendsto s atTop (𝓝 0))
    (hT : Tendsto (fun j : ℕ ↦ (j : ℝ) * s j ^ (1 + β)) atTop (𝓝 T))
    (hf : ∀ j, 0 < j → |f j - A * s j ^ (1 + β)| ≤ C * s j ^ 2) :
    Tendsto (fun j : ℕ ↦ (j : ℝ) * f j) atTop (𝓝 (T * A)) := by
  have hq : Tendsto (fun j : ℕ ↦ (j : ℝ) * s j ^ 2) atTop (𝓝 0) := by
    have h := hT.mul (ht.rpow_const_nhds_zero (sub_pos.mpr hβ))
    rw [mul_zero] at h
    have he : 1 + β + (1 - β) = 2 := by ring
    apply h.congr'
    filter_upwards with j
    rw [mul_assoc, ← Real.rpow_add (hs j), he, Real.rpow_two]
  have hr : Tendsto (fun j : ℕ ↦ (j : ℝ) * (f j - A * s j ^ (1 + β))) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have hC := hq.const_mul C
    rw [mul_zero] at hC
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hC
    filter_upwards [eventually_gt_atTop 0] with j hj
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Nat.cast_nonneg j), mul_left_comm C]
    exact mul_le_mul_of_nonneg_left (hf j hj) (Nat.cast_nonneg j)
  have h := hr.add (hT.mul_const A)
  rw [zero_add] at h
  apply h.congr'
  filter_upwards with j
  ring

/-- Helper for eq:planar-ratio. A sequence with a nonzero limit after
multiplication by its index is asymptotic to a harmonic term and cannot
be summable. -/
theorem harmonicTail {f : ℕ → ℝ} {c : ℝ} (hc : 0 < c)
    (h : Tendsto (fun j : ℕ ↦ (j : ℝ) * f j) atTop (𝓝 c)) :
    Asymptotics.IsEquivalent atTop f (fun j : ℕ ↦ c / j) ∧ ¬ Summable f := by
  have he : Asymptotics.IsEquivalent atTop f (fun j : ℕ ↦ c / j) := by
    apply Asymptotics.isEquivalent_of_tendsto_one
    have ht := h.div_const c
    rw [div_self hc.ne'] at ht
    apply ht.congr'
    filter_upwards with j
    rw [Pi.div_apply, div_div_eq_mul_div, mul_comm]
  refine ⟨he, ?_⟩
  rw [← Nat.cofinite_eq_atTop] at he
  intro hsum
  have hdiv := he.summable_iff.mp hsum
  simp only [div_eq_mul_inv] at hdiv
  exact Real.not_summable_natCast_inv ((summable_mul_left_iff hc.ne').mp hdiv)

/-- Helper for eq:planar-distance. Along the actual adaptive orbit the
squared distance is equivalent to the radial leading term and vanishes. -/
theorem distanceLimit (p : Reference) (hβ : 0 < β) (hβ' : β < 1) :
    ∃ ε > 0, ∀ τ : ℝ, 0 < τ → τ < ε →
      ∀ {a₀ A₀ c₁ c₂ κ : ℝ}, Data p a₀ A₀ c₁ c₂ β τ κ →
        Asymptotics.IsEquivalent atTop (evenDistance p β τ)
          (fun j ↦ radius p β τ (2 * j) ^ 2 * (p.orbit β τ j).1 ^ 2 / p.γ) ∧
        Tendsto (evenDistance p β τ) atTop (𝓝 0) := by
  obtain ⟨C, _, ε, hε, hp⟩ := distanceExpansion p hβ hβ'
  refine ⟨ε, hε, ?_⟩
  intro τ hτ hs a₀ A₀ c₁ c₂ κ d
  have ht : Tendsto (fun j ↦ (p.orbit β τ j).1) atTop (𝓝 0) := by
    simpa only [Function.comp_def, b, Nat.mul_div_cancel_left _ Nat.zero_lt_two]
      using d.limit.comp evenIndexLimit
  have hlead : Tendsto (fun j ↦ radius p β τ (2 * j) ^ 2 * (p.orbit β τ j).1 ^ 2 / p.γ)
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, zero_pow two_ne_zero, mul_zero, zero_div]
      using (((d.radialLimit.comp evenIndexLimit).pow 2).mul (ht.pow 2)).div_const p.γ
  have hz : Tendsto (fun j ↦ normalizedDistance p β τ j - 1 -
      (p.orbit β τ j).1 ^ (1 + β) * (2 * p.e / p.secondTurn)) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have hr := (ht.pow 2).const_mul C
    rw [zero_pow two_ne_zero, mul_zero] at hr
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hr
    filter_upwards [eventually_gt_atTop 0] with j hj
    rw [Real.norm_eq_abs]
    exact (hp τ hτ hs d j hj).2
  have hv := (ht.rpow_const_nhds_zero (add_pos zero_lt_one hβ)).mul_const (2 * p.e / p.secondTurn)
  have hn : Tendsto (normalizedDistance p β τ) atTop (𝓝 1) := by
    simpa only [sub_add_cancel, zero_mul, add_zero, zero_add] using (hz.add hv).add_const 1
  have he := Asymptotics.isEquivalent_of_tendsto_one
    (u := evenDistance p β τ)
    (v := fun j ↦ radius p β τ (2 * j) ^ 2 * (p.orbit β τ j).1 ^ 2 / p.γ) hn
  exact ⟨he, he.symm.tendsto_nhds hlead⟩

/-- Helper for eq:planar-ratio. The last comparison in the proof of
thm:planar-convergence. On the counterexample the relative decreases of
`Q₂ⱼ` are asymptotic to `2 / ((1 + β) j)`, and their sum diverges. -/
theorem projectionAsymptotics (p : Reference) (hβ : 0 < β) (hβ' : β < 1)
    (ha : 0 < a₀) (hA : 0 < A₀) :
    ∃ ε > 0, ∀ τ : ℝ, 0 < τ → τ < ε →
      ∀ {c₁ c₂ κ : ℝ}, Data p a₀ A₀ c₁ c₂ β τ κ →
        let Q := evenDistance p β τ
        let Δ := fun j ↦ 1 - Q (j + 1) / Q j
        Tendsto Q atTop (𝓝 0) ∧
        Tendsto (fun j : ℕ ↦ (j : ℝ) * Δ j) atTop (𝓝 (2 / (1 + β))) ∧
        Asymptotics.IsEquivalent atTop Δ (fun j : ℕ ↦ 2 / ((1 + β) * j)) ∧
        ¬ Summable Δ := by
  obtain ⟨_, _, ε, hε, hd⟩ := distanceRatioExpansion p hβ hβ' ha hA
  obtain ⟨η, hη, hq⟩ := distanceLimit p hβ hβ'
  obtain ⟨δ, hδ, hscale⟩ := p.scaleAsymptotics hβ hβ'
  obtain ⟨_, _, _, _, _, _, r, hr, ht⟩ := p.existsTube hβ hβ'
  refine ⟨min ε (min η (min δ r)), lt_min hε (lt_min hη (lt_min hδ hr)), ?_⟩
  intro τ hτ hs c₁ c₂ κ d Q Δ
  obtain ⟨he, h⟩ := lt_min_iff.mp hs
  obtain ⟨hη', hδ', hr'⟩ := (lt_min_iff.mp h).imp_right lt_min_iff.mp
  have tube := ht τ hτ hr'
  have hi := indexLimit (f := Δ) hβ' tube.pos tube.limit (hscale τ hτ hδ').2.2 (hd τ hτ he d)
  have hD := div_pos p.drift_pos p.gamma_pos
  have heq : ((1 + β) * (p.drift p.center / p.γ))⁻¹ * (2 * (p.drift p.center / p.γ)) =
      2 / (1 + β) := by
    rw [mul_inv, mul_mul_mul_comm, inv_mul_cancel₀ hD.ne', mul_one, inv_mul_eq_div]
  rw [heq] at hi
  obtain ⟨hequiv, hn⟩ := harmonicTail (div_pos zero_lt_two (add_pos zero_lt_one hβ)) hi
  refine ⟨(hq τ hτ hη' d).2, hi, ?_, hn⟩
  simpa only [div_mul_eq_div_div] using hequiv

end Adaptive

end DFPWolfe.AdaptivePolar
