/-
Copyright (c) 2026 Zichen Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang
-/
module

public import DFPWolfe.AdaptivePolar.Counterexample
public import ReasLib.Topology.Sequences.Interleave
import all DFPWolfe.Support.FixedPolar.SingleStepLimit
import all ReasLib.LinearAlgebra.Matrix.RealSymmetric2

/-!
# Step lengths, spectral limits and the descent angle
-/

@[expose] public section
noncomputable section

open Filter
open scoped Matrix Topology ContDiff

namespace DFPWolfe.AdaptivePolar

open DFP.Polar.General
open DFPWolfe.Support.FixedPolar.SingleStepLimit

namespace Adaptive

open DFP.PlanarConvergence.SecantDegeneration (orderedEigenvalues_product orderedEigenvalue_pos)

/-- Helper for lem:fixed-geometry. On a real Hermitian two by two matrix
the sum of the ordered eigenvalues is the trace. -/
theorem orderedTrace {H : Matrix (Fin 2) (Fin 2) ℝ} (hH : H.IsHermitian) :
    H.trace = hH.eigenvalues₀ 0 + hH.eigenvalues₀ 1 := by
  have hs : H.trace = ∑ i : Fin (Fintype.card (Fin 2)), hH.eigenvalues₀ i := by
    rw [hH.trace_eq_sum_eigenvalues]
    exact (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin 2)))).symm.sum_comp
      hH.eigenvalues₀
  have hs' : H.trace = ∑ i : Fin 2, hH.eigenvalues₀ i := hs
  rw [Fin.sum_univ_two] at hs'
  exact hs'

/-- Helper for lem:fixed-geometry. Trace convergence to one and a
vanishing determinant determine both eigenvalue asymptotics of a
positive definite planar matrix sequence. -/
theorem eigenvalueLimits {H : ℕ → Matrix (Fin 2) (Fin 2) ℝ} {w : ℕ → ℝ}
    (hH : ∀ j, (H j).PosDef) (ht : Tendsto (fun j ↦ (H j).trace) atTop (𝓝 1))
    (hw : Tendsto w atTop (𝓝 0))
    (hd : Asymptotics.IsEquivalent atTop (fun j ↦ (H j).det) w) :
    Tendsto (fun j ↦ (hH j).isHermitian.eigenvalues₀ 0) atTop (𝓝 1) ∧
    Asymptotics.IsEquivalent atTop (fun j ↦ (hH j).isHermitian.eigenvalues₀ 1) w := by
  have hdet := hd.symm.tendsto_nhds hw
  have hm : Tendsto (fun j ↦ (hH j).isHermitian.eigenvalues₀ 1) atTop (𝓝 0) := by
    have hs := hdet.sqrt
    rw [Real.sqrt_zero] at hs
    apply squeeze_zero (fun j ↦ (orderedEigenvalue_pos (hH j) 1).le) _ hs
    intro j
    obtain ⟨hp, hq⟩ := DFP.SecantIteration.smallestEigenvalueSquareBound (hH j)
    simpa only [Real.sqrt_sq hp] using Real.sqrt_le_sqrt hq
  have hM : Tendsto (fun j ↦ (hH j).isHermitian.eigenvalues₀ 0) atTop (𝓝 1) := by
    have h := ht.sub hm
    rw [sub_zero] at h
    apply h.congr'
    filter_upwards with j
    rw [orderedTrace (hH j).isHermitian, add_sub_cancel_right]
  refine ⟨hM, Asymptotics.IsEquivalent.trans ?_ hd⟩
  apply Asymptotics.isEquivalent_of_tendsto_one
  have hi := hM.inv₀ one_ne_zero
  rw [inv_one] at hi
  apply hi.congr'
  filter_upwards with j
  rw [Pi.div_apply, ← orderedEigenvalues_product (hH j).isHermitian,
    div_mul_eq_div_div, div_self (orderedEigenvalue_pos (hH j) 1).ne', one_div]

/-- Helper for lem:fixed-geometry. Orthogonal conjugation preserves the
trace and determinant of the physical inverse. -/
private theorem rotatedInvariants {R : Matrix (Fin 2) (Fin 2) ℝ}
    (hR : R ∈ Matrix.orthogonalGroup (Fin 2) ℝ) (Z : Matrix (Fin 2) (Fin 2) ℝ) :
    (R * Z⁻¹ * R.transpose).trace = Z.trace / Z.det ∧
      (R * Z⁻¹ * R.transpose).det = Z.det⁻¹ := by
  have h := (Matrix.mem_orthogonalGroup_iff' _ _).mp hR
  constructor
  · rw [Matrix.trace_mul_cycle, h, Matrix.one_mul, Matrix.inv_def, Matrix.trace_smul,
      Ring.inverse_eq_inv, smul_eq_mul, ← div_eq_inv_mul, Matrix.adjugate_fin_two,
      Matrix.trace_fin_two, Matrix.trace_fin_two]
    rw [add_comm]
    rfl
  · rw [Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul,
      (Matrix.mem_orthogonalGroup_iff _ _).mp hR, Matrix.det_one, one_mul,
      Matrix.det_nonsing_inv, Ring.inverse_eq_inv]

end Adaptive

namespace Adaptive

open DFP.Polar (omegaOf radiusRatioOf rotationMatrix)
open DFP.Polar.PhysicalRealization (rotation_orthogonal)
open Reference

variable {p : Reference} {a₀ A₀ c₁ c₂ β τ κ : ℝ}

/-- Helper for eq:general-radius-step-orders. The physical step norm
equals the tangential length times the polar slope correction. -/
theorem Data.chordLength (d : Data p a₀ A₀ c₁ c₂ β τ κ) (k : ℕ) :
    ‖point p β τ (k + 1) - point p β τ k‖ =
      radius p β τ (k + 1) * Real.sin (turn p β τ k) *
        Real.sqrt (1 + omegaOf (matrix p β τ k) ^ 2) := by
  have h := DFP.Polar.PhysicalRealization.chord_eq _ (angle p β τ k) _ _ _ (d.radialStep k)
  have hc := congrArg (fun v : Fin 2 → ℝ ↦ ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin 2))‖) h
  obtain ⟨_, _, hδ, hδπ, _⟩ := d.feasible k
  have hp := mul_pos (zero_lt_one.trans (d.outside (k + 1)))
    (Real.sin_pos_of_pos_of_lt_pi hδ hδπ)
  simp only [WithLp.toLp_ofLp, Matrix.norm_toLp_mulVec_eq_of_mem_orthogonalGroup _
    (rotation_orthogonal (angle p β τ k))] at hc
  simp only [point, Geometry.point_def, angle_succ p β τ k]
  rw [hc]
  apply (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg hp.le (Real.sqrt_nonneg _))).mp
  rw [EuclideanSpace.real_norm_sq_eq, mul_pow, Real.sq_sqrt (add_nonneg zero_le_one (sq_nonneg _))]
  simp only [Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul, DFP.Polar.stepVOf_def,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring

/-- Helper for lem:fixed-geometry. The signed cosine of the angle between
the negative gradient and the physical displacement. -/
def descentCosine (p : Reference) (β τ : ℝ) (k : ℕ) : ℝ :=
  let g := gradients p β τ k
  let s := point p β τ (k + 1) - point p β τ k
  (-inner ℝ g s) / (‖g‖ * ‖s‖)

/-- Helper for lem:fixed-geometry. Radial gradient and chord factors
cancel from the descent cosine at every physical step. -/
theorem Data.descentCosine_eq (d : Data p a₀ A₀ c₁ c₂ β τ κ) (k : ℕ) :
    descentCosine p β τ k = omegaOf (matrix p β τ k) /
      Real.sqrt (1 + omegaOf (matrix p β τ k) ^ 2) := by
  obtain ⟨_, _, hδ, hδπ, _⟩ := d.feasible k
  have hs := Real.sin_pos_of_pos_of_lt_pi hδ hδπ
  have hz := (multiplierBounds p β τ k (d.positive k)).1
  have hr := zero_lt_one.trans (d.outside k)
  have hu := zero_lt_one.trans (d.outside (k + 1))
  rw [descentCosine, d.chordLength k]
  simp only [gradients, point, Geometry.point_def, angle_succ p β τ k]
  rw [DFP.Polar.WolfeRatios.radial_start_pairing _ _ _ _ _ _ (d.radialStep k),
    neg_neg, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hz,
    abs_of_pos hr, DFP.Polar.PointGeometry.polarUnit_norm, mul_one]
  field_simp

/-- Helper for lem:fixed-geometry. Normalized determinant in either
phase, including at the limiting reference. -/
private theorem stateDet (X : State) :
    (stateMatrix X).det = X.1 * X.2.2 - X.2.1 ^ 2 := by
  rw [stateEntries, ← DFP.Polar.StageFeasibility.stateMatrix_def]
  exact DFP.Polar.StageFeasibility.stateMatrix_det X

/-- Helper for lem:fixed-geometry. Undoing the scaling divides the
determinant by the square of the scale. -/
private theorem rawDet (X : State) (s : ℝ) :
    (rawMatrix X s).det = (stateMatrix X).det / s ^ 2 := by
  rw [rawEntries, stateDet]
  simp only [RealSymmetric2.matrix_eq, Matrix.det_fin_two, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, div_pow,
    div_mul_eq_mul_div, ← pow_two, sub_div]

/-- Helper for lem:fixed-geometry. In terms of the normalized polar state
the trace and determinant have finite limits after removing the common
quadratic factor from the determinant. -/
theorem inverseInvariants {k : ℕ} {X : State} {s : ℝ} (hs : 0 < s)
    (hX : matrix p β τ k = rawMatrix X s) :
    (inverseHessian p β τ k).trace = (X.1 + s ^ 2 * X.2.2) / (stateMatrix X).det ∧
      (inverseHessian p β τ k).det / s ^ 2 = 1 / (stateMatrix X).det := by
  obtain ⟨ht, hd⟩ := rotatedInvariants (rotation_orthogonal (angle p β τ k)) (matrix p β τ k)
  rw [inverseHessian, ht, hd, hX, rawDet]
  constructor
  · rw [Matrix.trace_fin_two, rawEntries, div_div_eq_mul_div]
    simp only [RealSymmetric2.matrix_eq, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [add_mul, div_mul_cancel₀ _ (sq_pos_of_pos hs).ne', mul_comm X.2.2]
  · rw [inv_div, div_right_comm, div_self (sq_pos_of_pos hs).ne']

/-- Helper for lem:fixed-geometry. Canceling the common scale in the polar
step length leaves the normalized determinant and the regular sine ratio. -/
theorem normalizedStepLength {k : ℕ} {X : State} {s a : ℝ} (hs : 0 < s)
    (hX : matrix p β τ k = rawMatrix X s) (ha : turn p β τ k = a * s) :
    stepLength p β τ k = (stateMatrix X).det * (a * Real.sinc (a * s)) /
      (multiplier p β τ k * X.2.1 * factor p β τ k) := by
  rw [stepLength, ha, hX, rawDet, ← RadiusBounds.mul_sinc_eq_sin, rawEntries]
  simp only [RealSymmetric2.matrix_eq, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  simp only [div_eq_mul_inv, mul_inv, inv_inv]
  field_simp

/-- Helper for lem:fixed-geometry. Limits of the phase with normalized
turn `a` and reference coefficient `c`. The physical displacement and
the positive scalar step length have different orders. -/
structure PhaseLimits (p : Reference) (β τ : ℝ) (k : ℕ → ℕ) (a c : ℝ) : Prop where
  /-- Helper for eq:general-radius-step-orders. The physical step scaled by its cycle scale. -/
  chord : Tendsto (fun j ↦ ‖point p β τ (k j + 1) - point p β τ (k j)‖ / b p β τ (k j))
    atTop (𝓝 a)
  /-- Helper for lem:fixed-geometry. The limiting DFP step length in this phase. -/
  length : Tendsto (fun j ↦ stepLength p β τ (k j)) atTop (𝓝 (a / c))
  /-- Helper for lem:fixed-geometry. The steps become tangential. -/
  tangency : Tendsto (fun j ↦ descentCosine p β τ (k j)) atTop (𝓝 0)
  /-- Helper for lem:fixed-geometry. The trace of the inverse Hessian tends to one. -/
  trace : Tendsto (fun j ↦ (inverseHessian p β τ (k j)).trace) atTop (𝓝 1)
  /-- Helper for lem:fixed-geometry. The determinant has the same quadratic
  leading term at both stages. -/
  determinant : Tendsto (fun j ↦ (inverseHessian p β τ (k j)).det / b p β τ (k j) ^ 2)
    atTop (𝓝 (1 / p.γ))

/-- Helper for lem:fixed-geometry. A converging normalized phase has the
reference slope and determinant, and its off-diagonal stays away from zero. -/
private theorem stateLimits {X : ℕ → State} {c : ℝ} (hc : 0 < c)
    (hX : Tendsto X atTop (𝓝 (cycleState p.γ c))) :
    Tendsto (fun j ↦ (stateMatrix (X j)).det) atTop (𝓝 p.γ) ∧
      Tendsto (fun j ↦ Normalized.slope (X j)) atTop (𝓝 (c + 1 / (p.γ * c))) := by
  have hq : (cycleState p.γ c).2.1 ≠ 0 := by
    rw [cycleState_apply]
    exact (mul_pos p.gamma_pos hc).ne'
  have hdet : (cycleState p.γ c).1 * (cycleState p.γ c).2.2 - (cycleState p.γ c).2.1 ^ 2 = p.γ := by
    rw [cycleState_apply]
    dsimp only
    ring
  have hs := hX.snd_nhds.snd_nhds.div hX.snd_nhds.fst_nhds hq
  constructor
  · simp only [stateDet]
    simpa only [hdet] using
      (hX.fst_nhds.mul hX.snd_nhds.snd_nhds).sub (hX.snd_nhds.fst_nhds.pow 2)
  · rw [← slope_cycleState p.gamma_pos.ne' hc.ne', ← Estimates.slope_eq_original]
    simp only [Normalized.slope_def]
    exact hs

/-- Helper for lem:fixed-geometry. The linear turn and small scale give
the first-order sine factor at either phase. -/
private theorem sineLimit {s a : ℕ → ℝ} {A : ℝ}
    (hs : Tendsto s atTop (𝓝 0)) (ha : Tendsto a atTop (𝓝 A)) :
    Tendsto (fun j ↦ a j * Real.sinc (a j * s j)) atTop (𝓝 A) := by
  have h := Real.continuous_sinc.continuousAt.tendsto.comp (ha.mul hs)
  simpa only [Function.comp_def, mul_zero, Real.sinc_zero, mul_one] using ha.mul h

/-- Helper for lem:fixed-geometry. All limits for one stage follow from
the normalized matrix limit and the limiting turn per unit of scale. -/
theorem Data.phaseLimits (d : Data p a₀ A₀ c₁ c₂ β τ κ) (hβ : 0 < β)
    {k : ℕ → ℕ} {X : ℕ → State} {a : ℕ → ℝ} {c A : ℝ} (hc : 0 < c)
    (hk : Tendsto k atTop atTop) (hX : Tendsto X atTop (𝓝 (cycleState p.γ c)))
    (ha : Tendsto a atTop (𝓝 A))
    (hmat : ∀ j, matrix p β τ (k j) = rawMatrix (X j) (b p β τ (k j)))
    (hturn : ∀ j, turn p β τ (k j) = a j * b p β τ (k j)) :
    PhaseLimits p β τ k A c := by
  let s := fun j ↦ b p β τ (k j)
  have hs : Tendsto s atTop (𝓝 0) := d.limit.comp hk
  have hp (j) : 0 < s j := d.positive _
  obtain ⟨hdet, hslope⟩ := stateLimits hc hX
  have hq : Tendsto (fun j ↦ omegaOf (matrix p β τ (k j))) atTop (𝓝 0) := by
    simp only [hmat, rawSlope]
    simpa only [zero_mul] using hs.mul hslope
  have hroot : Tendsto (fun j ↦ Real.sqrt (1 + omegaOf (matrix p β τ (k j)) ^ 2)) atTop (𝓝 1) := by
    simpa only [zero_pow two_ne_zero, add_zero, Real.sqrt_one] using
      ((hq.pow 2).const_add 1).sqrt
  have hsin := sineLimit hs ha
  have htr (j) := inverseInvariants (hp j) (hmat j)
  have hγc := mul_pos p.gamma_pos hc
  rw [cycleState_apply] at hX
  constructor
  · have hr := ((tendsto_add_atTop_iff_nat 1).mpr d.radialLimit).comp hk
    have h := (hr.mul hsin).mul hroot
    rw [one_mul, mul_one] at h
    apply h.congr'
    filter_upwards with j
    rw [d.chordLength, hturn, ← RadiusBounds.mul_sinc_eq_sin]
    simp only [Function.comp_apply, s]
    field_simp [(d.positive _).ne']
  · obtain ⟨hr, hζ⟩ := d.scalarLimits hβ
    have hd : Tendsto (fun j ↦ multiplier p β τ (k j) * (X j).2.1 * factor p β τ (k j))
        atTop (𝓝 (p.γ * c)) := by
      simpa only [Function.comp_apply, one_mul, mul_one] using
        ((hζ.comp hk).mul hX.snd_nhds.fst_nhds).mul (hr.comp hk)
    have h := (hdet.mul hsin).div hd hγc.ne'
    rw [mul_div_mul_left _ _ p.gamma_pos.ne'] at h
    apply h.congr'
    filter_upwards with j
    exact (normalizedStepLength (hp j) (hmat j) (hturn j)).symm
  · simp only [d.descentCosine_eq]
    simpa only [Pi.div_def, zero_div] using hq.div hroot one_ne_zero
  · have h := (hX.fst_nhds.add ((hs.pow 2).mul hX.snd_nhds.snd_nhds)).div hdet p.gamma_pos.ne'
    simp only [zero_pow two_ne_zero, zero_mul, add_zero, div_self p.gamma_pos.ne'] at h
    apply h.congr'
    filter_upwards with j
    exact (htr j).1.symm
  · have h := (tendsto_const_nhds (x := (1 : ℝ))).div hdet p.gamma_pos.ne'
    apply h.congr'
    filter_upwards with j
    exact (htr j).2.symm

/-- Helper for lem:fixed-continuation. The two adaptive normalized
states converge to the prescribed pair of reference matrices. -/
theorem phaseStates {B l L : ℝ} (hβ : 0 < β) (ht : p.Tube β τ B l L) :
    Tendsto (fun j ↦ (p.γ, (p.orbit β τ j).2)) atTop (𝓝 (cycleState p.γ p.e)) ∧
    Tendsto (fun j ↦ p.oddOutput (p.orbit β τ j).2 (inputs β (p.orbit β τ j).1))
      atTop (𝓝 (cycleState p.γ p.o)) := by
  have hlim := (ht.limit.rpow_const_nhds_zero (add_pos zero_lt_one hβ)).const_mul B
  rw [mul_zero] at hlim
  have he : Tendsto (fun j ↦ (p.orbit β τ j).2) atTop (𝓝 p.center) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun j ↦ (ht.errors j).1) hlim)
  rw [cycleState_apply]
  exact ⟨tendsto_const_nhds.prodMk_nhds he, tendsto_iff_norm_sub_tendsto_zero.mpr
    (squeeze_zero (fun _ ↦ norm_nonneg _) (fun j ↦ (ht.errors j).2) hlim)⟩

/-- Helper for lem:fixed-geometry. Both stages use the same cycle scale,
including for the intermediate matrix of the returning step. -/
theorem Data.bothPhases (d : Data p a₀ A₀ c₁ c₂ β τ κ) {B l L : ℝ}
    (hβ : 0 < β) (ht : p.Tube β τ B l L) :
    PhaseLimits p β τ (fun j ↦ 2 * j) (p.firstTurn p.center) p.e ∧
    PhaseLimits p β τ (fun j ↦ 2 * j + 1) p.secondTurn p.o := by
  obtain ⟨he, ho⟩ := phaseStates hβ ht
  have hc := p.odd_pos.trans p.lt
  have ha : Tendsto (fun j ↦ p.firstTurn (p.orbit β τ j).2) atTop (𝓝 (p.firstTurn p.center)) := by
    simp only [firstTurn, p.evenSlope]
    exact (stateLimits hc he).2.sub_const _
  have hi (j : ℕ) : (2 * j + 1) / 2 = j := by omega
  constructor
  · apply d.phaseLimits hβ hc evenIndexLimit he ha
    · intro j
      simp only [matrix, DFP.twoStepSequence_even, b, Nat.mul_div_cancel_left _ Nat.zero_lt_two,
        evenMatrix]
    · intro j
      simp only [turn, DFP.twoStepSequence_even, b, Nat.mul_div_cancel_left _ Nat.zero_lt_two]
  · apply d.phaseLimits hβ p.odd_pos oddIndexLimit ho tendsto_const_nhds
    · intro j
      simp only [matrix, DFP.twoStepSequence_odd, b, hi, oddMatrix]
    · intro j
      simp only [turn, DFP.twoStepSequence_odd, b, hi]

/-- Helper for lem:fixed-geometry. Interleaving the two stages gives the
matrix and angular limits of the full physical trajectory. In particular
the smaller eigenvalue is equivalent to `bₖ² / γ` with the exact
leading constant. -/
theorem Data.spectralLimits (d : Data p a₀ A₀ c₁ c₂ β τ κ) {B l L : ℝ}
    (hβ : 0 < β) (ht : p.Tube β τ B l L) :
    Tendsto (fun k ↦ (inverseHessian p β τ k).trace) atTop (𝓝 1) ∧
    Asymptotics.IsEquivalent atTop (fun k ↦ (inverseHessian p β τ k).det)
      (fun k ↦ b p β τ k ^ 2 / p.γ) ∧
    Tendsto (fun k ↦ (d.positiveDefinite k).isHermitian.eigenvalues₀ 0) atTop (𝓝 1) ∧
    Asymptotics.IsEquivalent atTop (fun k ↦ (d.positiveDefinite k).isHermitian.eigenvalues₀ 1)
      (fun k ↦ b p β τ k ^ 2 / p.γ) ∧
    Tendsto (descentCosine p β τ) atTop (𝓝 0) := by
  obtain ⟨he, ho⟩ := d.bothPhases hβ ht
  have htr : Tendsto (fun k ↦ (inverseHessian p β τ k).trace) atTop (𝓝 1) :=
    tendsto_of_tendsto_even_odd he.trace ho.trace
  have hdet : Tendsto (fun k ↦ (inverseHessian p β τ k).det / b p β τ k ^ 2)
      atTop (𝓝 (1 / p.γ)) := tendsto_of_tendsto_even_odd he.determinant ho.determinant
  have hd : Asymptotics.IsEquivalent atTop (fun k ↦ (inverseHessian p β τ k).det)
      (fun k ↦ b p β τ k ^ 2 / p.γ) := by
    apply Asymptotics.isEquivalent_of_tendsto_one
    have h := hdet.mul_const p.γ
    rw [div_mul_cancel₀ _ p.gamma_pos.ne'] at h
    apply h.congr'
    filter_upwards with k
    rw [Pi.div_apply, div_div_eq_mul_div, div_mul_eq_mul_div]
  have hz : Tendsto (fun k ↦ b p β τ k ^ 2 / p.γ) atTop (𝓝 0) := by
    simpa only [zero_pow two_ne_zero, zero_div] using (d.limit.pow 2).div_const p.γ
  obtain ⟨hM, hm⟩ := eigenvalueLimits d.positiveDefinite htr hz hd
  exact ⟨htr, hd, hM, hm, tendsto_of_tendsto_even_odd he.tangency ho.tangency⟩

end Adaptive

namespace Example

/-- Helper for thm:concrete. In the numerical example the positive step
lengths tend to `3/2` and `3` on the two stages, although both chord
lengths are equivalent to the vanishing cycle scale. -/
theorem stepLengthLimits :
    ∃ ε > 0, ∀ τ : ℝ, 0 < τ → τ < ε →
      Tendsto (fun j ↦ stepLength (1 / 2) τ (2 * j)) atTop (𝓝 (3 / 2)) ∧
      Tendsto (fun j ↦ stepLength (1 / 2) τ (2 * j + 1)) atTop (𝓝 3) ∧
      Asymptotics.IsEquivalent atTop
        (fun k ↦ ‖point (1 / 2) τ (k + 1) - point (1 / 2) τ k‖) (b (1 / 2) τ) := by
  have hβ : (0 : ℝ) < 1 / 2 := half_pos zero_lt_one
  obtain ⟨_, _, ε, hε, hgeo⟩ := geometry hβ (half_lt_self zero_lt_one)
  obtain ⟨_, _, _, _, _, _, δ, hδ, ht⟩ := concreteContinuation
  refine ⟨min ε δ, lt_min hε hδ, ?_⟩
  intro τ hτ hs
  obtain ⟨he, ho⟩ := lt_min_iff.mp hs
  obtain ⟨hE, hO⟩ := Adaptive.Data.bothPhases (hgeo τ hτ he) hβ (ht τ hτ ho).1
  rw [concreteValues.1] at hE
  rw [concreteValues.2.1] at hO
  refine ⟨?_, ?_, Asymptotics.isEquivalent_of_tendsto_one ?_⟩
  · have h : 1 / concrete.e = 3 / 2 := by norm_num [concrete]
    rw [← h]
    exact hE.length
  · have h : 1 / concrete.o = 3 := by norm_num [concrete]
    rw [← h]
    exact hO.length
  · exact tendsto_of_tendsto_even_odd hE.chord hO.chord

end Example

end DFPWolfe.AdaptivePolar
