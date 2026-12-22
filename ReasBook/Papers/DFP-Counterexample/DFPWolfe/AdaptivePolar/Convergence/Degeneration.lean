/-
Copyright (c) 2026 Zichen Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang
-/
module

public import DFPWolfe.AdaptivePolar.Construction.Trajectory

/-!
# Lemma 9. Projected distance and degeneration of the inverse Hessian
-/

@[expose] public section
noncomputable section

open Filter
open scoped Matrix Topology ContDiff

namespace DFPWolfe.AdaptivePolar

namespace Projection

variable {ι : Type*} [Fintype ι] {H : Matrix ι ι ℝ} {g v y s : ι → ℝ}

/-- Helper for lem:planar-degeneration. The square of the distance from
`g` to the line of `v` in the metric induced by `H`. -/
def Q (H : Matrix ι ι ℝ) (g v : ι → ℝ) : ℝ :=
  g ⬝ᵥ (H *ᵥ g) - (v ⬝ᵥ (H *ᵥ v))⁻¹ * (g ⬝ᵥ (H *ᵥ v)) ^ 2

/-- Helper for lem:planar-degeneration. Symmetry of the metric pairing. -/
theorem symmetry (hH : H.IsHermitian) (x y : ι → ℝ) :
    x ⬝ᵥ (H *ᵥ y) = y ⬝ᵥ (H *ᵥ x) := by
  have h := Matrix.star_mulVec H x
  rw [hH.eq] at h
  have ht : x ᵥ* H = H *ᵥ x := by simpa using h.symm
  rw [Matrix.dotProduct_mulVec, ht, dotProduct_comm]

/-- Helper for lem:planar-degeneration. Completing the square isolates the
minimizing line coefficient and its nonnegative error. -/
theorem completeSquare (hH : H.IsHermitian) (hv : v ⬝ᵥ (H *ᵥ v) ≠ 0)
    (g : ι → ℝ) (t : ℝ) :
    (g - t • v) ⬝ᵥ (H *ᵥ (g - t • v)) =
      Q H g v + (v ⬝ᵥ (H *ᵥ v)) * (t - (g ⬝ᵥ (H *ᵥ v)) / (v ⬝ᵥ (H *ᵥ v))) ^ 2 := by
  simp only [Q, Matrix.mulVec_sub, Matrix.mulVec_smul, dotProduct_sub, sub_dotProduct,
    dotProduct_smul, smul_dotProduct, smul_eq_mul, symmetry hH v g]
  field_simp
  ring

/-- Helper for lem:planar-degeneration. The scalar formula is the attained
minimum in eq:planar-distance, in any finite dimension. -/
theorem isLeast (hH : H.PosDef) (hv : v ≠ 0) (g : ι → ℝ) :
    IsLeast (Set.range (fun t : ℝ ↦ (g - t • v) ⬝ᵥ (H *ᵥ (g - t • v)))) (Q H g v) := by
  have hp : 0 < v ⬝ᵥ (H *ᵥ v) := by simpa using hH.dotProduct_mulVec_pos hv
  constructor
  · refine ⟨(g ⬝ᵥ (H *ᵥ v)) / (v ⬝ᵥ (H *ᵥ v)), ?_⟩
    dsimp only
    rw [completeSquare hH.isHermitian hp.ne', sub_self, zero_pow two_ne_zero, mul_zero, add_zero]
  · rintro _ ⟨t, rfl⟩
    dsimp only
    rw [completeSquare hH.isHermitian hp.ne']
    exact le_add_of_nonneg_right (mul_nonneg hp.le (sq_nonneg _))

/-- Helper for lem:planar-degeneration. Independence makes the distance
strictly positive and testing the zero coefficient gives its upper bound. -/
theorem bounds (hH : H.PosDef) (hv : v ≠ 0) (hind : ∀ t : ℝ, g ≠ t • v) :
    0 < Q H g v ∧ Q H g v ≤ g ⬝ᵥ (H *ᵥ g) := by
  obtain ⟨⟨t, ht⟩, hmin⟩ := isLeast hH hv g
  constructor
  · rw [← ht]
    simpa using hH.dotProduct_mulVec_pos (sub_ne_zero.mpr (hind t))
  · apply hmin
    refine ⟨0, ?_⟩
    simp

/-- Helper for thm:planar-convergence. Shifting the gradient along the
projected line leaves the residual unchanged. -/
theorem shift (hH : H.IsHermitian) (hy : y ⬝ᵥ (H *ᵥ y) ≠ 0) (g : ι → ℝ) :
    Q H (g + y) y = Q H g y := by
  simp only [Q, Matrix.mulVec_add, dotProduct_add, add_dotProduct, symmetry hH y g]
  field_simp
  ring

/-- Helper for thm:planar-convergence. The exact DFP update cancels the
secant term in the minimum and removes the gradient shift. This is
eq:planar-projection-update in arbitrary dimension. -/
theorem projectionUpdate (hH : H.PosDef) (hs : 0 < s ⬝ᵥ y) (g : ι → ℝ) :
    Q (Matrix.inverseDFPUpdate H s y) (g + y) y = Q H g y := by
  have hy := hH.inverseDFPUpdate_denominator_pos hs
  have hsec := Matrix.inverseDFPUpdate_mulVec_secant hy.ne' hs.ne'
  rw [← shift hH.isHermitian hy.ne' g]
  unfold Q
  rw [Matrix.inverseDFPUpdate_dotProduct_mulVec_of_isHermitian hH.isHermitian, hsec,
    dotProduct_comm y s, add_sub_cancel_right]

/-- Helper for thm:planar-convergence. Tilting the line by `ξ g` multiplies
the distance by the quotient of squared line norms in eq:planar-ratio. -/
theorem tiltRatio (hH : H.IsHermitian) (hv : v ⬝ᵥ (H *ᵥ v) ≠ 0)
    (hQ : Q H g v ≠ 0) (ξ : ℝ)
    (hw : (v + ξ • g) ⬝ᵥ (H *ᵥ (v + ξ • g)) ≠ 0) :
    Q H g (v + ξ • g) / Q H g v =
      (v ⬝ᵥ (H *ᵥ v)) / (v ⬝ᵥ (H *ᵥ v) + 2 * ξ * (g ⬝ᵥ (H *ᵥ v)) +
        ξ ^ 2 * (g ⬝ᵥ (H *ᵥ g))) := by
  have heq : (v + ξ • g) ⬝ᵥ (H *ᵥ (v + ξ • g)) = v ⬝ᵥ (H *ᵥ v) +
      2 * ξ * (g ⬝ᵥ (H *ᵥ v)) + ξ ^ 2 * (g ⬝ᵥ (H *ᵥ g)) := by
    simp only [Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, add_dotProduct,
      dotProduct_smul, smul_dotProduct, smul_eq_mul, symmetry hH v g]
    ring
  rw [heq] at hw
  apply (div_eq_div_iff hQ hw).mpr
  unfold Q
  rw [heq, Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, dotProduct_smul, smul_eq_mul]
  rw [sub_mul, mul_right_comm _ _ (_ + _ + _), inv_mul_cancel₀ hw, one_mul,
    mul_sub, ← mul_assoc _ _ (_ ^ 2), mul_inv_cancel₀ hv, one_mul]
  ring

end Projection

namespace Projection

open DFP.PlanarConvergence
open DFP.PlanarConvergence.SecantDegeneration

/-- Helper for thm:planar-convergence. A nonzero rescaling of the line
direction leaves its squared projection distance unchanged. -/
theorem scale {ι : Type*} [Fintype ι] (H : Matrix ι ι ℝ) (g v : ι → ℝ)
    {c : ℝ} (hc : c ≠ 0) : Q H g (c • v) = Q H g v := by
  simp only [Q, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    mul_inv, mul_pow]
  field_simp

/-- Helper for lem:planar-degeneration. The objective gradient at the current iterate. -/
abbrev gradAt (it : DFP.SecantIteration 2) (k : ℕ) :=
  gradient it.objective (it.point k)

/-- Helper for lem:planar-degeneration. The normalized displacement `uₖ`. -/
def unitStep (it : DFP.SecantIteration 2) (k : ℕ) : EuclideanSpace ℝ (Fin 2) :=
  ‖step it k‖⁻¹ • step it k

/-- Helper for lem:planar-degeneration. The secant `vₖ` is normalized by the
displacement length, so that `Hₖ₊₁ vₖ = uₖ`. -/
def secantSlope (it : DFP.SecantIteration 2) (k : ℕ) : EuclideanSpace ℝ (Fin 2) :=
  ‖step it k‖⁻¹ • secant it k

/-- Helper for lem:planar-degeneration. The energy `gₖᵀ Hₖ gₖ`. -/
def energy (it : DFP.SecantIteration 2) (k : ℕ) : ℝ :=
  (gradAt it k).ofLp ⬝ᵥ (it.inverseHessian k *ᵥ (gradAt it k).ofLp)

/-- Helper for lem:planar-degeneration. At index `k + 1`, this is the squared
distance to the preceding secant line from eq:planar-distance. -/
def orbitQ (it : DFP.SecantIteration 2) (k : ℕ) : ℝ :=
  Q (it.inverseHessian k) (gradAt it k).ofLp (secant it (k - 1)).ofLp

/-- Helper for lem:planar-degeneration. The true minimum over all residuals
at the source index `k + 1`. -/
theorem orbitQ_isLeast (it : DFP.SecantIteration 2) (k : ℕ)
    (hstep : 0 < it.stepLength k) :
    IsLeast (Set.range (fun t : ℝ ↦
      let r := (gradAt it (k + 1) - t • secant it k).ofLp
      r ⬝ᵥ (it.inverseHessian (k + 1) *ᵥ r))) (orbitQ it (k + 1)) := by
  have hsec : (secant it k).ofLp ≠ 0 := by
    intro heq
    rw [secant_def] at heq
    have h := it.secant k
    rw [heq, Matrix.mulVec_zero, eq_comm, WithLp.ofLp_eq_zero] at h
    exact (norm_pos_iff.mp (it.orbitStepNormPos k hstep)) h
  simpa only [orbitQ, Nat.add_sub_cancel, WithLp.ofLp_sub, WithLp.ofLp_smul] using
    isLeast (it.inverseHessianPosDef (k + 1)) hsec (gradAt it (k + 1)).ofLp

/-- Helper for lem:planar-degeneration. These are the uniform estimates for
the two projections of a gradient onto adjacent steps. They require only
the secant condition and weak Wolfe inequalities. -/
structure StepBounds (it : DFP.SecantIteration 2) (μ N M A : ℝ) : Prop where
  /-- Helper for lem:planar-degeneration. The curvature lower bound is positive. -/
  muPos : 0 < μ
  /-- Helper for lem:planar-degeneration. The gradient lower bound is positive. -/
  lowerPos : 0 < N
  /-- Helper for lem:planar-degeneration. The slope bound is positive. -/
  upperPos : 0 < M
  /-- Helper for lem:planar-degeneration. The projection constant is positive. -/
  projectionPos : 0 < A
  /-- Helper for lem:planar-degeneration. Positive search coefficients. -/
  positive : ∀ k, 0 < it.stepLength k
  /-- Helper for lem:planar-degeneration. Square summability of the displacements. -/
  squares : Summable (fun k ↦ ‖step it k‖ ^ 2)
  /-- Helper for lem:planar-degeneration. Nonvanishing gradient norms. -/
  lower : ∀ k, N ≤ ‖gradAt it k‖
  /-- Helper for lem:planar-degeneration. Bounded normalized secants. -/
  upper : ∀ k, ‖secantSlope it k‖ ≤ M
  /-- Helper for lem:planar-degeneration. Positive secant curvature. -/
  curvature : ∀ k, μ ≤ inner ℝ (unitStep it k) (secantSlope it k)
  /-- Helper for lem:planar-degeneration. Gradient projection at the left endpoint. -/
  left : ∀ k, |inner ℝ (unitStep it k) (gradAt it k)| ≤ A * ‖step it k‖
  /-- Helper for lem:planar-degeneration. Gradient projection at the right endpoint. -/
  right : ∀ k, |inner ℝ (unitStep it k) (gradAt it (k + 1))| ≤ A * ‖step it k‖

/-- Helper for lem:planar-degeneration. Nonconvergence supplies a uniform
lower bound on gradients, and the two Wolfe conditions give both endpoint
estimates in eq:planar-projections. -/
theorem stepBoundsOfNonconvergence (it : DFP.SecantIteration 2) {μ c₁ c₂ : ℝ}
    (hf : ContDiff ℝ 2 it.objective) (hμ : 0 < μ)
    (hh : ∀ x v, μ * ‖v‖ ^ 2 ≤ inner ℝ (fderiv ℝ (gradient it.objective) x v) v)
    (hs : ∀ k, 0 < it.stepLength k)
    (hw : ∀ k, LineSearch.IsWeakWolfe c₁ c₂ it.objective
      (it.point k) (it.point (k + 1) - it.point k))
    {xstar : EuclideanSpace ℝ (Fin 2)} (hmin : ∀ x, it.objective xstar ≤ it.objective x)
    (hnot : ¬ Tendsto it.point atTop (𝓝 xstar)) :
    ∃ N M A, StepBounds it μ N M A := by
  obtain ⟨N, hN, hlo⟩ := it.gradientLowerBoundOfNonconvergence hf hμ hh hs hw hmin hnot
  obtain ⟨M, hM, hup⟩ := it.secantBoundsAlongOrbit hf hμ hh hs hw
  obtain ⟨C, hC, hright⟩ := it.orbitLongitudinalGradientBound hf hμ hh hs hw
  let A := max C (M / (1 - c₂))
  have hA : 0 < A := hC.trans_le (le_max_left _ _)
  refine ⟨N, M, A, hμ, hN, hM, hA, hs, ?_, hlo, ?_, ?_, ?_, ?_⟩
  · simpa only [step_def] using it.summableStepSquares hf hμ hh hs hw
  · intro k
    rw [secantSlope, step_def, secant_def, norm_smul, Real.norm_eq_abs,
      abs_inv, abs_norm, ← div_eq_inv_mul]
    exact (div_le_iff₀ (it.orbitStepNormPos k (hs k))).mpr (hup k).1
  · intro k
    simpa only [unitStep, secantSlope, step_def, secant_def] using
      it.normalizedOrbitCurvatureLowerBound hf hμ hh k (hs k)
  · intro k
    have hd := it.gradientInnerDisplacementNeg k (hs k)
    rw [DFP.gradients_apply] at hd
    rw [unitStep, step_def, real_inner_smul_left, real_inner_comm, abs_mul, abs_inv,
      abs_norm, abs_of_neg hd, ← div_eq_inv_mul]
    apply (div_le_iff₀ (it.orbitStepNormPos k (hs k))).mpr
    rw [mul_assoc, ← sq]
    exact (hup k).2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))
  · intro k
    rw [unitStep, step_def]
    exact (hright k).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))

variable {it : DFP.SecantIteration 2} {μ N M A : ℝ}

/-- Helper for lem:planar-degeneration. Every physical step has positive length. -/
theorem StepBounds.lengthPos (b : StepBounds it μ N M A) (k : ℕ) : 0 < ‖step it k‖ := by
  rw [step_def]
  exact it.orbitStepNormPos k (b.positive k)

/-- Helper for lem:planar-degeneration. The normalized steps have unit norm. -/
theorem StepBounds.unit (b : StepBounds it μ N M A) (k : ℕ) : ‖unitStep it k‖ = 1 := by
  rw [unitStep, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
    inv_mul_cancel₀ (b.lengthPos k).ne']

/-- Helper for lem:planar-degeneration. The displacement lengths vanish. -/
theorem StepBounds.limit (b : StepBounds it μ N M A) :
    Tendsto (fun k ↦ ‖step it k‖) atTop (𝓝 0) := by
  simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using
    b.squares.tendsto_atTop_zero.sqrt

/-- Helper for lem:planar-degeneration. Consecutive lengths have vanishing sum. -/
theorem StepBounds.sumLimit (b : StepBounds it μ N M A) :
    Tendsto (fun k ↦ ‖step it k‖ + ‖step it (k + 1)‖) atTop (𝓝 0) := by
  simpa only [add_zero] using b.limit.add ((tendsto_add_atTop_iff_nat 1).mpr b.limit)

/-- Helper for lem:planar-degeneration. The common tangent of the two
adjacent steps is the quarter turn of the normalized gradient. -/
def tangent (g : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  EuclideanPlane.perp (‖g‖⁻¹ • g)

/-- Helper for lem:planar-degeneration. The unit tangent annihilates the gradient. -/
theorem tangentInner (g : EuclideanSpace ℝ (Fin 2)) : inner ℝ (tangent g) g = 0 := by
  rw [tangent, map_smul, real_inner_smul_left, real_inner_comm, innerPerpSelf, mul_zero]

/-- Helper for lem:planar-degeneration. A planar unit vector with a small
normal component is close to the tangent after choosing its orientation. -/
theorem alignment {g u : EuclideanSpace ℝ (Fin 2)} {r : ℝ}
    (hN : 0 < N) (hg : N ≤ ‖g‖) (hu : ‖u‖ = 1) (hp : |inner ℝ u g| ≤ A * r) :
    ‖tangentOrientation (tangent g) u • u - tangent g‖ ≤ (2 * A / N) * r := by
  have hpos := hN.trans_le hg
  have hone : ‖‖g‖⁻¹ • g‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hpos.ne']
  apply (orientedUnitStepTangentBound _ _ hone hu).trans
  rw [real_inner_smul_left, abs_mul, abs_inv, abs_norm, real_inner_comm,
    ← div_eq_inv_mul, ← mul_div_assoc, div_mul_eq_mul_div]
  rw [mul_assoc 2 A r]
  exact (div_le_div_of_nonneg_left (mul_nonneg zero_le_two (abs_nonneg _)) hN hg).trans
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hp zero_le_two) hN.le)

/-- Helper for lem:planar-degeneration. A common tangent controls the change
of the absolute pairing with a bounded secant, independently of orientation. -/
private theorem pairingError {t u v : EuclideanSpace ℝ (Fin 2)} {r : ℝ}
    (hu : ‖tangentOrientation t u • u - t‖ ≤ r) (hv : ‖v‖ ≤ M) :
    abs (|inner ℝ u v| - |inner ℝ t v|) ≤ r * M := by
  have h := abs_abs_sub_abs_le_abs_sub (inner ℝ (tangentOrientation t u • u) v)
    (inner ℝ t v)
  rw [← inner_sub_left] at h
  have hb := h.trans (abs_real_inner_le_norm _ _)
  rw [real_inner_smul_left, abs_mul, tangentOrientationAbs, one_mul] at hb
  exact hb.trans (mul_le_mul hu hv (norm_nonneg _) ((norm_nonneg _).trans hu))

/-- Helper for lem:planar-degeneration. Both adjacent steps, oriented toward
the tangent at their common endpoint, satisfy eq:planar-alignment. -/
theorem StepBounds.alignment (b : StepBounds it μ N M A) (k : ℕ) :
    let t := tangent (gradAt it (k + 1))
    ‖tangentOrientation t (unitStep it k) • unitStep it k - t‖ ≤
        (2 * A / N) * ‖step it k‖ ∧
      ‖tangentOrientation t (unitStep it (k + 1)) • unitStep it (k + 1) - t‖ ≤
        (2 * A / N) * ‖step it (k + 1)‖ :=
  ⟨Projection.alignment b.lowerPos (b.lower (k + 1)) (b.unit k) (b.right k),
    Projection.alignment b.lowerPos (b.lower (k + 1)) (b.unit (k + 1)) (b.left (k + 1))⟩

/-- Helper for lem:planar-degeneration. The current step has a uniformly
nonzero pairing with the preceding secant. Both normalized secants also
have a nonzero component on the common tangent line. -/
theorem StepBounds.transverse (b : StepBounds it μ N M A) :
    ∀ᶠ k in atTop,
      μ / 2 ≤ |inner ℝ (unitStep it (k + 1)) (secantSlope it k)| ∧
      μ / 2 ≤ |inner ℝ (tangent (gradAt it (k + 1))) (secantSlope it k)| ∧
      μ / 2 ≤ |inner ℝ (tangent (gradAt it (k + 1))) (secantSlope it (k + 1))| := by
  have hsmall : Tendsto (fun k ↦ 2 * A / N * (‖step it k‖ + ‖step it (k + 1)‖) * M)
      atTop (𝓝 0) := by
    simpa only [mul_zero, zero_mul] using (b.sumLimit.const_mul (2 * A / N)).mul_const M
  filter_upwards [hsmall.eventually (eventually_lt_nhds (half_pos b.muPos))] with k hk
  obtain ⟨hl, hr⟩ := b.alignment k
  have h1 := abs_le.mp (pairingError hl (b.upper k))
  have h2 := abs_le.mp (pairingError hr (b.upper k))
  have h3 := abs_le.mp (pairingError hr (b.upper (k + 1)))
  have hc := (b.curvature k).trans (le_abs_self _)
  have hc' := (b.curvature (k + 1)).trans (le_abs_self _)
  have hleft := mul_nonneg ((norm_nonneg _).trans hl) b.upperPos.le
  have hright := mul_nonneg ((norm_nonneg _).trans hr) b.upperPos.le
  refine ⟨?_, ?_, ?_⟩
  · linarith only [hk, hc, h1.2, h2.1]
  · linarith only [hk, hc, h1.2, hright]
  · linarith only [hk, hc', h3.2, hleft]

/-- Helper for lem:planar-degeneration. The secant equation in the
normalization of the paper. -/
theorem normalizedSecant (it : DFP.SecantIteration 2) (k : ℕ) :
    it.inverseHessian (k + 1) *ᵥ (secantSlope it k).ofLp = (unitStep it k).ofLp := by
  simpa only [unitStep, secantSlope, step_def, secant_def] using
    it.normalizedOrbitSecantEquation k

/-- Helper for lem:planar-degeneration. Pairing the normalized secant with
any vector in the new metric is the ordinary pairing with the unit step. -/
theorem secantPairing (it : DFP.SecantIteration 2) (k : ℕ) (z : EuclideanSpace ℝ (Fin 2)) :
    z.ofLp ⬝ᵥ (it.inverseHessian (k + 1) *ᵥ (secantSlope it k).ofLp) =
      inner ℝ (unitStep it k) z := by
  rw [normalizedSecant, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]

/-- Helper for lem:planar-degeneration. The search equation expresses
`Hₖ gₖ` as a negative multiple of the current unit direction. -/
theorem StepBounds.search (b : StepBounds it μ N M A) (k : ℕ) :
    ∃ c : ℝ, 0 < c ∧ it.inverseHessian k *ᵥ (gradAt it k).ofLp = (-c) • (unitStep it k).ofLp := by
  have hs : (step it k).ofLp =
      (-it.stepLength k) • (it.inverseHessian k *ᵥ (gradAt it k).ofLp) := by
    rw [step_def, it.pointSucc k, add_sub_cancel_left, DFP.steps_apply, DFP.directions_apply,
      DFP.gradients_apply, WithLp.ofLp_smul, WithLp.ofLp_neg, WithLp.ofLp_toLp,
      smul_neg, neg_smul]
  have hlen := b.lengthPos k
  have hα := b.positive k
  have hcoef : -(‖step it k‖ / it.stepLength k) * ‖step it k‖⁻¹ * -it.stepLength k = 1 := by
    field_simp
  refine ⟨‖step it k‖ / it.stepLength k, div_pos hlen hα, ?_⟩
  rw [unitStep, WithLp.ofLp_smul, hs, smul_smul, smul_smul, hcoef, one_smul]

/-- Helper for lem:planar-degeneration. The secant equation bounds the
norm of the transformed gradient by the preceding displacement length. -/
theorem StepBounds.searchBound (b : StepBounds it μ N M A) (k : ℕ)
    (hcross : μ / 2 ≤ |inner ℝ (unitStep it (k + 1)) (secantSlope it k)|) :
    ∃ c : ℝ, 0 < c ∧ c ≤ A / (μ / 2) * ‖step it k‖ ∧
      it.inverseHessian (k + 1) *ᵥ (gradAt it (k + 1)).ofLp =
        (-c) • (unitStep it (k + 1)).ofLp := by
  obtain ⟨c, hc, hsearch⟩ := b.search (k + 1)
  have hp := b.right k
  rw [← secantPairing, symmetry (it.inverseHessianPosDef (k + 1)).isHermitian,
    hsearch, dotProduct_smul, smul_eq_mul, abs_mul, abs_neg, abs_of_pos hc] at hp
  have hbound : c ≤ A / (μ / 2) * ‖step it k‖ := by
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ (half_pos b.muPos)).mpr
    apply (mul_le_mul_of_nonneg_left hcross hc.le).trans
    simpa only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] using hp
  exact ⟨c, hc, hbound, hsearch⟩

/-- Helper for lem:planar-degeneration. The previous secant controls the
size of `Hₖ gₖ`, and its pairing with the next step yields an energy bound
by the product of the two adjacent lengths. -/
theorem StepBounds.energyBound (b : StepBounds it μ N M A) (k : ℕ)
    (hcross : μ / 2 ≤ |inner ℝ (unitStep it (k + 1)) (secantSlope it k)|) :
    energy it (k + 1) ≤ A / (μ / 2) * A * ‖step it k‖ * ‖step it (k + 1)‖ := by
  obtain ⟨c, hc, hbound, hsearch⟩ := b.searchBound k hcross
  have he := b.left (k + 1)
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at he
  rw [energy, hsearch, dotProduct_smul, smul_eq_mul]
  apply (le_abs_self _).trans
  rw [abs_mul, abs_neg, abs_of_pos hc]
  calc
    _ ≤ A / (μ / 2) * ‖step it k‖ * (A * ‖step it (k + 1)‖) :=
      mul_le_mul hbound he (abs_nonneg _) (hc.le.trans hbound)
    _ = _ := by ring

/-- Helper for lem:planar-degeneration. The projected line can equivalently
be represented by the normalized secant. -/
theorem StepBounds.orbitQ_eq (b : StepBounds it μ N M A) (k : ℕ) :
    orbitQ it (k + 1) =
      Q (it.inverseHessian (k + 1)) (gradAt it (k + 1)).ofLp (secantSlope it k).ofLp := by
  rw [orbitQ, Nat.add_sub_cancel, secantSlope, WithLp.ofLp_smul,
    scale _ _ _ (inv_ne_zero (b.lengthPos k).ne')]

/-- Helper for lem:planar-degeneration. Nonzero tangential projection of
the line direction precludes a nonzero gradient lying on that line. -/
theorem distanceBounds {H : Matrix (Fin 2) (Fin 2) ℝ}
    {g v : EuclideanSpace ℝ (Fin 2)} (hH : H.PosDef) (hg : 0 < ‖g‖)
    (ht : inner ℝ (tangent g) v ≠ 0) :
    0 < Q H g.ofLp v.ofLp ∧ Q H g.ofLp v.ofLp ≤ g.ofLp ⬝ᵥ (H *ᵥ g.ofLp) := by
  apply bounds hH
  · intro hv
    rw [WithLp.ofLp_eq_zero] at hv
    exact ht (hv ▸ inner_zero_right _)
  · intro a ha
    have he : g = a • v := by
      apply WithLp.ofLp_injective 2
      rwa [WithLp.ofLp_smul]
    have hz := tangentInner g
    rw [he, real_inner_smul_right] at hz
    rw [he] at ht
    have ha0 := (mul_eq_zero.mp hz).resolve_right ht
    rw [he, ha0, zero_smul, norm_zero] at hg
    exact lt_irrefl _ hg

/-- Helper for lem:planar-degeneration. The distance is eventually positive
and bounded by the search energy at the original, unshifted source index. -/
theorem StepBounds.degeneration (b : StepBounds it μ N M A) :
    (∃ C > 0, ∀ᶠ k in atTop, 0 < orbitQ it k ∧ orbitQ it k ≤ energy it k ∧
      energy it k ≤ C * ‖step it (k - 1)‖ * ‖step it k‖) ∧
    Tendsto (orbitQ it) atTop (𝓝 0) ∧ Tendsto (energy it) atTop (𝓝 0) := by
  let C := A / (μ / 2) * A
  have hC := mul_pos (div_pos b.projectionPos (half_pos b.muPos)) b.projectionPos
  have hbound : ∀ᶠ k in atTop, 0 < orbitQ it (k + 1) ∧
      orbitQ it (k + 1) ≤ energy it (k + 1) ∧
      energy it (k + 1) ≤ C * ‖step it k‖ * ‖step it (k + 1)‖ := by
    filter_upwards [b.transverse] with k hk
    have ht := abs_pos.mp ((half_pos b.muPos).trans_le hk.2.1)
    have hd := distanceBounds (it.inverseHessianPosDef (k + 1))
      (b.lowerPos.trans_le (b.lower (k + 1))) ht
    rw [b.orbitQ_eq]
    exact ⟨hd.1, hd.2, b.energyBound k hk.1⟩
  constructor
  · obtain ⟨K, hK⟩ := eventually_atTop.mp hbound
    refine ⟨C, hC, ?_⟩
    filter_upwards [eventually_ge_atTop (K + 1)] with k hk
    have hprev : K ≤ k - 1 := by omega
    have hindex : k - 1 + 1 = k := by omega
    simpa only [hindex] using hK (k - 1) hprev
  · have ht : Tendsto (fun k ↦ C * ‖step it k‖ * ‖step it (k + 1)‖) atTop (𝓝 0) := by
      simpa only [mul_zero] using
        (b.limit.const_mul C).mul ((tendsto_add_atTop_iff_nat 1).mpr b.limit)
    have he := squeeze_zero' (hbound.mono fun _ h ↦ h.1.le.trans h.2.1)
      (hbound.mono fun _ h ↦ h.2.2) ht
    have hq := squeeze_zero' (hbound.mono fun _ h ↦ h.1.le)
      (hbound.mono fun _ h ↦ h.2.1) he
    exact ⟨(tendsto_add_atTop_iff_nat 1).mp hq, (tendsto_add_atTop_iff_nat 1).mp he⟩

/-- Helper for lem:planar-degeneration and thm:planar-convergence. In the plane, matching the tangent
component makes the remaining displacement a multiple of the gradient. -/
theorem parallelToNormal {g z : EuclideanSpace ℝ (Fin 2)} (hg : 0 < ‖g‖)
    (hz : inner ℝ (tangent g) z = 0) : ∃ ξ : ℝ, z = ξ • g := by
  have hone : ‖‖g‖⁻¹ • g‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hg.ne']
  have he := planarNormalTangentDecomposition _ z hone
  rw [← tangent, hz, zero_smul, add_zero, smul_smul] at he
  exact ⟨_, he⟩

/-- Helper for lem:planar-degeneration. The secant and the gradient form
a basis with uniformly bounded coordinate maps when their transverse
component and gradient norm are bounded below. -/
private theorem basisCoordinates {g v : EuclideanSpace ℝ (Fin 2)}
    (hμ : 0 < μ) (hN : 0 < N) (hg : N ≤ ‖g‖) (hv : ‖v‖ ≤ M)
    (ht : μ ≤ |inner ℝ (tangent g) v|) (x : EuclideanSpace ℝ (Fin 2)) :
    ∃ a c : ℝ, x = a • v + c • g ∧ |a| ≤ 1 / μ * ‖x‖ ∧
      |c| ≤ (1 + M / μ) / N * ‖x‖ := by
  have hp := hN.trans_le hg
  have hunit : ‖tangent g‖ = 1 := by
    rw [tangent, EuclideanPlane.perp.norm_map, norm_smul, Real.norm_eq_abs,
      abs_inv, abs_norm, inv_mul_cancel₀ hp.ne']
  let a := inner ℝ (tangent g) x / inner ℝ (tangent g) v
  have ha : |a| ≤ 1 / μ * ‖x‖ := by
    rw [one_div, ← div_eq_inv_mul]
    have hb := abs_real_inner_le_norm (tangent g) x
    rw [hunit, one_mul] at hb
    unfold a
    rw [abs_div]
    exact div_le_div₀ (norm_nonneg _) hb hμ ht
  have hn : inner ℝ (tangent g) (x - a • v) = 0 := by
    rw [inner_sub_right, real_inner_smul_right]
    exact sub_eq_zero.mpr (div_mul_cancel₀ _ (abs_pos.mp (hμ.trans_le ht))).symm
  obtain ⟨c, hc⟩ := parallelToNormal hp hn
  refine ⟨a, c, ?_, ha, ?_⟩
  · rw [← hc, add_sub_cancel]
  rw [div_mul_eq_mul_div, le_div_iff₀ hN]
  calc
    _ ≤ |c| * ‖g‖ := mul_le_mul_of_nonneg_left hg (abs_nonneg _)
    _ = ‖x - a • v‖ := by rw [hc, norm_smul, Real.norm_eq_abs]
    _ ≤ ‖x‖ + ‖a • v‖ := norm_sub_le _ _
    _ ≤ ‖x‖ + (1 / μ * ‖x‖) * M := by
      rw [norm_smul, Real.norm_eq_abs]
      exact add_le_add le_rfl (mul_le_mul ha hv (norm_nonneg _) ((abs_nonneg _).trans ha))
    _ = _ := by ring

/-- Helper for lem:planar-degeneration. Bounds on the images of a
transverse secant and the gradient give a planar operator norm bound. -/
private theorem basisOperatorBound (H : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
    {g v : EuclideanSpace ℝ (Fin 2)} (hμ : 0 < μ) (hN : 0 < N) (hg : N ≤ ‖g‖)
    (hv : ‖v‖ ≤ M) (ht : μ ≤ |inner ℝ (tangent g) v|)
    (hHv : ‖H v‖ ≤ 1) (hHg : ‖H g‖ ≤ 1) :
    ‖H‖ ≤ 1 / μ + (1 + M / μ) / N := by
  have hM := (norm_nonneg _).trans hv
  apply H.opNorm_le_bound
  · positivity
  intro x
  obtain ⟨a, c, hx, ha, hc⟩ := basisCoordinates hμ hN hg hv ht x
  calc
    _ = ‖a • H v + c • H g‖ := by rw [← map_smul, ← map_smul, ← map_add, ← hx]
    _ ≤ ‖a • H v‖ + ‖c • H g‖ := norm_add_le _ _
    _ ≤ |a| + |c| := by
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
      exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) hHv)
        (mul_le_of_le_one_right (abs_nonneg _) hHg)
    _ ≤ _ := by
      rw [add_mul]
      exact add_le_add ha hc

/-- Helper for lem:planar-degeneration. The secant equation gives a unit
image of the normalized secant and the gradient image vanishes. This
bounds the operator norm of the entire sequence, including its initial term. -/
theorem StepBounds.operatorBound (b : StepBounds it μ N M A) :
    ∃ B > 0, ∀ k, ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (it.inverseHessian k)‖ ≤ B := by
  let H := fun k ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (it.inverseHessian k)
  have hsmall : ∀ᶠ k in atTop, A / (μ / 2) * ‖step it k‖ < 1 := by
    have h := b.limit.const_mul (A / (μ / 2))
    rw [mul_zero] at h
    exact h.eventually_lt_const zero_lt_one
  have he : ∀ᶠ k in atTop, ‖H (k + 1)‖ ≤ 1 / (μ / 2) + (1 + M / (μ / 2)) / N := by
    filter_upwards [b.transverse, hsmall] with k hk hl
    obtain ⟨c, hc, hb, hsearch⟩ := b.searchBound k hk.1
    apply basisOperatorBound _ (half_pos b.muPos) b.lowerPos (b.lower (k + 1))
      (b.upper k) hk.2.1
    · have h := Matrix.toEuclideanCLM_toLp (it.inverseHessian (k + 1))
        (secantSlope it k).ofLp
      rw [WithLp.toLp_ofLp, normalizedSecant, WithLp.toLp_ofLp] at h
      exact ((congrArg norm h).trans (b.unit k)).le
    · have h := Matrix.toEuclideanCLM_toLp (it.inverseHessian (k + 1))
        (gradAt it (k + 1)).ofLp
      rw [WithLp.toLp_ofLp, hsearch, WithLp.toLp_smul, WithLp.toLp_ofLp] at h
      have hn : ‖H (k + 1) (gradAt it (k + 1))‖ = c := by
        rw [h, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hc, b.unit, mul_one]
      exact hn.le.trans (hb.trans hl.le)
  obtain ⟨B, hB⟩ := (isBoundedUnder_of_eventually_le he).bddAbove_range
  have hpos := (norm_nonneg _).trans (hB (Set.mem_range_self 0))
  refine ⟨max ‖H 0‖ B + 1, add_pos_of_nonneg_of_pos (le_max_of_le_right hpos) zero_lt_one, ?_⟩
  intro k
  apply le_trans _ (le_add_of_nonneg_right zero_le_one)
  cases k with
  | zero => exact le_max_left _ _
  | succ k => exact le_max_of_le_right (hB (Set.mem_range_self k))

/-- Helper for lem:planar-degeneration. A nonzero vector bounds the
smallest ordered eigenvalue above by its Rayleigh quotient. -/
theorem leastEigenvalue_le_rayleigh {H : Matrix (Fin 2) (Fin 2) ℝ} (hH : H.IsHermitian)
    {v : EuclideanSpace ℝ (Fin 2)} (hv : v ≠ 0) :
    hH.eigenvalues₀ 1 ≤ v.ofLp ⬝ᵥ (H *ᵥ v.ofLp) / ‖v‖ ^ 2 := by
  let T := Matrix.toEuclideanLin H
  have hs : T.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr hH
  let q := fun w : {w : EuclideanSpace ℝ (Fin 2) // w ≠ 0} ↦
    inner ℝ (T w) w / ‖(w : EuclideanSpace ℝ (Fin 2))‖ ^ 2
  have hbelow : BddBelow (Set.range q) := by
    refine ⟨-‖Matrix.toEuclideanCLM (𝕜 := ℝ) H‖, ?_⟩
    rintro t ⟨w, rfl⟩
    have h := (Matrix.toEuclideanCLM (𝕜 := ℝ) H).rayleighQuotient_le_norm w
    have he : Matrix.toEuclideanCLM (𝕜 := ℝ) H w = T w :=
      congrArg (fun L : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) ↦ L w)
        (Matrix.coe_toEuclideanCLM_eq_toEuclideanLin H)
    simpa only [q, ContinuousLinearMap.rayleighQuotient,
      ContinuousLinearMap.reApplyInnerSelf_apply, RCLike.re_to_real, he] using (abs_le.mp h).1
  have heigen : Module.End.HasEigenvalue T (⨅ w, q w) :=
    hs.hasEigenvalue_iInf_of_finiteDimensional
  obtain ⟨i, hi⟩ := hs.exists_eigenvalues_eq finrank_euclideanSpace heigen
  have hmin : hH.eigenvalues₀ 1 ≤ ⨅ w, q w := by
    have hi' : i ≤ 1 := Fin.le_last (n := 1) i
    rw [← hi, Matrix.IsHermitian.eigenvalues₀]
    exact hs.eigenvalues_antitone finrank_euclideanSpace hi'
  have he : T v = WithLp.toLp 2 (H *ᵥ v.ofLp) := Matrix.toLpLin_apply 2 2 H v
  apply hmin.trans
  have hv' := ciInf_le hbelow (⟨v, hv⟩ : {w : EuclideanSpace ℝ (Fin 2) // w ≠ 0})
  simpa only [q, he, EuclideanSpace.inner_eq_star_dotProduct, WithLp.ofLp_toLp, star_trivial]
    using hv'

/-- Helper for lem:planar-degeneration. Each ordered eigenvalue is bounded
above by the Euclidean operator norm. -/
theorem eigenvalue_le_operatorNorm {H : Matrix (Fin 2) (Fin 2) ℝ} (hH : H.IsHermitian)
    (i : Fin (Fintype.card (Fin 2))) :
    hH.eigenvalues₀ i ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) H‖ := by
  let e : Fin (Fintype.card (Fin 2)) ≃ Fin 2 := Fintype.equivOfCardEq
    (Fintype.card_fin (Fintype.card (Fin 2)))
  let u := hH.eigenvectorBasis (e i)
  have hu : ‖u‖ = 1 := hH.eigenvectorBasis.orthonormal.1 _
  have he : Matrix.toEuclideanCLM (𝕜 := ℝ) H u = hH.eigenvalues (e i) • u := by
    have h := Matrix.toEuclideanCLM_toLp H u.ofLp
    rw [WithLp.toLp_ofLp, hH.mulVec_eigenvectorBasis, WithLp.toLp_smul, WithLp.toLp_ofLp] at h
    exact h
  have hb := (Matrix.toEuclideanCLM (𝕜 := ℝ) H).le_opNorm u
  rw [he, norm_smul, hu, mul_one, mul_one, Real.norm_eq_abs] at hb
  simpa only [Matrix.IsHermitian.eigenvalues, e, Equiv.symm_apply_apply] using
    (le_abs_self _).trans hb

/-- Helper for lem:planar-degeneration. The small energy and the uniform
lower bound on the gradient give the same adjacent-length estimate for
the least eigenvalue by the Rayleigh principle. -/
theorem StepBounds.eigenvalueBound (b : StepBounds it μ N M A) :
    ∃ C > 0, ∀ᶠ k in atTop,
      (it.inverseHessianPosDef k).isHermitian.eigenvalues₀ 1 ≤
        C * ‖step it (k - 1)‖ * ‖step it k‖ := by
  obtain ⟨C, hC, h⟩ := b.degeneration.1
  refine ⟨C / N ^ 2, div_pos hC (sq_pos_of_pos b.lowerPos), ?_⟩
  filter_upwards [h] with k hk
  have hg := b.lowerPos.trans_le (b.lower k)
  have he := leastEigenvalue_le_rayleigh (it.inverseHessianPosDef k).isHermitian
    (norm_pos_iff.mp hg)
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div]
  exact he.trans (div_le_div₀ ((hk.1.trans_le hk.2.1).le.trans hk.2.2) hk.2.2
    (sq_pos_of_pos b.lowerPos) (pow_le_pow_left₀ b.lowerPos.le (b.lower k) 2))

/-- Helper for lem:planar-degeneration. The least eigenvalue vanishes
because the adjacent lengths tend to zero. -/
theorem StepBounds.eigenvalueLimit (b : StepBounds it μ N M A) :
    Tendsto (fun k ↦ (it.inverseHessianPosDef k).isHermitian.eigenvalues₀ 1)
      atTop (𝓝 0) := by
  obtain ⟨C, _, h⟩ := b.eigenvalueBound
  have ht : Tendsto (fun k ↦ C * ‖step it k‖ * ‖step it (k + 1)‖) atTop (𝓝 0) := by
    simpa only [zero_mul, mul_zero] using
      (b.limit.const_mul C).mul ((tendsto_add_atTop_iff_nat 1).mpr b.limit)
  apply (tendsto_add_atTop_iff_nat 1).mp
  apply squeeze_zero' (Eventually.of_forall fun k ↦
    (orderedEigenvalue_pos (it.inverseHessianPosDef (k + 1)) 1).le) _ ht
  simpa only [Nat.add_sub_cancel] using (tendsto_add_atTop_nat 1).eventually h

/-- Helper for lem:planar-degeneration. The determinant of a bounded
planar secant sequence has the same upper order as its least eigenvalue. -/
theorem StepBounds.determinantBound (b : StepBounds it μ N M A) :
    ∃ C > 0, ∀ᶠ k in atTop,
      (it.inverseHessian k).det ≤ C * ‖step it (k - 1)‖ * ‖step it k‖ := by
  obtain ⟨B, hB, hop⟩ := b.operatorBound
  obtain ⟨C, hC, h⟩ := b.eigenvalueBound
  refine ⟨B * C, mul_pos hB hC, ?_⟩
  filter_upwards [h] with k hk
  have hH := (it.inverseHessianPosDef k).isHermitian
  have hmax := (eigenvalue_le_operatorNorm hH 0).trans (hop k)
  rw [← orderedEigenvalues_product hH, mul_comm _ (hH.eigenvalues₀ 0),
    mul_assoc B C, mul_assoc B]
  exact mul_le_mul hmax hk (orderedEigenvalue_pos (it.inverseHessianPosDef k) 1).le hB.le

end Projection

open DFP.PlanarConvergence.SecantDegeneration (step)

/-- lem:planar-degeneration (Lemma 9). In the plane, failure of convergence
under the secant equation and weak Wolfe forces the projection distance and
the smallest eigenvalue to vanish. The energy is bounded by a constant times
the product of adjacent step lengths. No DFP update or Lipschitz estimate
is assumed. -/
theorem planarDegeneration (it : DFP.SecantIteration 2) {μ c₁ c₂ : ℝ}
    (hf : ContDiff ℝ 2 it.objective) (hstrong : StrongConvexOn Set.univ μ it.objective)
    (hμ : 0 < μ) (hs : ∀ k, 0 < it.stepLength k)
    (hw : ∀ k, LineSearch.IsWeakWolfe c₁ c₂ it.objective
      (it.point k) (it.point (k + 1) - it.point k))
    {xstar : EuclideanSpace ℝ (Fin 2)} (hmin : ∀ x, it.objective xstar ≤ it.objective x)
    (hnot : ¬ Tendsto it.point atTop (𝓝 xstar)) :
    (∃ B > 0, ∀ k, ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (it.inverseHessian k)‖ ≤ B) ∧
    (∃ C > 0, ∀ᶠ k in atTop, 0 < Projection.orbitQ it k ∧
      Projection.orbitQ it k ≤ Projection.energy it k ∧
      Projection.energy it k ≤ C * ‖step it (k - 1)‖ * ‖step it k‖) ∧
    Tendsto (Projection.orbitQ it) atTop (𝓝 0) ∧
    Tendsto (fun k ↦ (it.inverseHessianPosDef k).isHermitian.eigenvalues₀ 1)
      atTop (𝓝 0) := by
  have hh := DFP.PlanarConvergence.SecantDegeneration.hessianLowerBound_of_strongConvex hf hstrong
  obtain ⟨_, _, _, b⟩ := Projection.stepBoundsOfNonconvergence it hf hμ hh hs hw hmin hnot
  exact ⟨b.operatorBound, b.degeneration.1, b.degeneration.2.1, b.eigenvalueLimit⟩

end DFPWolfe.AdaptivePolar
