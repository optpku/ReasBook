/-
Copyright (c) 2026 Zichen Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang
-/
module

public import DFPWolfe.AdaptivePolar.Convergence.Degeneration

/-!
# Theorem 2. Convergence in the plane and the Hölder estimate
-/

@[expose] public section
noncomputable section

open Filter
open scoped Matrix Topology ContDiff

namespace DFPWolfe.AdaptivePolar

open DFP.PlanarConvergence.SecantDegeneration (step)

namespace Projection

open DFP.PlanarConvergence
open DFP.PlanarConvergence.SecantDegeneration

variable {it : DFP.SecantIteration 2} {μ N M A : ℝ}

/-- Helper for thm:planar-convergence. Linearizing the gradient at either
endpoint of every step gives a uniform quadratic error on the initial
sublevel. This allows adjacent secants to use the very same Hessian. -/
theorem endpointRemainders {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin 2)}
    (hf : ContDiff ℝ 2 f) (hμ : 0 < μ)
    (hh : ∀ z v, μ * ‖v‖ ^ 2 ≤ inner ℝ (fderiv ℝ (gradient f) z v) v)
    (hmem : ∀ k, f (x k) ≤ f (x 0))
    (hLip : LocallyLipschitzOn {z | f z ≤ f (x 0)} (fderiv ℝ (gradient f))) :
    ∃ L ≥ 0, ∀ k,
      let s := x (k + 1) - x k
      let y := gradient f (x (k + 1)) - gradient f (x k)
      ‖y - fderiv ℝ (gradient f) (x (k + 1)) s‖ ≤ L * ‖s‖ ^ 2 ∧
        ‖y - fderiv ℝ (gradient f) (x k) s‖ ≤ L * ‖s‖ ^ 2 := by
  obtain ⟨L, hL, hbound⟩ := hessianLipschitzOnInitialSublevel hf hμ hh (x 0) hLip
  have hconv := convexInitialSublevel hf hμ hh (x 0)
  have horder : (2 : WithTop ℕ∞) = (1 : ℕ∞) + 1 := by norm_num
  rw [horder] at hf
  have hgrad : ContDiff ℝ 1 (gradient f) := hf.gradient_succ
  have ht (i j : ℕ) :
      ‖gradient f (x j) - gradient f (x i) - fderiv ℝ (gradient f) (x i) (x j - x i)‖ ≤
        L * ‖x j - x i‖ ^ 2 := by
    apply quadraticRemainderOfLipschitzDerivative hL
    · exact fun _ _ ↦ hgrad.differentiable_one.differentiableAt
    · intro z hz
      exact hbound _ (hmem i) z (hconv.segment_subset (hmem i) (hmem j) hz)
  refine ⟨L, hL, ?_⟩
  intro k
  refine ⟨?_, ht k (k + 1)⟩
  have hrev := ht (k + 1) k
  rw [← neg_sub (x (k + 1)) (x k), ← neg_sub (gradient f (x (k + 1))) (gradient f (x k)),
    map_neg, neg_sub_neg, norm_sub_rev, norm_neg] at hrev
  exact hrev

/-- Helper for thm:planar-convergence. Two signed approximations to the
same vector give a comparison of the original directions up to one sign. -/
private theorem compareOrientations {v w z : EuclideanSpace ℝ (Fin 2)}
    {σ τ D r s : ℝ} (hσ : |σ| = 1) (hτ : |τ| = 1)
    (hv : ‖σ • v - z‖ ≤ D * r) (hw : ‖τ • w - z‖ ≤ D * s) :
    ∃ a : ℝ, |a| = 1 ∧ ‖a • w - v‖ ≤ D * (r + s) := by
  have hsq : σ * σ = 1 := by
    rw [← sq, ← sq_abs, hσ, one_pow]
  have he : (σ * τ) • w - v = σ • (τ • w - σ • v) := by
    rw [smul_sub, smul_smul, smul_smul, hsq, one_smul]
  have ha : |σ * τ| = 1 := by rw [abs_mul, hσ, hτ, mul_one]
  refine ⟨σ * τ, ha, ?_⟩
  rw [he, norm_smul, Real.norm_eq_abs, hσ, one_mul, norm_sub_rev, mul_add]
  simpa only [sub_sub_sub_cancel_right] using
    (norm_sub_le (σ • v - z) (τ • w - z)).trans (add_le_add hv hw)

/-- Helper for thm:planar-convergence. The two normalized secants are
within a constant times the sum of the adjacent lengths up to orientation.
Both comparisons use the Hessian applied to the common unit tangent. -/
theorem StepBounds.secantVariation (b : StepBounds it μ N M A)
    (hf : ContDiff ℝ 2 it.objective)
    (hh : ∀ x v, μ * ‖v‖ ^ 2 ≤ inner ℝ (fderiv ℝ (gradient it.objective) x v) v)
    (hmem : ∀ k, it.objective (it.point k) ≤ it.objective (it.point 0))
    (hLip : LocallyLipschitzOn {z | it.objective z ≤ it.objective (it.point 0)}
      (fderiv ℝ (gradient it.objective))) :
    ∃ D > 0, ∀ k, ∃ a : ℝ, |a| = 1 ∧
      ‖a • secantSlope it (k + 1) - secantSlope it k‖ ≤
        D * (‖step it k‖ + ‖step it (k + 1)‖) := by
  obtain ⟨L, hL, ht⟩ := endpointRemainders hf b.muPos hh hmem hLip
  obtain ⟨B, hB, hbound⟩ := uniformDifferentialBoundsOnSublevel hf b.muPos hh (it.point 0)
  have he := div_pos (mul_pos zero_lt_two b.projectionPos) b.lowerPos
  refine ⟨L + B * (2 * A / N), add_pos_of_nonneg_of_pos hL (mul_pos hB he), ?_⟩
  intro k
  let H := fderiv ℝ (gradient it.objective) (it.point (k + 1))
  have hH : ‖H‖ ≤ B := (hbound _ (hmem (k + 1))).2
  have hleft : ‖secant it k - H (step it k)‖ ≤ L * ‖step it k‖ ^ 2 := by
    simpa only [step_def, secant_def] using (ht k).1
  have hright : ‖secant it (k + 1) - H (step it (k + 1))‖ ≤ L * ‖step it (k + 1)‖ ^ 2 := by
    simpa only [step_def, secant_def] using (ht (k + 1)).2
  obtain ⟨hu, hu'⟩ := b.alignment k
  exact compareOrientations (tangentOrientationAbs _ _) (tangentOrientationAbs _ _)
    (orientedSecantTaylorBound H _ _ _ (norm_pos_iff.mp (b.lengthPos k))
      (tangentOrientationAbs _ _) hH hleft hu)
    (orientedSecantTaylorBound H _ _ _ (norm_pos_iff.mp (b.lengthPos (k + 1)))
      (tangentOrientationAbs _ _) hH hright hu')

/-- Helper for thm:planar-convergence. Rescaling the second line to match
the tangent coordinate of the first gives a tilt controlled by their
distance. The denominator is the transverse component of the second line. -/
theorem tiltOfClose {g v w : EuclideanSpace ℝ (Fin 2)} {r : ℝ}
    (hμ : 0 < μ) (hN : 0 < N) (hg : N ≤ ‖g‖)
    (hv : inner ℝ (tangent g) v ≠ 0) (hw : μ ≤ |inner ℝ (tangent g) w|)
    (hM : ‖w‖ ≤ M) (hd : ‖w - v‖ ≤ r) :
    ∃ ξ : ℝ, |ξ| ≤ ((1 + M / μ) / N) * r ∧
      ∃ a : ℝ, a ≠ 0 ∧ v + ξ • g = a • w := by
  let t := tangent g
  have ht : ‖t‖ = 1 := by
    dsimp only [t, tangent]
    rw [EuclideanPlane.perp.norm_map, norm_smul, Real.norm_eq_abs, abs_inv,
      abs_norm, inv_mul_cancel₀ (hN.trans_le hg).ne']
  have hw' := abs_pos.mp (hμ.trans_le hw)
  let a := inner ℝ t v / inner ℝ t w
  have ha : a ≠ 0 := div_ne_zero hv hw'
  have hmatch : inner ℝ (tangent g) (a • w - v) = 0 := by
    dsimp only [a, t]
    rw [inner_sub_right, real_inner_smul_right, div_mul_cancel₀ _ hw', sub_self]
  obtain ⟨ξ, he⟩ := parallelToNormal (hN.trans_le hg) hmatch
  have hline : v + ξ • g = a • w := by rw [← he, add_sub_cancel]
  refine ⟨ξ, ?_, a, ha, hline⟩
  have hcoef : |a - 1| ≤ r / μ := by
    dsimp only [a]
    rw [div_sub_one hw', abs_div, ← inner_sub_right]
    have h := abs_real_inner_le_norm t (v - w)
    rw [ht, one_mul, norm_sub_rev] at h
    exact div_le_div₀ ((norm_nonneg _).trans hd) (h.trans hd) hμ hw
  have hsplit : a • w - v = (a - 1) • w + (w - v) := by
    rw [sub_smul, one_smul, sub_add_sub_cancel]
  have hsize : |ξ| * N ≤ (1 + M / μ) * r := by
    calc
      _ ≤ |ξ| * ‖g‖ := mul_le_mul_of_nonneg_left hg (abs_nonneg _)
      _ = ‖a • w - v‖ := by rw [he, norm_smul, Real.norm_eq_abs]
      _ ≤ ‖(a - 1) • w‖ + ‖w - v‖ := by
        rw [hsplit]
        exact norm_add_le _ _
      _ ≤ r / μ * M + r := by
        rw [norm_smul, Real.norm_eq_abs]
        exact add_le_add (mul_le_mul hcoef hM (norm_nonneg _) ((abs_nonneg _).trans hcoef)) hd
      _ = _ := by ring
  rw [div_mul_eq_mul_div]
  exact (le_div_iff₀ hN).mpr hsize

/-- Helper for eq:planar-line. A modulus for the signed secant variation
also controls the coefficient of the gradient in the next line. -/
private theorem StepBounds.tiltOfVariation (b : StepBounds it μ N M A)
    {D : ℝ} {e : ℕ → ℝ} (hD : 0 < D)
    (hd : ∀ᶠ k in atTop, ∃ a : ℝ, |a| = 1 ∧
      ‖a • secantSlope it (k + 1) - secantSlope it k‖ ≤ D * e k) :
    ∃ K > 0, ∀ᶠ k in atTop, ∃ ξ : ℝ, |ξ| ≤ K * e k ∧
      ∃ a : ℝ, a ≠ 0 ∧ secantSlope it k + ξ • gradAt it (k + 1) =
        a • secantSlope it (k + 1) := by
  have hhalf := half_pos b.muPos
  have hc := div_pos (add_pos zero_lt_one (div_pos b.upperPos hhalf)) b.lowerPos
  refine ⟨_, mul_pos hc hD, ?_⟩
  filter_upwards [b.transverse, hd] with k hk hvar
  obtain ⟨σ, hσ, hclose⟩ := hvar
  have hne := abs_pos.mp (hhalf.trans_le hk.2.1)
  have hu : μ / 2 ≤ |inner ℝ (tangent (gradAt it (k + 1))) (σ • secantSlope it (k + 1))| := by
    rw [real_inner_smul_right, abs_mul, hσ, one_mul]
    exact hk.2.2
  have hbound : ‖σ • secantSlope it (k + 1)‖ ≤ M := by
    rw [norm_smul, Real.norm_eq_abs, hσ, one_mul]
    exact b.upper (k + 1)
  obtain ⟨ξ, hξ, a, ha, he⟩ :=
    tiltOfClose hhalf b.lowerPos (b.lower (k + 1)) hne hu hbound hclose
  have hσ' : σ ≠ 0 := abs_pos.mp (hσ.symm ▸ zero_lt_one)
  rw [smul_smul] at he
  refine ⟨ξ, ?_, a * σ, mul_ne_zero ha hσ', he⟩
  rwa [mul_assoc]

/-- Helper for thm:planar-convergence. The next secant line has a representative
`vₖ + ξ gₖ₊₁` with the first-order bound in eq:planar-line. -/
theorem StepBounds.lineTilt (b : StepBounds it μ N M A) {D : ℝ} (hD : 0 < D)
    (hd : ∀ k, ∃ a : ℝ, |a| = 1 ∧ ‖a • secantSlope it (k + 1) - secantSlope it k‖ ≤
      D * (‖step it k‖ + ‖step it (k + 1)‖)) :
    ∃ K > 0, ∀ᶠ k in atTop, ∃ ξ : ℝ, |ξ| ≤ K * (‖step it k‖ + ‖step it (k + 1)‖) ∧
      ∃ a : ℝ, a ≠ 0 ∧ secantSlope it k + ξ • gradAt it (k + 1) =
        a • secantSlope it (k + 1) := by
  exact b.tiltOfVariation hD (Eventually.of_forall hd)

/-- Helper for thm:planar-convergence. The inverse DFP recurrence in
physical displacements and gradient differences. -/
def FollowsDFP (it : DFP.SecantIteration 2) : Prop :=
  ∀ k, it.inverseHessian (k + 1) = Matrix.inverseDFPUpdate (it.inverseHessian k)
    (step it k).ofLp (secant it k).ofLp

/-- Helper for thm:planar-convergence. Curvature of the physical secant
pair is positive at each step. -/
theorem StepBounds.pairingPos (b : StepBounds it μ N M A) (k : ℕ) :
    0 < (step it k).ofLp ⬝ᵥ (secant it k).ofLp := by
  have hc := b.muPos.trans_le (b.curvature k)
  rw [unitStep, secantSlope, normalizedSecantCurvature,
    EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at hc
  simpa only [zero_mul] using (lt_div_iff₀ (sq_pos_of_pos (b.lengthPos k))).mp hc

/-- Helper for thm:planar-convergence. After the inverse DFP update only
the projected line changes. The gradient and metric can both be evaluated
at the preceding iterate. -/
theorem StepBounds.projectionUpdate (b : StepBounds it μ N M A)
    (hd : FollowsDFP it) (k : ℕ) :
    orbitQ it (k + 1) = Q (it.inverseHessian k) (gradAt it k).ofLp (secantSlope it k).ofLp := by
  have hg : (gradAt it (k + 1)).ofLp = (gradAt it k).ofLp + (secant it k).ofLp := by
    rw [secant_def, WithLp.ofLp_sub, add_sub_cancel]
  rw [orbitQ, Nat.add_sub_cancel, hd k, hg,
    Projection.projectionUpdate (it.inverseHessianPosDef k) (b.pairingPos k),
    secantSlope, WithLp.ofLp_smul, scale _ _ _ (inv_ne_zero (b.lengthPos k).ne')]

/-- Helper for thm:planar-convergence. The tilted line has positive
energy, since it is a nonzero multiple of the new normalized secant. -/
private theorem tiltPositive (b : StepBounds it μ N M A) (k : ℕ) {a : ℝ}
    (ha : a ≠ 0) :
    0 < (a • (secantSlope it k).ofLp) ⬝ᵥ
      (it.inverseHessian k *ᵥ (a • (secantSlope it k).ofLp)) := by
  have hv : (secantSlope it k).ofLp ≠ 0 := by
    intro hz
    rw [WithLp.ofLp_eq_zero] at hz
    have hc := b.muPos.trans_le (b.curvature k)
    rw [hz, inner_zero_right] at hc
    exact lt_irrefl _ hc
  simpa only [star_trivial] using
    (it.inverseHessianPosDef k).dotProduct_mulVec_pos (smul_ne_zero ha hv)

/-- Helper for thm:planar-convergence. The exact quotient of two successive
distances in eq:planar-ratio, expressed using the normalized curvature,
the endpoint projection and the energy. -/
theorem StepBounds.ratio (b : StepBounds it μ N M A) (hd : FollowsDFP it) (k : ℕ)
    (hq : 0 < orbitQ it (k + 1)) {ξ a : ℝ} (ha : a ≠ 0)
    (he : secantSlope it k + ξ • gradAt it (k + 1) = a • secantSlope it (k + 1)) :
    let curv := inner ℝ (unitStep it k) (secantSlope it k)
    let h := inner ℝ (unitStep it k) (gradAt it (k + 1))
    orbitQ it (k + 2) / orbitQ it (k + 1) =
      curv / (curv + 2 * ξ * h + ξ ^ 2 * energy it (k + 1)) := by
  have hv := b.muPos.trans_le (b.curvature k)
  rw [← secantPairing] at hv
  rw [b.orbitQ_eq] at hq
  have hline := congrArg (WithLp.ofLp (p := 2)) he
  rw [WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.ofLp_smul] at hline
  have ht := tiltPositive b (k + 1) ha
  rw [← hline] at ht
  dsimp only
  rw [b.projectionUpdate hd (k + 1), b.orbitQ_eq k, ← scale _ _ _ ha, ← hline,
    tiltRatio (it.inverseHessianPosDef (k + 1)).isHermitian hv.ne' hq.ne' ξ ht.ne',
    secantPairing, secantPairing, energy]

/-- Helper for thm:planar-convergence. A first-order tilt and a first-order
projection produce a quadratic perturbation of the denominator. -/
theorem tiltError {K r s ξ h E : ℝ}
    (hξ : |ξ| ≤ K * (r + s)) (hh : |h| ≤ A * r) (hE : |E| ≤ 1) :
    |2 * ξ * h + ξ ^ 2 * E| ≤ (4 * K ^ 2 + A ^ 2) * (r ^ 2 + s ^ 2) := by
  have htilt := sq_le_sq' (abs_le.mp hξ).1 (abs_le.mp hξ).2
  have hproj := sq_le_sq' (abs_le.mp hh).1 (abs_le.mp hh).2
  rw [mul_pow] at htilt hproj
  have hsum : (r + s) ^ 2 ≤ 2 * (r ^ 2 + s ^ 2) := by
    linarith only [two_mul_le_add_sq r s]
  have htilt' := htilt.trans (mul_le_mul_of_nonneg_left hsum (sq_nonneg _))
  have hcross := two_mul_le_add_sq |ξ| |h|
  rw [sq_abs, sq_abs] at hcross
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_mul, abs_of_pos zero_lt_two, abs_mul, abs_of_nonneg (sq_nonneg ξ)]
  linarith only [hcross, hproj, htilt', mul_le_mul_of_nonneg_left hE (sq_nonneg ξ),
    mul_nonneg (sq_nonneg A) (sq_nonneg s)]

/-- Helper for thm:planar-convergence. A denominator perturbation smaller
than half the curvature gives a uniform relative error bound. -/
theorem relativeError {c δ r : ℝ} (hμ : 0 < μ) (hc : μ ≤ c)
    (hd : |δ| ≤ r) (hr : r ≤ μ / 2) :
    |c / (c + δ) - 1| ≤ r / (μ / 2) := by
  have hlow : μ / 2 ≤ c + δ := by linarith only [hc, (abs_le.mp hd).1, hr]
  have hpos := (half_pos hμ).trans_le hlow
  rw [div_sub_one hpos.ne', sub_add_cancel_left, abs_div, abs_neg, abs_of_pos hpos]
  exact div_le_div₀ ((abs_nonneg _).trans hd) hd (half_pos hμ) hlow

/-- Helper for thm:planar-convergence. The sum of consecutive squared lengths
remains summable, so every constant multiple of it tends to zero. -/
theorem StepBounds.adjacentSquares (b : StepBounds it μ N M A) (C : ℝ) :
    Summable (fun k ↦ C * (‖step it k‖ ^ 2 + ‖step it (k + 1)‖ ^ 2)) :=
  (b.squares.add ((summable_nat_add_iff 1).mpr b.squares)).mul_left C

/-- Helper for thm:planar-convergence. Combining the exact projection
quotient with eq:planar-line gives the summable relative errors of
eq:planar-ratio. -/
theorem StepBounds.ratioBound (b : StepBounds it μ N M A) (hd : FollowsDFP it)
    {K : ℝ} (htilt : ∀ᶠ k in atTop, ∃ ξ : ℝ, |ξ| ≤ K * (‖step it k‖ + ‖step it (k + 1)‖) ∧
      ∃ a : ℝ, a ≠ 0 ∧ secantSlope it k + ξ • gradAt it (k + 1) =
        a • secantSlope it (k + 1)) :
    ∃ C > 0, ∀ᶠ k in atTop, |orbitQ it (k + 2) / orbitQ it (k + 1) - 1| ≤
      C * (‖step it k‖ ^ 2 + ‖step it (k + 1)‖ ^ 2) := by
  let D := 4 * K ^ 2 + A ^ 2
  have hA := b.projectionPos
  have hD : 0 < D := by
    unfold D
    positivity
  obtain ⟨⟨_, _, hb⟩, _, he⟩ := b.degeneration
  have hs := (b.adjacentSquares D).tendsto_atTop_zero
  have hsmall := hs.eventually (eventually_lt_nhds (half_pos b.muPos))
  have henergy := ((tendsto_add_atTop_iff_nat 1).mpr he).eventually
    (eventually_lt_nhds zero_lt_one)
  refine ⟨D / (μ / 2), div_pos hD (half_pos b.muPos), ?_⟩
  filter_upwards [htilt, (tendsto_add_atTop_nat 1).eventually hb, hsmall, henergy]
    with k ht hk hs' he'
  obtain ⟨ξ, hξ, a, ha, hline⟩ := ht
  have hE : |energy it (k + 1)| ≤ 1 := by
    rw [abs_of_pos (hk.1.trans_le hk.2.1)]
    exact he'.le
  have herr := tiltError hξ (b.right k) hE
  rw [b.ratio hd k hk.1 ha hline, add_assoc, div_mul_eq_mul_div]
  exact relativeError b.muPos (b.curvature k) herr hs'.le

/-- Helper for thm:planar-convergence. Near one, the absolute logarithm is
bounded by twice the relative error. -/
private theorem logNearOne {r : ℝ} (hr : |r - 1| ≤ 1 / 2) :
    |Real.log r| ≤ 2 * |r - 1| := by
  have h := logOneAddQuadraticRemainder hr
  rw [add_sub_cancel] at h
  have hsq := mul_le_mul_of_nonneg_right hr (abs_nonneg (r - 1))
  rw [← sq, sq_abs] at hsq
  linarith only [hsq, (abs_sub_abs_le_abs_sub (Real.log r) (r - 1)).trans h]

/-- Helper for thm:planar-convergence. Summable relative errors of an
eventually positive sequence imply absolutely summable log increments.
No positivity is required at the finitely many exceptional indices. -/
theorem logIncrements {q e : ℕ → ℝ} (hq : ∀ᶠ k in atTop, 0 < q k)
    (he : Summable e) (hrel : ∀ᶠ k in atTop, |q (k + 1) / q k - 1| ≤ e k) :
    Summable (fun k ↦ |Real.log (q (k + 1)) - Real.log (q k)|) := by
  have hs := he.tendsto_atTop_zero.eventually (eventually_lt_nhds (half_pos zero_lt_one))
  apply (he.mul_left 2).of_norm_bounded_eventually_nat
  filter_upwards [hq, (tendsto_add_atTop_nat 1).eventually hq, hs, hrel]
    with k hk hk' hs' hr
  rw [Real.norm_eq_abs, abs_abs, ← Real.log_div hk'.ne' hk.ne']
  exact (logNearOne (hr.trans hs'.le)).trans (mul_le_mul_of_nonneg_left hr zero_le_two)

/-- Helper for thm:planar-convergence. The Cauchy limit of the logarithms
exponentiates to a strictly positive limit of the original sequence. -/
theorem positiveLimit {q : ℕ → ℝ} (hq : ∀ᶠ k in atTop, 0 < q k)
    (hs : Summable (fun k ↦ |Real.log (q (k + 1)) - Real.log (q k)|)) :
    ∃ l > 0, Tendsto q atTop (𝓝 l) := by
  have hd : Summable (fun k ↦ dist (Real.log (q k)) (Real.log (q (k + 1)))) := by
    simpa only [Real.dist_eq, abs_sub_comm] using hs
  obtain ⟨l, hl⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_summable_dist hd)
  refine ⟨Real.exp l, Real.exp_pos _, ?_⟩
  apply ((Real.continuous_exp.tendsto l).comp hl).congr'
  filter_upwards [hq] with k hk
  exact Real.exp_log hk

/-- Helper for thm:planar-convergence. Under the hypotheses of a failed
convergence, the exact DFP quotient forces a positive limit of `Qₖ`. -/
theorem StepBounds.positiveLimit (b : StepBounds it μ N M A)
    (hd : FollowsDFP it) (hf : ContDiff ℝ 2 it.objective)
    (hh : ∀ x v, μ * ‖v‖ ^ 2 ≤ inner ℝ (fderiv ℝ (gradient it.objective) x v) v)
    (hmem : ∀ k, it.objective (it.point k) ≤ it.objective (it.point 0))
    (hLip : LocallyLipschitzOn {z | it.objective z ≤ it.objective (it.point 0)}
      (fderiv ℝ (gradient it.objective))) :
    ∃ l > 0, Tendsto (orbitQ it) atTop (𝓝 l) := by
  obtain ⟨D, hD, hvar⟩ := b.secantVariation hf hh hmem hLip
  obtain ⟨_, _, htilt⟩ := b.lineTilt hD hvar
  obtain ⟨C, _, hratio⟩ := b.ratioBound hd htilt
  obtain ⟨_, _, hbound⟩ := b.degeneration.1
  have hq : ∀ᶠ k in atTop, 0 < orbitQ it (k + 1) :=
    (tendsto_add_atTop_nat 1).eventually (hbound.mono fun _ h ↦ h.1)
  have hlog := logIncrements hq (b.adjacentSquares C) hratio
  obtain ⟨l, hl, ht⟩ := Projection.positiveLimit hq hlog
  exact ⟨l, hl, (tendsto_add_atTop_iff_nat 1).mp ht⟩

/-- Helper for thm:planar-convergence. Lemma 9 and the projection quotient
give incompatible limits for the same sequence of squared distances. -/
theorem tendstoMinimizer (it : DFP.SecantIteration 2) {c₁ c₂ : ℝ}
    (hd : FollowsDFP it) (hf : ContDiff ℝ 2 it.objective) (hμ : 0 < μ)
    (hh : ∀ x v, μ * ‖v‖ ^ 2 ≤ inner ℝ (fderiv ℝ (gradient it.objective) x v) v)
    (hs : ∀ k, 0 < it.stepLength k)
    (hw : ∀ k, LineSearch.IsWeakWolfe c₁ c₂ it.objective
      (it.point k) (it.point (k + 1) - it.point k))
    (hLip : LocallyLipschitzOn {z | it.objective z ≤ it.objective (it.point 0)}
      (fderiv ℝ (gradient it.objective)))
    {xstar : EuclideanSpace ℝ (Fin 2)} (hmin : ∀ x, it.objective xstar ≤ it.objective x) :
    Tendsto it.point atTop (𝓝 xstar) := by
  by_contra hnot
  obtain ⟨_, _, _, b⟩ := stepBoundsOfNonconvergence it hf hμ hh hs hw hmin hnot
  have hmem (k : ℕ) : it.objective (it.point k) ≤ it.objective (it.point 0) :=
    it.objectiveValuesAntitoneOfWeakWolfe hs hw (Nat.zero_le k)
  obtain ⟨l, hl, ht⟩ := b.positiveLimit hd hf hh hmem hLip
  exact hl.ne' (tendsto_nhds_unique ht b.degeneration.2.1)

/-- Helper for thm:planar-convergence. A nonstationary physical DFP orbit
has the positive definite matrices and secant equations needed for the
projection argument. Its displacements and gradient changes are unchanged. -/
theorem secantOrbit
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} {α : ℕ → ℝ}
    {x g : ℕ → EuclideanSpace ℝ (Fin 2)} {H : ℕ → Matrix (Fin 2) (Fin 2) ℝ}
    (orbit : DFP.IsOrbit f α x g H) {c₁ c₂ : ℝ}
    (hH₀ : (H 0).PosDef) (hg : ∀ k, g k ≠ 0)
    (hw : ∀ k, LineSearch.IsWeakWolfe c₁ c₂ f (x k) (x (k + 1) - x k)) :
    ∃ it : DFP.SecantIteration 2, it.objective = f ∧ it.point = x ∧ it.stepLength = α ∧
      it.inverseHessian = H ∧ FollowsDFP it := by
  have hp := rawOrbitPositiveDefinite orbit hH₀ hg hw
  have hs (k : ℕ) : x (k + 1) - x k = DFP.steps α (DFP.directions H g) k := by
    rw [orbit.pointSucc k, add_sub_cancel_left]
  have hy (k : ℕ) : gradient f (x (k + 1)) - gradient f (x k) = DFP.gradientChanges g k := by
    rw [(orbit.gradientAt (k + 1)).gradient, (orbit.gradientAt k).gradient,
      DFP.gradientChanges_apply]
  have hn : ∀ k, DFP.gradients f x k ≠ 0 := by rwa [orbit.gradients_eq]
  have hx (k : ℕ) :
      x (k + 1) = x k + DFP.steps α (DFP.directions H (DFP.gradients f x)) k := by
    rw [orbit.gradients_eq]
    exact orbit.pointSucc k
  have hsec (k : ℕ) : H (k + 1) *ᵥ (gradient f (x (k + 1)) - gradient f (x k)).ofLp =
      (x (k + 1) - x k).ofLp := by
    have hsy := rawOrbitSecantCurvaturePos orbit k (hp k) (hg k) (hw k)
    have hden := (hp k).inverseDFPUpdate_denominator_pos hsy
    rw [hy, hs, orbit.inverseHessianSucc k]
    exact Matrix.inverseDFPUpdate_mulVec_secant hden.ne' hsy.ne'
  let it : DFP.SecantIteration 2 := {
    objective := f
    stepLength := α
    point := x
    inverseHessian := H
    gradientNeZero := hn
    inverseHessianPosDef := hp
    pointSucc := hx
    secant := hsec
  }
  refine ⟨it, rfl, rfl, rfl, rfl, ?_⟩
  intro k
  simpa only [step_def, secant_def, it, hs, hy] using orbit.inverseHessianSucc k

/-- Helper for thm:planar-convergence. The projection proof transferred
back to the nonstationary branch of the original algebraic orbit. -/
theorem nonstationaryLimit
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} {α : ℕ → ℝ}
    {x g : ℕ → EuclideanSpace ℝ (Fin 2)} {H : ℕ → Matrix (Fin 2) (Fin 2) ℝ}
    (orbit : DFP.IsOrbit f α x g H) {c₁ c₂ : ℝ}
    (hf : ContDiff ℝ 2 f) (hμ : 0 < μ)
    (hh : ∀ z v, μ * ‖v‖ ^ 2 ≤ inner ℝ (fderiv ℝ (gradient f) z v) v)
    (hH₀ : (H 0).PosDef) (hg : ∀ k, g k ≠ 0)
    (hw : ∀ k, LineSearch.IsWeakWolfe c₁ c₂ f (x k) (x (k + 1) - x k))
    (hLip : LocallyLipschitzOn {z | f z ≤ f (x 0)} (fderiv ℝ (gradient f)))
    {xstar : EuclideanSpace ℝ (Fin 2)} (hmin : ∀ z, f xstar ≤ f z) :
    Tendsto x atTop (𝓝 xstar) ∧ Tendsto (fun k ↦ ‖gradient f (x k)‖) atTop (𝓝 0) := by
  obtain ⟨it, hf', hx, hα, _, hd⟩ := secantOrbit orbit hH₀ hg hw
  have hs := orbit.stepLengthPos
  subst f x α
  have ht := tendstoMinimizer it hd hf hμ hh hs hw hLip hmin
  have horder : (2 : WithTop ℕ∞) = (1 : ℕ∞) + 1 := by norm_num
  rw [horder] at hf
  have hgrad : ContDiff ℝ 1 (gradient it.objective) := hf.gradient_succ
  refine ⟨ht, ?_⟩
  simpa only [Function.comp_def, gradientZeroOfGlobalMinimizer hmin, norm_zero] using
    ((hgrad.continuous.tendsto xstar).comp ht).norm

end Projection

/-- thm:planar-convergence (Theorem 2). In the plane a locally Lipschitz
Hessian gives convergence or a finite stationary iterate under weak Wolfe. -/
theorem planarConvergence
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} {α : ℕ → ℝ}
    {x g : ℕ → EuclideanSpace ℝ (Fin 2)} {H : ℕ → Matrix (Fin 2) (Fin 2) ℝ}
    (orbit : DFP.IsOrbit f α x g H) {μ c₁ c₂ : ℝ}
    (hf : ContDiff ℝ 2 f) (hμ : 0 < μ)
    (hHessian : ∀ z v, μ * ‖v‖ ^ 2 ≤ inner ℝ (fderiv ℝ (gradient f) z v) v)
    (hH₀ : (H 0).PosDef)
    (hWolfe : ∀ k, LineSearch.IsWeakWolfe c₁ c₂ f (x k) (x (k + 1) - x k))
    (hNeighborhood : ∃ U : Set (EuclideanSpace ℝ (Fin 2)), IsOpen U ∧
      {z | f z ≤ f (x 0)} ⊆ U ∧ LocallyLipschitzOn U (fderiv ℝ (gradient f))) :
    ∃ xstar, (∀ z, f xstar ≤ f z) ∧ (∀ y, (∀ z, f y ≤ f z) → y = xstar) ∧
      ((∃ K : ℕ, gradient f (x K) = 0 ∧ x K = xstar ∧ ∀ k, K ≤ k → x k = xstar) ∨
        ((∀ k, gradient f (x k) ≠ 0) ∧ Tendsto x atTop (𝓝 xstar) ∧
          Tendsto (fun k ↦ ‖gradient f (x k)‖) atTop (𝓝 0))) := by
  by_cases hhit : ∃ K, gradient f (x K) = 0
  · obtain ⟨K, hK⟩ := hhit
    obtain ⟨hmin, hu, htail⟩ := DFPWolfe.Support.PolarOrbit.planarStationaryTail orbit hf hμ hHessian hK
    exact ⟨x K, hmin, hu, Or.inl ⟨K, hK, rfl, htail⟩⟩
  · have hn (k : ℕ) : gradient f (x k) ≠ 0 := fun h ↦ hhit ⟨k, h⟩
    have hg (k : ℕ) : g k ≠ 0 := by
      rw [← (orbit.gradientAt k).gradient]
      exact hn k
    obtain ⟨xstar, hmin, hu⟩ :=
      DFP.PlanarConvergence.existsUniqueGlobalMinimizerOfHessian hf hμ hHessian
    obtain ⟨_, _, hsub, hLip⟩ := hNeighborhood
    have ht := Projection.nonstationaryLimit orbit hf hμ hHessian hH₀ hg hWolfe
      (hLip.mono hsub) hmin
    exact ⟨xstar, hmin, hu, Or.inr ⟨hn, ht⟩⟩

/-- Helper for thm:planar-convergence. The conclusion of Theorem 2 with
strong convexity and local Lipschitz continuity stated directly for the Hessian. -/
theorem planarConvergenceOfStrongConvex
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} {α : ℕ → ℝ}
    {x g : ℕ → EuclideanSpace ℝ (Fin 2)} {H : ℕ → Matrix (Fin 2) (Fin 2) ℝ}
    (orbit : DFP.IsOrbit f α x g H) {μ c₁ c₂ : ℝ}
    (hf : ContDiff ℝ 2 f) (hμ : 0 < μ)
    (hstrong : StrongConvexOn Set.univ μ f)
    (hH₀ : (H 0).PosDef)
    (hWolfe : ∀ k, LineSearch.IsWeakWolfe c₁ c₂ f (x k) (x (k + 1) - x k))
    (hNeighborhood : ∃ U : Set (EuclideanSpace ℝ (Fin 2)), IsOpen U ∧
      {z | f z ≤ f (x 0)} ⊆ U ∧ LocallyLipschitzOn U (hessian f)) :
    ∃ xstar, (∀ z, f xstar ≤ f z) ∧ (∀ y, (∀ z, f y ≤ f z) → y = xstar) ∧
      ((∃ K : ℕ, gradient f (x K) = 0 ∧ x K = xstar ∧ ∀ k, K ≤ k → x k = xstar) ∨
        ((∀ k, gradient f (x k) ≠ 0) ∧ Tendsto x atTop (𝓝 xstar) ∧
          Tendsto (fun k ↦ ‖gradient f (x k)‖) atTop (𝓝 0))) := by
  have hh := DFP.PlanarConvergence.SecantDegeneration.hessianLowerBound_of_strongConvex hf hstrong
  apply planarConvergence orbit hf hμ hh hH₀ hWolfe
  have he : hessian f = fderiv ℝ (gradient f) := funext (hessian_def f)
  rwa [he] at hNeighborhood

namespace Projection

open DFP.PlanarConvergence
open DFP.PlanarConvergence.SecantDegeneration

variable {it : DFP.SecantIteration 2} {μ N M A β L : ℝ}

/-- Helper for eq:planar-line. With a Hölder Hessian the normalized secant
is within `O(‖s‖ ^ β)` of the Hessian applied to the common unit tangent,
up to the same orientation as the step. -/
private theorem orientedHolderBound
    (H : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
    (s y t : EuclideanSpace ℝ (Fin 2)) {σ E : ℝ}
    (hs : 0 < ‖s‖) (hs' : ‖s‖ ≤ 1) (hβ : β ≤ 1) (hσ : |σ| = 1)
    (hH : ‖H‖ ≤ M) (hE : 0 ≤ E)
    (ht : ‖y - H s‖ ≤ L * ‖s‖ ^ (1 + β))
    (ha : ‖σ • (‖s‖⁻¹ • s) - t‖ ≤ E * ‖s‖) :
    ‖σ • (‖s‖⁻¹ • y) - H t‖ ≤ (L + M * E) * ‖s‖ ^ β := by
  have hscale : ‖s‖ ≤ ‖s‖ ^ β := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hs hs' hβ
  have hrem : ‖y - H s‖ ≤ L * ‖s‖ ^ β / ‖s‖ * ‖s‖ ^ 2 := by
    apply ht.trans_eq
    rw [Real.rpow_add hs, Real.rpow_one]
    field_simp
  apply (orientedSecantTaylorBound H s y t (norm_pos_iff.mp hs) hσ hH hrem ha).trans
  rw [add_mul, div_mul_cancel₀ _ hs.ne', add_mul]
  exact add_le_add le_rfl
    (mul_le_mul_of_nonneg_left hscale (mul_nonneg ((norm_nonneg _).trans hH) hE))

/-- Helper for eq:planar-line. The same Hölder constant controls the two
gradient remainders at the two endpoints of a displacement. -/
private theorem holderRemainders {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin 2)} (hf : ContDiff ℝ 2 f)
    {S : Set (EuclideanSpace ℝ (Fin 2))} (hS : Convex ℝ S)
    (hmem : ∀ k, x k ∈ S) (hβ : 0 ≤ β) (hL : 0 ≤ L)
    (hholder : ∀ z ∈ S, ∀ w ∈ S, ‖hessian f z - hessian f w‖ ≤ L * ‖z - w‖ ^ β)
    (k : ℕ) :
    let s := x (k + 1) - x k
    let y := gradient f (x (k + 1)) - gradient f (x k)
    ‖y - hessian f (x (k + 1)) s‖ ≤ L * ‖s‖ ^ (1 + β) ∧
      ‖y - hessian f (x k) s‖ ≤ L * ‖s‖ ^ (1 + β) := by
  have ht (i j : ℕ) :=
    DFP.Polar.HolderSharpness.norm_gradientRemainder_le_on_convex hf hS hL hβ
      hholder (hmem i) (hmem j)
  refine ⟨?_, ht k (k + 1)⟩
  have h := ht (k + 1) k
  rw [← neg_sub (x (k + 1)) (x k),
    ← neg_sub (gradient f (x (k + 1))) (gradient f (x k)),
    map_neg, neg_sub_neg, norm_sub_rev, norm_neg] at h
  exact h

/-- Helper for eq:planar-line. Comparing both secants at the shared endpoint
gives a tilt of order `ℓₖ ^ β + ℓₖ₊₁ ^ β` on a nonconvergent orbit. -/
theorem StepBounds.holderLineTilt (b : StepBounds it μ N M A)
    (hf : ContDiff ℝ 2 it.objective)
    (hh : ∀ x v, μ * ‖v‖ ^ 2 ≤ inner ℝ (fderiv ℝ (gradient it.objective) x v) v)
    (hmem : ∀ k, it.objective (it.point k) ≤ it.objective (it.point 0))
    (hβ : β ∈ Set.Ioc (0 : ℝ) 1) (hL : 0 ≤ L)
    (hholder : ∀ x ∈ {z | it.objective z ≤ it.objective (it.point 0)},
      ∀ y ∈ {z | it.objective z ≤ it.objective (it.point 0)},
        ‖hessian it.objective x - hessian it.objective y‖ ≤ L * ‖x - y‖ ^ β) :
    ∃ K > 0, ∀ᶠ k in atTop, ∃ ξ : ℝ,
      |ξ| ≤ K * (‖step it k‖ ^ β + ‖step it (k + 1)‖ ^ β) ∧
        ∃ a : ℝ, a ≠ 0 ∧ secantSlope it k + ξ • gradAt it (k + 1) =
          a • secantSlope it (k + 1) := by
  obtain ⟨B, hB, hbound⟩ := uniformDifferentialBoundsOnSublevel hf b.muPos hh (it.point 0)
  have he := div_pos (mul_pos zero_lt_two b.projectionPos) b.lowerPos
  have hconv := convexInitialSublevel hf b.muPos hh (it.point 0)
  have hsmall := b.limit.eventually_lt_const zero_lt_one
  apply b.tiltOfVariation (add_pos_of_nonneg_of_pos hL (mul_pos hB he))
  filter_upwards [hsmall, (tendsto_add_atTop_nat 1).eventually hsmall] with k hk hk'
  let H := hessian it.objective (it.point (k + 1))
  have hH : ‖H‖ ≤ B := by
    simp only [H, hessian_def]
    exact (hbound _ (hmem (k + 1))).2
  have ht := holderRemainders (x := it.point) hf hconv hmem hβ.1.le hL hholder
  have hleft : ‖secant it k - H (step it k)‖ ≤ L * ‖step it k‖ ^ (1 + β) := by
    simpa only [step_def, secant_def, H] using (ht k).1
  have hright : ‖secant it (k + 1) - H (step it (k + 1))‖ ≤
      L * ‖step it (k + 1)‖ ^ (1 + β) := by
    simpa only [step_def, secant_def, H] using (ht (k + 1)).2
  obtain ⟨hu, hu'⟩ := b.alignment k
  exact compareOrientations (tangentOrientationAbs _ _) (tangentOrientationAbs _ _)
    (orientedHolderBound H _ _ _ (b.lengthPos k) hk.le hβ.2
      (tangentOrientationAbs _ _) hH he.le hleft hu)
    (orientedHolderBound H _ _ _ (b.lengthPos (k + 1)) hk'.le hβ.2
      (tangentOrientationAbs _ _) hH he.le hright hu')

/-- Helper for eq:planar-ratio. Multiplying the tilt modulus by the preceding
length gives the sum of the two powers of order `1 + β` as an upper bound
up to a factor of two. -/
private theorem mixedPower {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (hβ : 0 ≤ β) :
    (r ^ β + s ^ β) * r ≤ 2 * (r ^ (1 + β) + s ^ (1 + β)) := by
  rw [Real.rpow_add hr, Real.rpow_add hs, Real.rpow_one, Real.rpow_one]
  rcases le_total r s with h | h
  · have hcross := mul_le_mul_of_nonneg_left h (Real.rpow_nonneg hs.le β)
    linarith only [hcross, mul_nonneg hr.le (Real.rpow_nonneg hr.le β),
      mul_nonneg hs.le (Real.rpow_nonneg hs.le β)]
  · have hcross := mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hs.le h hβ) hr.le
    linarith only [hcross, mul_nonneg hs.le (Real.rpow_nonneg hs.le β)]

/-- Helper for eq:planar-ratio. The bound on the energy from Lemma 9 keeps
the term quadratic in the tilt subordinate to the mixed term, even for
`β < 1`. -/
private theorem holderTiltError {K B r s ξ h E : ℝ}
    (hr : 0 < r) (hs : 0 < s) (hβ : 0 ≤ β) (hK : 0 < K) (hB : 0 < B) (hA : 0 < A)
    (hξ : |ξ| ≤ K * (r ^ β + s ^ β)) (hsmall : K * (r ^ β + s ^ β) ≤ 1)
    (hs' : s ≤ 1) (hh : |h| ≤ A * r) (hE : |E| ≤ B * r * s) :
    |2 * ξ * h + ξ ^ 2 * E| ≤
      (2 * A + B) * K * 2 * (r ^ (1 + β) + s ^ (1 + β)) := by
  have he : |E| ≤ B * r := hE.trans (mul_le_of_le_one_right (mul_pos hB hr).le hs')
  have hsquare : ξ ^ 2 ≤ |ξ| := by
    rw [← sq_abs, sq]
    exact mul_le_of_le_one_right (abs_nonneg _) (hξ.trans hsmall)
  calc
    _ ≤ |2 * ξ * h| + |ξ ^ 2 * E| := abs_add_le _ _
    _ ≤ 2 * |ξ| * (A * r) + |ξ| * (B * r) := by
      rw [abs_mul, abs_mul, abs_of_pos zero_lt_two, abs_mul, abs_of_nonneg (sq_nonneg ξ)]
      exact add_le_add (mul_le_mul_of_nonneg_left hh (mul_nonneg zero_le_two (abs_nonneg _)))
        (mul_le_mul hsquare he (abs_nonneg _) (abs_nonneg _))
    _ = (2 * A + B) * (|ξ| * r) := by ring
    _ ≤ (2 * A + B) * (K * (r ^ β + s ^ β) * r) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hξ hr.le)
        (add_pos (mul_pos zero_lt_two hA) hB).le
    _ = (2 * A + B) * K * ((r ^ β + s ^ β) * r) := by ring
    _ ≤ _ := by
      rw [mul_assoc ((2 * A + B) * K) 2]
      exact mul_le_mul_of_nonneg_left (mixedPower hr hs hβ)
        (mul_pos (add_pos (mul_pos zero_lt_two hA) hB) hK).le

/-- Helper for eq:planar-ratio. The sum of any fixed positive powers of
adjacent lengths tends to zero, even after multiplication by a constant. -/
private theorem StepBounds.adjacentPowerLimit (b : StepBounds it μ N M A)
    {p : ℝ} (hp : 0 < p) (C : ℝ) :
    Tendsto (fun k ↦ C * (‖step it k‖ ^ p + ‖step it (k + 1)‖ ^ p)) atTop (𝓝 0) := by
  have ht := b.limit.rpow_const_nhds_zero hp
  simpa only [add_zero, mul_zero] using
    (ht.add ((tendsto_add_atTop_iff_nat 1).mpr ht)).const_mul C

/-- Helper for eq:planar-ratio. A Hölder tilt of the next line produces
relative distance errors of order `ℓₖ ^ (1 + β) + ℓₖ₊₁ ^ (1 + β)`. -/
theorem StepBounds.holderRatioBound (b : StepBounds it μ N M A) (hd : FollowsDFP it)
    {K : ℝ} (hK : 0 < K) (hβ : 0 < β)
    (htilt : ∀ᶠ k in atTop, ∃ ξ : ℝ,
      |ξ| ≤ K * (‖step it k‖ ^ β + ‖step it (k + 1)‖ ^ β) ∧
        ∃ a : ℝ, a ≠ 0 ∧ secantSlope it k + ξ • gradAt it (k + 1) =
          a • secantSlope it (k + 1)) :
    ∃ C > 0, ∀ᶠ k in atTop, |orbitQ it (k + 2) / orbitQ it (k + 1) - 1| ≤
      C * (‖step it k‖ ^ (1 + β) + ‖step it (k + 1)‖ ^ (1 + β)) := by
  obtain ⟨B, hB, hb⟩ := b.degeneration.1
  let D := (2 * A + B) * K * 2
  have hD : 0 < D := mul_pos (mul_pos
    (add_pos (mul_pos zero_lt_two b.projectionPos) hB) hK) zero_lt_two
  have hsmall := (b.adjacentPowerLimit hβ K).eventually_lt_const zero_lt_one
  have hstep := (tendsto_add_atTop_nat 1).eventually (b.limit.eventually_lt_const zero_lt_one)
  have hden := (b.adjacentPowerLimit (add_pos zero_lt_one hβ) D).eventually_lt_const
    (half_pos b.muPos)
  refine ⟨D / (μ / 2), div_pos hD (half_pos b.muPos), ?_⟩
  filter_upwards [htilt, (tendsto_add_atTop_nat 1).eventually hb, hsmall, hstep, hden]
    with k ht hk hs hl hδ
  obtain ⟨ξ, hξ, a, ha, hline⟩ := ht
  have he : |energy it (k + 1)| ≤ B * ‖step it k‖ * ‖step it (k + 1)‖ := by
    rw [abs_of_pos (hk.1.trans_le hk.2.1)]
    simpa only [Nat.add_sub_cancel] using hk.2.2
  have herr := holderTiltError (b.lengthPos k) (b.lengthPos (k + 1))
    hβ.le hK hB b.projectionPos hξ hs.le hl.le (b.right k) he
  rw [b.ratio hd k hk.1 ha hline, add_assoc, div_mul_eq_mul_div]
  exact relativeError b.muPos (b.curvature k) herr hδ.le

/-- Helper for eq:planar-ratio. When the distances vanish, the absolute
relative changes cannot be summable even after deleting the first term. -/
theorem StepBounds.relativeNotSummable (b : StepBounds it μ N M A) :
    ¬ Summable (fun k ↦ |orbitQ it (k + 2) / orbitQ it (k + 1) - 1|) := by
  intro h
  obtain ⟨⟨_, _, hb⟩, hzero, _⟩ := b.degeneration
  have hq : ∀ᶠ k in atTop, 0 < orbitQ it (k + 1) :=
    (tendsto_add_atTop_nat 1).eventually (hb.mono fun _ hk ↦ hk.1)
  have hlog := logIncrements hq h (Eventually.of_forall fun _ ↦ le_rfl)
  obtain ⟨l, hl, ht⟩ := Projection.positiveLimit hq hlog
  exact hl.ne' (tendsto_nhds_unique ((tendsto_add_atTop_iff_nat 1).mp ht) hzero)

/-- Helper for eq:planar-ratio. Under a Hölder Hessian, nonconvergence
forces divergence of the sum of powers of order `1 + β` of the step lengths.
The distance ratio is controlled by those powers at adjacent steps. -/
theorem holderProjectionEstimate (it : DFP.SecantIteration 2) {c₁ c₂ : ℝ}
    (hd : FollowsDFP it) (hf : ContDiff ℝ 2 it.objective)
    (hstrong : StrongConvexOn Set.univ μ it.objective) (hμ : 0 < μ)
    (hs : ∀ k, 0 < it.stepLength k)
    (hw : ∀ k, LineSearch.IsWeakWolfe c₁ c₂ it.objective
      (it.point k) (it.point (k + 1) - it.point k))
    (hβ : β ∈ Set.Ioc (0 : ℝ) 1) (hL : 0 ≤ L)
    (hholder : ∀ x ∈ {z | it.objective z ≤ it.objective (it.point 0)},
      ∀ y ∈ {z | it.objective z ≤ it.objective (it.point 0)},
        ‖hessian it.objective x - hessian it.objective y‖ ≤ L * ‖x - y‖ ^ β)
    {xstar : EuclideanSpace ℝ (Fin 2)} (hmin : ∀ x, it.objective xstar ≤ it.objective x)
    (hnot : ¬ Tendsto it.point atTop (𝓝 xstar)) :
    (∃ C > 0, ∀ᶠ k in atTop, |orbitQ it (k + 2) / orbitQ it (k + 1) - 1| ≤
      C * (‖step it k‖ ^ (1 + β) + ‖step it (k + 1)‖ ^ (1 + β))) ∧
    ¬ Summable (fun k ↦ ‖step it k‖ ^ (1 + β)) := by
  have hh := hessianLowerBound_of_strongConvex hf hstrong
  obtain ⟨_, _, _, b⟩ := stepBoundsOfNonconvergence it hf hμ hh hs hw hmin hnot
  have hmem (k : ℕ) : it.objective (it.point k) ≤ it.objective (it.point 0) :=
    it.objectiveValuesAntitoneOfWeakWolfe hs hw (Nat.zero_le k)
  obtain ⟨_, hK, ht⟩ := b.holderLineTilt hf hh hmem hβ hL hholder
  obtain ⟨C, hC, hr⟩ := b.holderRatioBound hd hK hβ.1 ht
  refine ⟨⟨C, hC, hr⟩, ?_⟩
  intro h
  apply b.relativeNotSummable
  have hp := (h.add ((summable_nat_add_iff 1).mpr h)).mul_left C
  apply hp.of_norm_bounded_eventually_nat
  simpa only [Real.norm_eq_abs, abs_abs] using hr

end Projection

end DFPWolfe.AdaptivePolar
