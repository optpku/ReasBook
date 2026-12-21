/-
Copyright (c) 2026 Zichen Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang
-/
module

public import DFPWolfe.AdaptivePolar.Construction.Parameters

/-!
# Theorem 1 and Corollary 8. Sharpness, extension and identity initialization
-/

@[expose] public section
noncomputable section

open Filter
open scoped Matrix Topology ContDiff

namespace DFPWolfe.AdaptivePolar

open DFP.Polar.General

namespace Adaptive

variable {p : Reference} {a₀ A₀ c₁ c₂ β τ κ : ℝ}

/-- Helper for thm:main. Each positive radial excess makes the radii strictly
decreasing, so the quadratic endpoint values stay in the initial sublevel. -/
theorem Data.decreasing (d : Data p a₀ A₀ c₁ c₂ β τ κ) (ha : 0 < a₀) :
    StrictAnti (radius p β τ) := by
  apply strictAnti_nat_of_succ_lt
  intro k
  have hw : 1 < factor p β τ k :=
    sub_pos.mp ((div_pos (sq_pos_of_pos (d.positive k)) ha).trans_le (d.margins k).2.2.1)
  rw [d.balance k]
  exact lt_mul_of_one_lt_left (zero_lt_one.trans (d.outside (k + 1))) hw

/-- Helper for lem:fixed-geometry. Every reference family admits a uniform
separation constant, convergent radial products, strictly decreasing radii
tending to one and the full unit circle as its cluster set. Both physical
Wolfe ratios have errors at most `C τⱼ^(1+β)` simultaneously in every
cycle and all sufficiently small initial scales. -/
theorem fixedGeometry (p : Reference) {β : ℝ} (hβ : 0 < β) (hβ' : β < 1) :
    ∃ d > 0, ∃ D > 0, ∃ c₂ ∈ Set.Ioo (1 / 4 : ℝ) 1, ∃ κ > 0, ∃ C > 0, ∃ ε > 0,
      ∀ τ : ℝ, 0 < τ → τ < ε →
        Data p d D (1 / 4) c₂ β τ κ ∧
        (∀ k, HasProd (fun j : ℕ ↦ factor p β τ (k + j)) (radius p β τ k)) ∧
        StrictAnti (radius p β τ) ∧ Tendsto (radius p β τ) atTop (𝓝 1) ∧
        (∀ x, MapClusterPt x atTop (point p β τ) ↔ ‖x‖ = 1) ∧
        (∀ k m, k ≠ m → κ * max (b p β τ k) (b p β τ m) ≤ dist (point p β τ k) (point p β τ m)) ∧
        ∀ j, let R := C * (p.orbit β τ j).1 ^ (1 + β)
             RatioBounds p β τ (2 * j) p.evenWeight R ∧
               RatioBounds p β τ (2 * j + 1) p.oddWeight R := by
  obtain ⟨⟨hE, hE'⟩, hO, hO'⟩ := p.weightBounds
  have hq : (1 / 4 : ℝ) < 1 := by norm_num
  obtain ⟨c₂, hlow, hhigh⟩ := exists_between (max_lt hq (max_lt hE' hO'))
  obtain ⟨hc, he, ho⟩ := (max_lt_iff.mp hlow).imp_right max_lt_iff.mp
  have hbase : 1 / 4 < (1 + p.evenWeight) / 2 ∧ p.evenWeight < c₂ ∧
      1 / 4 < (1 + p.oddWeight) / 2 ∧ p.oddWeight < c₂ := by
    refine ⟨?_, he, ?_, ho⟩
    · linarith only [hE]
    · linarith only [hO]
  obtain ⟨d, hd, D, hD, hbounds⟩ := GeneralWolfe.cycleBoundsOfWeights p hβ hbase
  obtain ⟨κ, hκ, δ, hδ, hgeo⟩ := geometry hd hD hβ hβ' hbounds
  obtain ⟨C, hC, ε, hε, hratio⟩ := wolfeRatioBounds p hβ hβ'
  refine ⟨d, hd, D, hD, c₂, ⟨hc, hhigh⟩, κ, hκ, C, hC, min δ ε, lt_min hδ hε, ?_⟩
  intro τ hτ hs
  obtain ⟨hδ', hε'⟩ := lt_min_iff.mp hs
  have h := hgeo τ hτ hδ'
  exact ⟨h, h.radiusProduct hd, h.decreasing hd, h.radialLimit, h.cluster,
    h.separation, hratio τ hτ hε' h⟩

/-- Helper for thm:main. The separation estimate makes each physical chord
nonzero, including the first step of each cycle. -/
theorem Data.chordPos (d : Data p a₀ A₀ c₁ c₂ β τ κ) (hκ : 0 < κ) (k : ℕ) :
    0 < ‖point p β τ (k + 1) - point p β τ k‖ := by
  rw [← dist_eq_norm]
  have hb := (d.positive k).trans_le (le_max_right (b p β τ (k + 1)) _)
  exact (mul_pos hκ hb).trans_le (d.separation _ _ (Nat.succ_ne_self k))

/-- Helper for thm:main. The linear turn and quadratic drop give an upper
bound for the physical chord by a constant times the actual adaptive scale. -/
theorem Data.chordUpper (d : Data p a₀ A₀ c₁ c₂ β τ κ) (ha : 0 < a₀)
    (hA : 0 < A₀) (hτ : τ ≤ 1) (k : ℕ) :
    ‖point p β τ (k + 1) - point p β τ k‖ ≤ 4 * A₀ * b p β τ k := by
  have hb := d.positive k
  have hr := zero_lt_one.trans (d.outside k)
  have hch := DFP.Polar.PointGeometry.polarChord_upper (radius p β τ (k + 1))
    (radius p β τ k) (angle p β τ (k + 1)) (angle p β τ k) hr.le
  have hdec := d.decreasing ha (Nat.lt_succ_self k)
  have ht := (d.feasible k).2.2.1
  rw [abs_of_neg (sub_neg.mpr hdec), angle_succ, add_sub_cancel_left, abs_of_pos ht] at hch
  have hsq : b p β τ k ^ 2 ≤ b p β τ k := by
    rw [sq]
    exact mul_le_of_le_one_right hb.le ((d.upper k).trans hτ)
  have hm : factor p β τ k - 1 ≤ A₀ * b p β τ k :=
    (d.margins k).2.2.2.1.trans (mul_le_mul_of_nonneg_left hsq hA.le)
  have hdrop : radius p β τ k - radius p β τ (k + 1) ≤ 2 * (A₀ * b p β τ k) := by
    calc
      _ = (factor p β τ k - 1) * radius p β τ (k + 1) := by
        rw [d.balance k, sub_mul, one_mul]
      _ ≤ A₀ * b p β τ k * 2 :=
        mul_le_mul hm (d.bounded _) (zero_lt_one.trans (d.outside _)).le (mul_pos hA hb).le
      _ = _ := mul_comm _ _
  have hturn := mul_le_mul (d.bounded k) (d.margins k).2.1 ht.le zero_le_two
  rw [point, Geometry.point_def, Geometry.point_def, angle_succ]
  linarith only [hch, hdrop, hturn]

/-- Helper for eq:counterexample-nonlipschitz. On the unit interval the
defect of the exponential multiplier is at least half the amplitude. -/
private theorem exponentialDefect {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1) :
    u / 2 ≤ |Real.exp (-u) - 1| := by
  have h := Real.add_one_le_exp u
  have he := Real.exp_pos u
  rw [abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hu))),
    Real.exp_neg, neg_sub, le_sub_comm, inv_le_iff_one_le_mul₀ he]
  have h₀ : 0 ≤ 1 - u / 2 := by linarith
  nlinarith only [mul_le_mul_of_nonneg_right h h₀, mul_le_of_le_one_right hu hu']

/-- Helper for eq:counterexample-nonlipschitz. The even gradient is unperturbed
and the even Hessian is the identity. The entire secant error is therefore
the odd radial correction, of order at least the prescribed amplitude. -/
theorem Data.residualLower (d : Data p a₀ A₀ c₁ c₂ β τ κ)
    (hβ : 0 < β) (hβ' : β < 1) (hτ : τ ≤ 1)
    {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hg : ∀ k, gradient f (point p β τ k) = gradients p β τ k)
    (hh : ∀ k, hessian f (point p β τ k) = 1) (j : ℕ) :
    (1 / 2 : ℝ) * b p β τ (2 * j) ^ (1 + β) ≤
      ‖gradient f (point p β τ (2 * j + 1)) - gradient f (point p β τ (2 * j)) -
        hessian f (point p β τ (2 * j)) (point p β τ (2 * j + 1) - point p β τ (2 * j))‖ := by
  let u := b p β τ (2 * j) ^ (1 + β)
  have hp : 0 < u := Real.rpow_pos_of_pos (d.positive _) _
  have ht := (d.upper (2 * j)).trans hτ
  have hu : u ≤ 1 := (amplitudeBounds (d.positive _) ht hβ hβ').2.trans ht
  have hodd : multiplier p β τ (2 * j + 1) = Real.exp (-u) := by
    simp only [multiplier, DFP.twoStepSequence_odd, u, b,
      Nat.mul_div_cancel_left _ Nat.zero_lt_two]
  have heven : multiplier p β τ (2 * j) = 1 := DFP.twoStepSequence_even _ _ j
  have hdefect (x : EuclideanSpace ℝ (Fin 2)) :
      Real.exp (-u) • x - x = (Real.exp (-u) - 1) • x := by
    rw [sub_smul, one_smul]
  rw [hg, hg, hh, one_apply_eq_self, gradients, gradients, hodd, heven,
    one_smul, sub_sub_sub_cancel_right, hdefect, norm_smul, Real.norm_eq_abs,
    point, Geometry.point_norm _ (zero_lt_one.trans (d.outside _)).le]
  have hl : (1 / 2 : ℝ) * u ≤ |Real.exp (-u) - 1| := by
    linarith only [exponentialDefect hp.le hu]
  exact hl.trans (le_mul_of_one_le_right (abs_nonneg _) (d.outside _).le)

/-- Helper for lem:fixed-geometry. Even orbit indices tend to infinity. -/
theorem evenIndexLimit : Tendsto (fun j : ℕ ↦ 2 * j) atTop atTop :=
  (strictMono_id.const_mul Nat.zero_lt_two).tendsto_atTop

/-- Helper for lem:fixed-geometry. Odd orbit indices tend to infinity. -/
theorem oddIndexLimit : Tendsto (fun j : ℕ ↦ 2 * j + 1) atTop atTop :=
  tendsto_atTop_mono (fun j ↦ Nat.le_succ (2 * j)) evenIndexLimit

/-- Helper for thm:main. Every larger Hölder exponent is excluded on the
initial sublevel itself by the divergence of the actual even secant ratios. -/
theorem Data.sharpness (d : Data p a₀ A₀ c₁ c₂ β τ κ)
    (ha : 0 < a₀) (hA : 0 < A₀) (hκ : 0 < κ) (hτ : τ ≤ 1)
    (hβ : 0 < β) (hβ' : β < 1)
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : ContDiff ℝ 2 f)
    (hconv : StrongConvexOn Set.univ (1 / 2) f)
    (hj : ∀ k, f (point p β τ k) = (1 / 2 : ℝ) * radius p β τ k ^ 2 ∧
      gradient f (point p β τ k) = gradients p β τ k ∧ hessian f (point p β τ k) = 1)
    {α : ℝ} (hα : β < α) :
    let x := point p β τ
    let S := {z | f z ≤ f (x 0)}
    (¬ ∃ L ≥ 0, ∀ y ∈ S, ∀ z ∈ S, ‖hessian f y - hessian f z‖ ≤ L * ‖y - z‖ ^ α) ∧
      Tendsto (fun j : ℕ ↦
        ‖gradient f (x (2 * j + 1)) - gradient f (x (2 * j)) -
          hessian f (x (2 * j)) (x (2 * j + 1) - x (2 * j))‖ /
        ‖x (2 * j + 1) - x (2 * j)‖ ^ (1 + α)) atTop atTop := by
  intro x S
  have hα₀ := (hβ.trans hα).le
  have hhalf : (0 : ℝ) < 1 / 2 := half_pos zero_lt_one
  have hS : Convex ℝ S := by
    have hc := strongConvexOn_zero.mp (StrongConvexOn.mono hhalf.le hconv)
    simpa only [Set.mem_univ, true_and, S] using hc.convex_le (f (x 0))
  have hx (k : ℕ) : point p β τ k ∈ S := by
    dsimp only [S, x, Set.mem_setOf_eq]
    rw [(hj k).1, (hj 0).1]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (zero_lt_one.trans (d.outside k)).le
      ((d.decreasing ha).antitone (Nat.zero_le k)) 2) hhalf.le
  have hU : 0 < 4 * A₀ := by positivity
  have hlarge := HolderSharpness.powerScaleRatio_tendsto_atTop
    (fun j ↦ d.positive (2 * j)) (d.limit.comp evenIndexLimit) hhalf hU hα
    (add_nonneg zero_le_one hα₀) (fun j ↦ d.chordPos hκ (2 * j))
    (d.residualLower hβ hβ' hτ (fun k ↦ (hj k).2.1) (fun k ↦ (hj k).2.2))
    (fun j ↦ d.chordUpper ha hA hτ (2 * j))
  exact ⟨DFP.Polar.HolderSharpness.not_holderHessianOn_of_remainderRatio_tendsto hf hS
    (fun j ↦ hx (2 * j)) (fun j ↦ hx (2 * j + 1))
    (fun j ↦ d.chordPos hκ (2 * j)) hα₀ hlarge, hlarge⟩

/-- Helper for thm:main. A strongly convex objective agreeing with the
quadratic on the unit disk has its unique global minimum at the origin. -/
private theorem minimizerOnDisk {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : ContDiff ℝ 2 f) (hh : HasHessianBounds (1 / 2) (3 / 2) f)
    (hdisk : ∀ y, ‖y‖ ≤ 1 → f y = (1 / 2 : ℝ) * ‖y‖ ^ 2) :
    f 0 = 0 ∧ ∀ x, (∀ y, f x ≤ f y) ↔ x = 0 := by
  have hz : ‖(0 : EuclideanSpace ℝ (Fin 2))‖ ≤ 1 := by simp
  have hf₀ : f 0 = 0 := by simpa using hdisk 0 hz
  have hlocal : IsLocalMin f 0 := by
    filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin 2)) zero_lt_one]
      with y hy
    rw [Metric.mem_ball, dist_zero_right] at hy
    rw [hf₀, hdisk y hy.le]
    positivity
  have hg : gradient f 0 = 0 := by
    apply (InnerProductSpace.toDual ℝ _).injective
    rw [toDual_gradient, hlocal.fderiv_eq_zero, map_zero]
  have hl (x v : EuclideanSpace ℝ (Fin 2)) : (1 / 2 : ℝ) * ‖v‖ ^ 2 ≤
      inner ℝ (fderiv ℝ (gradient f) x v) v := by
    simpa only [hessian_def] using ((hh.at x).quadraticForm v).1
  have hp : (0 : ℝ) < 1 / 2 := half_pos zero_lt_one
  have hmin := DFP.PlanarConvergence.stationaryPointMinimizes hf hp hl hg
  obtain ⟨z, _, hu⟩ := DFP.PlanarConvergence.existsUniqueGlobalMinimizerOfHessian hf hp hl
  refine ⟨hf₀, ?_⟩
  intro x
  constructor
  · exact fun hx ↦ (hu x hx).trans (hu 0 hmin).symm
  · rintro rfl
    exact hmin

/-- Helper for thm:main. The certificate retains all four sequences of the
adaptive source, including the physical inverse Hessians and step lengths. -/
structure Source (p : Reference) (β τ σ : ℝ) {c₁ c₂ : ℝ}
    (w : DFP.StrongWolfeCounterexample (Fin 2) (1 / 2) (3 / 2) c₁ c₂) : Prop where
  /-- Helper for thm:main. The source objective is the explicit cutoff sum. -/
  objective_eq : w.iteration.objective = objective p β τ σ
  /-- Helper for thm:main. The point sequence consists of the prescribed polar centers. -/
  point_eq : w.iteration.point = point p β τ
  /-- Helper for thm:main. The step lengths are the positive polar coefficients. -/
  stepLength_eq : w.iteration.stepLength = stepLength p β τ
  /-- Helper for thm:main. The inverse Hessians are the rotated polar inverses. -/
  inverseHessian_eq : w.iteration.inverseHessian = inverseHessian p β τ
  /-- Helper for thm:main. The actual gradients equal the prescribed radial gradients. -/
  gradients_eq : DFP.gradients w.iteration.objective w.iteration.point = gradients p β τ

/-- Helper for thm:main. The canonical DFP certificate has the very same
objective and trajectory as the adaptive interpolation, with limit one. -/
theorem Data.existsCertificate (d : Data p a₀ A₀ c₁ c₂ β τ κ) {σ : ℝ}
    (hc : Conclusion p c₁ c₂ β τ σ) :
    ∃ w : DFP.StrongWolfeCounterexample (Fin 2) (1 / 2) (3 / 2) c₁ c₂,
      Source p β τ σ w ∧ w.gradientLimit = 1 := by
  obtain ⟨hf, _, hh, _, _, _, hp, ho, hw, ht, _⟩ := hc
  have hden (k : ℕ) : WithLp.ofLp (DFP.steps (stepLength p β τ)
        (DFP.directions (inverseHessian p β τ) (gradients p β τ)) k) ⬝ᵥ
      WithLp.ofLp (DFP.gradientChanges (gradients p β τ) k) ≠ 0 := by
    rw [(d.chord k).2, DFP.gradientChanges_apply]
    exact (d.inverseStep k).1.ne'
  let it := ho.toInverseIteration hp hden
  have hf' : it.objective = objective p β τ σ := ho.toInverseIteration_objective hp hden
  have hx : it.point = point p β τ := ho.toInverseIteration_point_eq hp hden
  have hstep : it.stepLength = stepLength p β τ := ho.toInverseIteration_stepLength hp hden
  have hg : DFP.gradients it.objective it.point = gradients p β τ := by
    rw [hf', hx]
    exact ho.gradients_eq
  have hs (k : ℕ) : 0 < it.stepLength k := by
    rw [hstep]
    exact ho.stepLengthPos k
  have hstrong (k : ℕ) : LineSearch.IsStrongWolfe c₁ c₂ it.objective
      (it.point k) (it.point (k + 1) - it.point k) := by
    simpa only [hf', hx] using hw k
  have hweak (k : ℕ) : LineSearch.IsWeakWolfe c₁ c₂ it.objective
      (it.point k) (it.point (k + 1) - it.point k) := by
    apply (hstrong k).toWeakWolfe
    simpa only [DFP.gradients_apply] using (it.gradientInnerDisplacementNeg k (hs k)).le
  have hcont : ContDiff ℝ 2 it.objective := by
    rwa [hf']
  have hbounds : HasHessianBounds (1 / 2) (3 / 2) it.objective := by
    rwa [hf']
  have hlim : Tendsto (fun k ↦ ‖DFP.gradients it.objective it.point k‖) atTop (𝓝 1) := by
    simpa only [DFP.gradients_apply, hf', hx] using ht
  let w₀ : DFP.WolfeCounterexample (Fin 2) (1 / 2) (3 / 2) c₁ c₂ := {
    iteration := it
    gradientLimit := 1
    objectiveContDiff := hcont
    stepLengthPos := hs
    hessianBounds := hbounds
    weakWolfe := hweak
    gradientLimitPos := zero_lt_one
    gradientNormTendsto := hlim
  }
  let w : DFP.StrongWolfeCounterexample (Fin 2) (1 / 2) (3 / 2) c₁ c₂ := {
    toWolfeCounterexample := w₀
    strongWolfe := hstrong
  }
  exact ⟨w, ⟨hf', hx, hstep, ho.toInverseIteration_inverseHessian_eq hp hden, hg⟩, rfl⟩

/-- Helper for thm:main. Spectral accuracy, sharpness and the full cluster
set hold for the certificate obtained from this specific adaptive orbit. -/
theorem Data.properties (d : Data p a₀ A₀ c₁ c₂ β τ κ) {ε σ : ℝ}
    (ha : 0 < a₀) (hA : 0 < A₀) (hκ : 0 < κ) (hτ : τ ≤ 1)
    (hβ : 0 < β) (hβ' : β < 1)
    (hnear : ∀ y, ‖hessian (objective p β τ σ) y - 1‖ ≤ ε)
    (hc : Conclusion p c₁ c₂ β τ σ)
    {w : DFP.StrongWolfeCounterexample (Fin 2) (1 / 2) (3 / 2) c₁ c₂}
    (hs : Source p β τ σ w) (hlimit : w.gradientLimit = 1) :
    Transport.CounterexampleProperties β ε w LinearIsometry.id := by
  obtain ⟨hf, hconv, hh, hholder, hdisk, hj, _, _, _, _, hcluster⟩ := hc
  obtain ⟨hzero, horigin⟩ := minimizerOnDisk hf hh hdisk
  have hsharp {α : ℝ} (hα : β < α) := d.sharpness ha hA hκ hτ hβ hβ' hf hconv hj hα
  refine ⟨hlimit, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hs.objective_eq]
    exact hnear
  · rw [hs.objective_eq]
    exact Objective.hessianBounds_of_identity_norm hf hnear
  · rw [hs.objective_eq]
    exact hholder
  · rw [hs.objective_eq]
    exact hzero
  · rw [hs.objective_eq]
    exact horigin
  · rw [hs.point_eq, LinearIsometry.coe_id, Set.image_id]
    ext y
    simpa only [Set.mem_setOf_eq, Metric.mem_sphere, dist_zero_right] using hcluster y
  · intro α hα
    rw [DFP.Polar.OrthogonalExtension.initialLevelSet_def, hs.objective_eq, hs.point_eq]
    exact (hsharp hα.1).1
  · intro α hα
    apply (hsharp hα.1).2.congr'
    filter_upwards with j
    rw [DFP.Polar.OrthogonalExtension.secantResidualRatio_apply, DFP.gradients_apply,
      DFP.gradients_apply, hs.objective_eq, hs.point_eq]

end Adaptive

namespace Example

/-- lem:fixed-geometry (Lemma 5). For the concrete adaptive cycle with
`β = 1/2`, the radial products decrease to one and the cluster set is the
unit circle. The two ratio pairs have centers `(5/8,1/4)` and `(7/10,2/5)`
and uniform errors of order `τⱼ^(3/2)`. -/
theorem concreteGeometry :
    ∃ κ > 0, ∃ C > 0, ∃ ε > 0, ∀ τ : ℝ, 0 < τ → τ < ε →
      Data (1 / 2) τ κ ∧
      (∀ k, HasProd (fun j : ℕ ↦ factor (1 / 2) τ (k + j)) (radius (1 / 2) τ k)) ∧
      StrictAnti (radius (1 / 2) τ) ∧ Tendsto (radius (1 / 2) τ) atTop (𝓝 1) ∧
      (∀ y, MapClusterPt y atTop (point (1 / 2) τ) ↔ ‖y‖ = 1) ∧
      (∀ k m, k ≠ m → κ * max (b (1 / 2) τ k) (b (1 / 2) τ m) ≤
        dist (point (1 / 2) τ k) (point (1 / 2) τ m)) ∧
      ∀ j, let R := C * (concrete.orbit (1 / 2) τ j).1 ^ (3 / 2 : ℝ)
           Adaptive.RatioBounds concrete (1 / 2) τ (2 * j) (1 / 4) R ∧
           Adaptive.RatioBounds concrete (1 / 2) τ (2 * j + 1) (2 / 5) R := by
  have hβ : (0 : ℝ) < 1 / 2 := half_pos zero_lt_one
  have hβ' : (1 / 2 : ℝ) < 1 := half_lt_self zero_lt_one
  obtain ⟨κ, hκ, δ, hδ, hd⟩ := geometry hβ hβ'
  obtain ⟨C, hC, ε, hε, hr⟩ := Adaptive.wolfeRatioBounds concrete hβ hβ'
  refine ⟨κ, hκ, C, hC, min δ ε, lt_min hδ hε, ?_⟩
  intro τ hτ hs
  obtain ⟨hδ', hε'⟩ := lt_min_iff.mp hs
  have d := hd τ hτ hδ'
  refine ⟨d, d.radiusProduct zero_lt_two, d.decreasing zero_lt_two, d.radialLimit, d.cluster,
    d.separation, ?_⟩
  intro j
  have he : concrete.evenWeight = 1 / 4 := concreteValues.2.2.2.1
  have ho : concrete.oddWeight = 2 / 5 := concreteValues.2.2.2.2
  have hp : (1 + 1 / 2 : ℝ) = 3 / 2 := by norm_num
  simpa only [he, ho, hp] using hr τ hτ hε' d j

/-- lem:fixed-realization (Lemma 6). Fixing a support width below the
separation threshold gives the prescribed jets and the quadratic on the
unit disk. The Hessian is globally `1/2`-Hölder, with uniform deviation
from the identity bounded by a constant times `τ₀^(1/2)`. -/
theorem concreteRealization :
    ∃ κ > 0, ∀ σ : ℝ, 0 < σ → σ < κ / 4 → ∃ C ≥ 0, ∃ L ≥ 0, ∃ ε > 0,
      ∀ τ : ℝ, 0 < τ → τ < ε →
      let f := objective (1 / 2) τ σ
      let x := point (1 / 2) τ
      Data (1 / 2) τ κ ∧ ContDiff ℝ 2 f ∧
      (∀ k, f (x k) = 1 / 2 * radius (1 / 2) τ k ^ 2 ∧
        gradient f (x k) = gradients (1 / 2) τ k ∧ hessian f (x k) = 1) ∧
      (∀ y, ‖y‖ ≤ 1 → f y = 1 / 2 * ‖y‖ ^ 2) ∧
      (∀ y, ‖hessian f y - 1‖ ≤ C * τ ^ (1 / 2 : ℝ)) ∧
      (∀ y z, ‖hessian f y - hessian f z‖ ≤ L * ‖y - z‖ ^ (1 / 2 : ℝ)) := by
  obtain ⟨κ, hκ, _, _, ε, hε, hgeo⟩ := concreteGeometry
  obtain ⟨C, hC, hreal⟩ := Adaptive.interpolationBounds
    (half_pos zero_lt_one) (half_lt_self zero_lt_one)
  refine ⟨κ, hκ, ?_⟩
  intro σ hσ hσκ
  refine ⟨C * (2 / σ), ?_, 2 * C * (2 * σ ^ (-(1 + 1 / 2 : ℝ))), ?_, ε, hε, ?_⟩
  · positivity
  · positivity
  intro τ hτ hs
  have d := (hgeo τ hτ hs).1
  exact ⟨d, hreal hσ hσκ hτ d⟩

end Example

namespace GeneralWolfe

/-- Helper for thm:main. After choosing an admissible support width,
every sufficiently small positive scale yields a certificate on its own
adaptive orbit, with the prescribed accuracy and sharp Hölder exponent. -/
theorem planarCertificates {c₁ c₂ ε β : ℝ}
    (hc₁ : 0 < c₁) (hc₁₂ : c₁ < c₂) (hc₂ : c₂ < 1)
    (hε : 0 < ε) (hβ : β ∈ Set.Ioo 0 1) :
    let p := parameters c₁ c₂ hc₁ hc₁₂ hc₂
    ∃ a > 0, ∃ A > 0, ∃ κ > 0, ∀ σ : ℝ, 0 < σ → σ < κ / 4 → ∃ t > 0,
      ∀ τ : ℝ, 0 < τ → τ < t → Adaptive.Data p a A c₁ c₂ β τ κ ∧
        ∃ w : DFP.StrongWolfeCounterexample (Fin 2) (1 / 2) (3 / 2) c₁ c₂,
          Adaptive.Source p β τ σ w ∧ Transport.CounterexampleProperties β ε w LinearIsometry.id := by
  obtain ⟨a, ha, A, hA, κ, hκ, hwidth⟩ := planarRealization hc₁ hc₁₂ hc₂ hβ.1 hβ.2 hε
  refine ⟨a, ha, A, hA, κ, hκ, ?_⟩
  intro σ hσ hσκ
  obtain ⟨t, ht, hsmall⟩ := hwidth σ hσ hσκ
  refine ⟨min t 1, lt_min ht zero_lt_one, ?_⟩
  intro τ hτ hs
  obtain ⟨ht', hτ'⟩ := lt_min_iff.mp hs
  obtain ⟨d, hnear, hc⟩ := hsmall τ hτ ht'
  obtain ⟨w, hw, hlimit⟩ := d.existsCertificate hc
  exact ⟨d, w, hw, d.properties ha hA hκ hτ'.le hβ.1 hβ.2 hnear hc hw hlimit⟩

/-- Helper for thm:main. Choosing the support width before the initial scale
gives a sharp counterexample for every admissible Wolfe pair and exponent.
The witness records its adaptive planar source. -/
theorem planarCertificate {c₁ c₂ ε β : ℝ}
    (hc₁ : 0 < c₁) (hc₁₂ : c₁ < c₂) (hc₂ : c₂ < 1)
    (hε : 0 < ε) (hβ : β ∈ Set.Ioo 0 1) :
    let p := parameters c₁ c₂ hc₁ hc₁₂ hc₂
    ∃ τ > 0, ∃ σ > 0,
      ∃ w : DFP.StrongWolfeCounterexample (Fin 2) (1 / 2) (3 / 2) c₁ c₂,
        Adaptive.Source p β τ σ w ∧ Transport.CounterexampleProperties β ε w LinearIsometry.id := by
  obtain ⟨_, _, _, _, _, hκ, hwidth⟩ := planarCertificates hc₁ hc₁₂ hc₂ hε hβ
  have hfour : (0 : ℝ) < 4 := by norm_num
  obtain ⟨σ, hσ, hσκ⟩ := exists_between (div_pos hκ hfour)
  obtain ⟨t, ht, hsmall⟩ := hwidth σ hσ hσκ
  obtain ⟨τ, hτ, hl⟩ := exists_between ht
  exact ⟨τ, hτ, σ, hσ, (hsmall τ hτ hl).2⟩

end GeneralWolfe

/-- thm:main (Theorem 1). Arbitrary Wolfe parameters and every exponent in
`(0,1)` allow a sharp counterexample with the unit circle as cluster set. -/
theorem strongWolfeCounterexample (n : ℕ) (hn : 2 ≤ n) (c1 c2 ε β : ℝ)
    (hc1 : 0 < c1) (hc12 : c1 < c2) (hc2 : c2 < 1)
    (hε : ε ∈ Set.Ioo 0 1) (hβ : β ∈ Set.Ioo 0 1) :
    ∃ w : DFP.StrongWolfeCounterexample (Fin n) (1 / 2) (3 / 2) c1 c2,
      Transport.CounterexampleProperties β ε w
        (DFP.Polar.OrthogonalExtension.planeEmbedding n hn) := by
  obtain ⟨_, _, _, _, c, _, hc⟩ :=
    GeneralWolfe.planarCertificate hc1 hc12 hc2 hε.1 hβ
  obtain ⟨w, _, hw⟩ := Transport.extendPlanarCertificate n hn c hc hβ.1.le hε.1.le
  exact ⟨w, hw⟩

/-- cor:identity-initialization (Corollary 8). Identity initialization
preserves the positive lower gradient limit and gives an elliptic cluster set. -/
theorem identityInitialization (n : ℕ) (hn : 2 ≤ n) (c1 c2 β : ℝ)
    (hc1 : 0 < c1) (hc12 : c1 < c2) (hc2 : c2 < 1) (hβ : β ∈ Set.Ioo 0 1) :
    ∃ m > 0, ∃ M ≥ m,
      ∃ result : DFP.WolfeCounterexample.MatrixIdentityLiminfStrongWolfeCertificate n m M c1 c2,
        StrongConvexOn Set.univ m result.iteration.objective ∧
          ∃ i : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin n),
            Transport.EllipseObjectiveProperties β result.iteration i := by
  have hhalf : (0 : ℝ) < 1 / 2 := half_pos zero_lt_one
  obtain ⟨_, _, _, _, c, _, hc⟩ := GeneralWolfe.planarCertificate hc1 hc12 hc2 hhalf hβ
  obtain ⟨P, m, M, _, result, _, _, _, hEllipse⟩ :=
    DFPWolfe.Support.GeneralPolar.identityExtensionOfPlanar n hn c hc hβ.1.le
  exact ⟨min m 1, result.hessianLowerPos, max M 1, result.hessianLowerLeUpper, result,
    DFPWolfe.Support.PolarOrbit.identityCertificateStrongConvexOn result,
    (DFP.Polar.OrthogonalExtension.planeEmbedding n hn).toLinearMap.comp P.symm.toLinearMap,
    hEllipse⟩

end DFPWolfe.AdaptivePolar
