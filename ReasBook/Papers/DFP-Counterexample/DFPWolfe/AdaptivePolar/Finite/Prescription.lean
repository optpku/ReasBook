/-
Copyright (c) 2026 Zichen Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang
-/
module

public import DFPWolfe.AdaptivePolar.Construction.Wolfe
public import DFPWolfe.AdaptivePolar.Finite.Interpolant

/-!
# Section 5.1. Adaptive DFP with a prescribed final radius

The finite trajectory uses the same scaled recursion as Section 2. Its
radii are finite products ending at one. All formulas below are over the
reals. The hypotheses for the data checks are separated from the recursion.
-/

@[expose] public section
noncomputable section

open scoped Matrix ContDiff
open DFP.Polar DFP.Polar.General

namespace DFPWolfe.AdaptivePolar.FiniteExperiment

/-- sec:numerics. The initial scale of the adaptive experiment. -/
def initialScale : ℝ := 1 / 2 ^ 10

/-- sec:numerics. Two steps in each of `10^5` cycles give `200000` steps. -/
abbrev steps : ℕ := 200000

/-- Helper for sec:numerics. The scale read from the even boundary
after `j` scaled two-step updates. -/
def scale (j : ℕ) : ℝ := (concrete.orbit (1 / 2) initialScale j).1

/-- Helper for sec:numerics. The starting scale is strictly positive. -/
theorem initialScale_pos : 0 < initialScale := by
  norm_num [initialScale]

/-- sec:numerics. The adaptive experiment starts at angle zero with the
matrices from eq:fixed-initial and two equal initial turns. -/
theorem initialValues :
    scale 0 = initialScale ∧ Example.angle (1 / 2) initialScale 0 = 0 ∧
    Example.matrix (1 / 2) initialScale 0 =
      !![9 / (4 * initialScale ^ 2), 3 / (2 * initialScale); 3 / (2 * initialScale), 2] ∧
    Example.inverseHessian (1 / 2) initialScale 0 =
      !![8 / 9 * initialScale ^ 2, -(2 / 3) * initialScale; -(2 / 3) * initialScale, 1] ∧
    Example.turn (1 / 2) initialScale 0 = initialScale ∧
    Example.turn (1 / 2) initialScale 1 = initialScale := by
  obtain ⟨hZ, hH⟩ := Example.initialMatrices (1 / 2) initialScale_pos
  obtain ⟨h₀, h₁, _⟩ := Example.initialTurns initialScale
  refine ⟨rfl, ?_, hZ, hH, h₀, h₁⟩
  simp only [Example.angle, Adaptive.angle, Finset.range_zero, Finset.sum_empty]

/-- sec:numerics. The scaled recursion recovers the adaptive scale, both
turns, the odd correction and both raw polar updates in cycle `j`. -/
theorem feedback (j : ℕ) (hj : 0 < scale j) (hn : 0 < scale (j + 1)) :
    let Z := Example.matrix (1 / 2) initialScale
    let δ := Example.turn (1 / 2) initialScale
    let ζ := Example.multiplier (1 / 2) initialScale
    scale j = Real.sqrt ((9 / 4) / Z (2 * j) 0 0) ∧
    δ (2 * j) = omegaOf (Z (2 * j)) - (1 / 3) * scale j ∧
    δ (2 * j + 1) = scale j ∧
    ζ (2 * j) = 1 ∧ ζ (2 * j + 1) = Real.exp (-(scale j ^ (3 / 2 : ℝ))) ∧
    Z (2 * j + 1) = matrixStep (Z (2 * j)) (δ (2 * j)) 1 (ζ (2 * j + 1)) ∧
    Z (2 * (j + 1)) = matrixStep (Z (2 * j + 1)) (δ (2 * j + 1)) (ζ (2 * j + 1)) 1 := by
  obtain ⟨hs, he, h₀, h₁⟩ := concrete.rawCycle (1 / 2) (concrete.orbit (1 / 2) initialScale j) hj hn
  have hpow : (1 + 1 / 2 : ℝ) = 3 / 2 := by norm_num
  simp only [Example.matrix, Adaptive.matrix, Example.turn, Adaptive.turn, Example.multiplier,
    Adaptive.multiplier, DFP.twoStepSequence_even, DFP.twoStepSequence_odd, scale]
  refine ⟨hs, he, ?_, trivial, ?_, ?_, h₁⟩
  · rw [concreteValues.2.1, one_mul]
  · rw [hpow]
  · rw [he]
    exact h₀

/-- Helper for sec:numerics. At either phase the next polar matrix is
the DFP update for the actual turn and endpoint multipliers. -/
theorem matrixUpdate (k : ℕ) (hs : 0 < scale (k / 2)) (hn : 0 < scale (k / 2 + 1)) :
    let Z := Example.matrix (1 / 2) initialScale
    let δ := Example.turn (1 / 2) initialScale
    let ζ := Example.multiplier (1 / 2) initialScale
    Z (k + 1) = matrixStep (Z k) (δ k) (ζ k) (ζ (k + 1)) := by
  intro Z δ ζ
  have even (j : ℕ) : ζ (2 * j) = 1 := DFP.twoStepSequence_even _ _ j
  rcases Nat.even_or_odd' k with ⟨j, rfl | rfl⟩
  · rw [Nat.mul_div_cancel_left _ Nat.zero_lt_two] at hs hn
    rw [even]
    exact (feedback j hs hn).2.2.2.2.2.1
  · have hi : (2 * j + 1) / 2 = j := by omega
    have hk : 2 * j + 1 + 1 = 2 * (j + 1) := by omega
    rw [hi] at hs hn
    rw [hk, even]
    exact (feedback j hs hn).2.2.2.2.2.2

/-- sec:numerics. The radius with terminal index `N` is the product of
the remaining adaptive radius ratios. The paper uses `N = steps`. -/
def radius (N k : ℕ) : ℝ :=
  ∏ i ∈ Finset.Ico k N, Example.factor (1 / 2) initialScale i

/-- sec:numerics. The endpoint lies on the unit circle in radial coordinates. -/
theorem terminalRadius (N : ℕ) : radius N N = 1 := by
  simp only [radius, Finset.Ico_self, Finset.prod_empty]

/-- sec:numerics. The product solves the backward radial recursion exactly. -/
theorem radius_step {N k : ℕ} (hk : k < N) :
    radius N k = Example.factor (1 / 2) initialScale k * radius N (k + 1) :=
  Finset.prod_eq_prod_Ico_succ_bot hk _

/-- Helper for sec:numerics. Positive factors give positive recovered radii. -/
theorem radius_pos {N : ℕ} (h : ∀ k < N, 0 < Example.factor (1 / 2) initialScale k)
    (k : ℕ) : 0 < radius N k :=
  Finset.prod_pos fun i hi ↦ h i (Finset.mem_Ico.mp hi).2

/-- Helper for sec:numerics. When the factors exceed one, the radii
decrease strictly up to and including the terminal index. -/
theorem radius_decreasing {N : ℕ} (h : ∀ k < N, 1 < Example.factor (1 / 2) initialScale k) :
    StrictAntiOn (radius N) (Set.Iic N) := by
  apply strictAntiOn_Iic_of_succ_lt
  intro k hk
  rw [radius_step hk]
  exact lt_mul_of_one_lt_left (radius_pos (fun i hi ↦ zero_lt_one.trans (h i hi)) _) (h k hk)

/-- sec:numerics. The finite trajectory has the same angles as the adaptive
orbit and a different radial normalization at the last iterate. -/
def point (N : ℕ) := Geometry.point (radius N) (Example.angle (1 / 2) initialScale)

/-- Helper for eq:finite-interpolant. The finite sites include both endpoints
of the run, hence `N + 1` points for `N` steps. -/
def sites (N : ℕ) (i : Fin (N + 1)) := point N i.val

/-- Helper for eq:finite-interpolant. Strict radial decrease gives distinct
interpolation sites, even if two angles agree modulo a full turn. -/
theorem sites_injective {N : ℕ} (h : ∀ k < N, 1 < Example.factor (1 / 2) initialScale k) :
    Function.Injective (sites N) := by
  have hr (k) := radius_pos (fun i hi ↦ zero_lt_one.trans (h i hi)) k
  have he (i : Fin (N + 1)) : ‖sites N i‖ = radius N i.val :=
    Geometry.point_norm _ (hr i.val).le
  intro i j hij
  apply Fin.ext
  exact (radius_decreasing h).injOn (Nat.le_of_lt_succ i.isLt) (Nat.le_of_lt_succ j.isLt)
    ((he i).symm.trans ((congrArg norm hij).trans (he j)))

/-- Helper for sec:numerics. The radial gradient data change with the
finite normalization, while the multipliers are those of the scaled run. -/
def gradients (N k : ℕ) := Example.multiplier (1 / 2) initialScale k • point N k

/-- Helper for sec:numerics. Feasibility at an index refers to its actual
matrix, turn and both radial multipliers. -/
def feasible (k : ℕ) : Prop :=
  Reference.Feasible (Example.matrix (1 / 2) initialScale k)
    (Example.turn (1 / 2) initialScale k) (Example.multiplier (1 / 2) initialScale k)
    (Example.multiplier (1 / 2) initialScale (k + 1))

/-- Helper for sec:numerics. The finite product gives the polar radius
equation at every nonterminal index. -/
theorem radialStep {N k : ℕ} (hk : k < N) :
    radius N (k + 1) * radiusRatioOf (Example.matrix (1 / 2) initialScale k)
      (Example.turn (1 / 2) initialScale k) = radius N k :=
  (mul_comm _ _).trans (radius_step hk).symm

/-- sec:numerics. For positive scales and feasible turns, the finite
trajectory obeys the original search and inverse DFP equations. Its chords
are descent steps with strictly positive secant products. -/
theorem physicalStep {N k : ℕ} (hk : k < N) (hf : ∀ i < N, feasible i)
    (hs : 0 < scale (k / 2)) (hn : 0 < scale (k / 2 + 1)) :
    let H := Example.inverseHessian (1 / 2) initialScale
    let α := Example.stepLength (1 / 2) initialScale
    let s := point N (k + 1) - point N k
    let y := gradients N (k + 1) - gradients N k
    0 < α k ∧ s.ofLp = (-(α k)) • (H k *ᵥ (gradients N k).ofLp) ∧
    inner ℝ (gradients N k) s < 0 ∧ 0 < s.ofLp ⬝ᵥ y.ofLp ∧
    H (k + 1) = Matrix.inverseDFPUpdate (H k) s.ofLp y.ofLp := by
  obtain ⟨hZ, hc, ha, ha', hw, hσ⟩ := hf k hk
  have hζ := (Example.multiplierBounds (1 / 2) initialScale k hs).1
  have hr := radius_pos (N := N) (fun i hi ↦ (hf i hi).2.2.2.2.1)
  have hsin := Real.sin_pos_of_pos_of_lt_pi ha ha'
  have hω : 0 < omegaOf (Example.matrix (1 / 2) initialScale k) := by
    rw [omegaOf_def]
    exact div_pos hZ.diag_pos hc
  have he := radialStep hk
  have hupdate := matrixUpdate k hs hn
  simp only [Example.matrix, Example.turn, Example.multiplier] at hupdate
  simp only [point, gradients, Geometry.point_def, Example.inverseHessian,
    Adaptive.inverseHessian, Example.angle, Adaptive.angle_succ, hupdate]
  refine ⟨PhysicalRealization.stepLength_pos _ _ _ hZ hc hζ hsin hw,
    PhysicalRealization.search_step _ _ _ _ _ _ he hZ.isHermitian hc.ne' hZ.det_pos.ne'
      hζ.ne' hw.ne', ?_, PhysicalRealization.secant_pairing_pos _ _ _ _ _ _ _ he
      (hr _) hsin hσ, PhysicalRealization.physicalInverseHessian_step _ _ _ _ _ _ _ he
      hZ (hr _) hsin hσ⟩
  rw [WolfeRatios.radial_start_pairing _ _ _ _ _ _ he]
  exact neg_neg_of_pos (mul_pos (mul_pos (mul_pos (mul_pos hζ (hr k)) (hr _)) hω) hsin)

/-- eq:finite-interpolant. The adaptive finite interpolant with terminal
radius one and a correction at each odd site. -/
def adaptiveObjective (N : ℕ) [NeZero N] :=
  objective (sites N) (fun i ↦ Example.multiplier (1 / 2) initialScale i.val)

/-- Helper for eq:finite-interpolant. The finite interpolant realizes the
prescribed endpoint values and gradients, including at the last site. -/
theorem adaptiveCenters {N : ℕ} [NeZero N]
    (hx : Function.Injective (sites N)) {k : ℕ} (hk : k ≤ N) :
    adaptiveObjective N (point N k) = 1 / 2 * ‖point N k‖ ^ 2 ∧
      HasGradientAt (adaptiveObjective N) (gradients N k) (point N k) := by
  let ζ : Fin (N + 1) → ℝ := fun i ↦ Example.multiplier (1 / 2) initialScale i.val
  let i : Fin (N + 1) := ⟨k, Nat.lt_succ_of_le hk⟩
  obtain ⟨hv, hg, _⟩ := objectiveCenters (sites N) ζ hx i
  have hn : (2 : ℕ∞ω) ≠ 0 := by norm_num
  have hd : Differentiable ℝ (objective (sites N) ζ) :=
    (interpolantSmooth _ (coefficient (sites N) ζ) (width_pos _ hx)).differentiable hn
  have hd' := (hd (sites N i)).hasGradientAt
  rw [hg] at hd'
  exact ⟨hv, hd'⟩

/-- Helper for sec:numerics. The two tests in eq:fixed-wolfe-ratios on a
chord of the finite trajectory, before interpolation. -/
def ratioTests (N k : ℕ) : Prop :=
  let s := point N (k + 1) - point N k
  let h := inner ℝ (gradients N k) s
  1 / 4 ≤ (1 / 2 * ‖point N k‖ ^ 2 - 1 / 2 * ‖point N (k + 1)‖ ^ 2) / (-h) ∧
    |inner ℝ (gradients N (k + 1)) s| / |h| ≤ 1 / 2

/-- sec:numerics. The measured ratio inequalities imply the strong Wolfe
conditions for the same interpolant that realizes the adaptive gradients. -/
theorem adaptiveStrongWolfe {N : ℕ} [NeZero N]
    (hx : Function.Injective (sites N)) (hf : ∀ i < N, feasible i)
    (hs : ∀ j ≤ (N + 1) / 2, 0 < scale j) (htests : ∀ i < N, ratioTests N i)
    (k : ℕ) (hk : k < N) :
    LineSearch.IsStrongWolfe (1 / 4) (1 / 2) (adaptiveObjective N) (point N k)
      (point N (k + 1) - point N k) := by
  have hn : k / 2 + 1 ≤ (N + 1) / 2 := by omega
  have hd := (physicalStep hk hf (hs _ ((Nat.le_succ _).trans hn)) (hs _ hn)).2.2.1
  obtain ⟨hv, hg⟩ := adaptiveCenters hx hk.le
  obtain ⟨hv', hg'⟩ := adaptiveCenters hx (Nat.succ_le_of_lt hk)
  have he : point N k + (point N (k + 1) - point N k) = point N (k + 1) := by abel
  rw [← he] at hg'
  obtain ⟨ha, hc⟩ := htests k hk
  have h₁ : (0 : ℝ) < 1 / 4 := by norm_num
  have h₁₂ : (1 : ℝ) / 4 < 1 / 2 := by norm_num
  have h₂ : (1 : ℝ) / 2 < 1 := by norm_num
  apply LineSearch.IsStrongWolfe.ofHasGradientAt h₁ h₁₂ h₂ hg hg'
  · rw [he, hv', hv]
    linarith only [(le_div_iff₀ (neg_pos.mpr hd)).mp ha]
  · exact (div_le_iff₀ (abs_pos.mpr hd.ne)).mp hc

/-- sec:finite-comparison. For the specified 100000 cycles, decreasing
radii and the squared coefficient tests suffice for the manuscript's global
Hessian estimate and strong convexity of the finite interpolant. -/
theorem experimentCertificate
    (hr : ∀ k < steps, 1 < Example.factor (1 / 2) initialScale k)
    (hc : ∀ i j : Fin (steps + 1), i ≠ j →
      ‖gradients steps i.val - sites steps i‖ ^ 2 ≤
        (0.07813 * 0.40) ^ 2 * ‖sites steps i - sites steps j‖ ^ 2) :
    let f := adaptiveObjective steps
    ContDiff ℝ 2 f ∧ (∃ K, LipschitzWith K (hessian f)) ∧
      (∀ y, ‖hessian f y - 1‖ ≤ 0.820365) ∧
      HasHessianBounds 0.179635 1.820365 f ∧ StrongConvexOn Set.univ 0.179635 f := by
  let ζ : Fin (steps + 1) → ℝ := fun i ↦ Example.multiplier (1 / 2) initialScale i.val
  have hx := sites_injective hr
  have hB : (0 : ℝ) ≤ 0.07813 := by norm_num
  apply finiteCertificate (sites steps) ζ hx
  apply (coefficientBound_iff (sites steps) ζ hx hB).mpr
  intro i j hij
  rw [coefficient, sub_smul, one_smul]
  exact hc i j hij

end DFPWolfe.AdaptivePolar.FiniteExperiment
