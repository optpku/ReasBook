/-
Copyright (c) 2026 Zichen Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang
-/
module

public import DFPWolfe.AdaptivePolar.Polar.Cycles

/-!
# Section 5.2. The quintic cutoff and its Hessian in a radial frame
-/

@[expose] public section
noncomputable section

open Filter
open scoped Matrix Topology ContDiff

namespace DFPWolfe.AdaptivePolar

namespace FiniteExperiment

/-- Helper for sec:finite-comparison. The value of the quintic on the
transition interval in the rescaled variable `z`. -/
def quintic (z : ℝ) : ℝ := 1 - 10 * z ^ 3 + 15 * z ^ 4 - 6 * z ^ 5

/-- Helper for sec:finite-comparison. The tangential coefficient `B = φ′(r)`
in the radial frame. -/
def tangential (z : ℝ) : ℝ := -45 * z ^ 2 * (1 - z) ^ 2

/-- Helper for sec:finite-comparison. The second derivative of the cutoff
with respect to the original normalized radius `r`. -/
def curvature (z : ℝ) : ℝ := -135 * z * (1 - z) * (1 - 2 * z)

/-- Helper for sec:finite-comparison. The radial coefficient
`A = 2φ′(r) + r φ″(r)` in the transition region. -/
def radial (z : ℝ) : ℝ := -45 * z * (1 - z) * (1 + 2 * z - 6 * z ^ 2)

/-- Helper for sec:finite-comparison. The squared length of the pair of
diagonal coefficients of one correction. -/
def diagonalSquare (z : ℝ) : ℝ := radial z ^ 2 + tangential z ^ 2

/-- sec:finite-comparison. The tangential coefficient has absolute value at
most `45/16` on the transition interval. -/
theorem tangentialBound {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    |tangential z| ≤ 45 / 16 := by
  have hp := mul_nonneg hz.1 (sub_nonneg.mpr hz.2)
  have h : z * (1 - z) ≤ 1 / 4 := by nlinarith [sq_nonneg (z - 1 / 2)]
  have he : tangential z = -(45 * (z * (1 - z)) ^ 2) := by
    rw [tangential]
    ring
  rw [he, abs_neg, abs_of_nonneg]
  · linarith only [pow_le_pow_left₀ hp h 2]
  · positivity

/-- Helper for sec:finite-comparison. On the first quarter the gap to
the Bernstein bound is a sum of nonnegative degree-eight terms. -/
private theorem firstQuarter {z : ℝ} (hl : 0 ≤ 4 * z) (hr : 4 * z ≤ 1) :
    diagonalSquare z ≤ 3152925 / 28672 := by
  let u := 1 - 4 * z
  let v := 4 * z - 0
  have hu : 0 ≤ u := sub_nonneg.mpr hr
  have hv : 0 ≤ v := sub_nonneg.mpr hl
  have he : 3152925 / 28672 - diagonalSquare z =
      2025 / 458752 *
        (24912 * u ^ 8 + 199296 * u ^ 7 * v + 668864 * u ^ 6 * v ^ 2 +
         1208704 * u ^ 5 * v ^ 3 + 1267168 * u ^ 4 * v ^ 4 + 782208 * u ^ 3 * v ^ 5 +
         276192 * u ^ 2 * v ^ 6 + 51120 * u * v ^ 7 + 3933 * v ^ 8) := by
    unfold diagonalSquare radial tangential u v
    ring
  rw [← sub_nonneg, he]
  positivity

/-- Helper for sec:finite-comparison. On the second quarter the gap to
the Bernstein bound is a sum of nonnegative degree-eight terms. -/
private theorem secondQuarter {z : ℝ} (hl : 1 ≤ 4 * z) (hr : 4 * z ≤ 2) :
    diagonalSquare z ≤ 3152925 / 28672 := by
  let u := 2 - 4 * z
  let v := 4 * z - 1
  have hu : 0 ≤ u := sub_nonneg.mpr hr
  have hv : 0 ≤ v := sub_nonneg.mpr hl
  have he : 3152925 / 28672 - diagonalSquare z =
      2025 / 458752 *
        (3933 * u ^ 8 + 11808 * u ^ 7 * v + 1008 * u ^ 6 * v ^ 2 +
         107968 * u ^ 4 * v ^ 4 + 251776 * u ^ 3 * v ^ 5 + 233408 * u ^ 2 * v ^ 6 +
         98944 * u * v ^ 7 + 15952 * v ^ 8) := by
    unfold diagonalSquare radial tangential u v
    ring
  rw [← sub_nonneg, he]
  positivity

/-- Helper for sec:finite-comparison. On the third quarter the gap to
the Bernstein bound is a sum of nonnegative degree-eight terms. -/
private theorem thirdQuarter {z : ℝ} (hl : 2 ≤ 4 * z) (hr : 4 * z ≤ 3) :
    diagonalSquare z ≤ 3152925 / 28672 := by
  let u := 3 - 4 * z
  let v := 4 * z - 2
  have hu : 0 ≤ u := sub_nonneg.mpr hr
  have hv : 0 ≤ v := sub_nonneg.mpr hl
  have he : 3152925 / 28672 - diagonalSquare z =
      2025 / 458752 *
        (15952 * u ^ 8 + 156288 * u ^ 7 * v + 634816 * u ^ 6 * v ^ 2 +
         1384320 * u ^ 5 * v ^ 3 + 1756608 * u ^ 4 * v ^ 4 + 1315328 * u ^ 3 * v ^ 5 +
         563696 * u ^ 2 * v ^ 6 + 127392 * u * v ^ 7 + 11997 * v ^ 8) := by
    unfold diagonalSquare radial tangential u v
    ring
  rw [← sub_nonneg, he]
  positivity

/-- Helper for sec:finite-comparison. On the fourth quarter the gap to
the Bernstein bound is a sum of nonnegative degree-eight terms. -/
private theorem fourthQuarter {z : ℝ} (hl : 3 ≤ 4 * z) (hr : 4 * z ≤ 4) :
    diagonalSquare z ≤ 3152925 / 28672 := by
  let u := 4 - 4 * z
  let v := 4 * z - 3
  have hu : 0 ≤ u := sub_nonneg.mpr hr
  have hv : 0 ≤ v := sub_nonneg.mpr hl
  have he : 3152925 / 28672 - diagonalSquare z =
      2025 / 458752 *
        (11997 * u ^ 8 + 64560 * u ^ 7 * v + 123872 * u ^ 6 * v ^ 2 +
         122752 * u ^ 5 * v ^ 3 + 191968 * u ^ 4 * v ^ 4 + 405888 * u ^ 3 * v ^ 5 +
         439488 * u ^ 2 * v ^ 6 + 199296 * u * v ^ 7 + 24912 * v ^ 8) := by
    unfold diagonalSquare radial tangential u v
    ring
  rw [← sub_nonneg, he]
  positivity

/-- sec:finite-comparison. The four Bernstein expansions give the exact
rational upper bound on `A² + B²` used in the experiment. -/
theorem bernsteinBound {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    diagonalSquare z ≤ 3152925 / 28672 := by
  rcases le_total (4 * z) 1 with h | h
  · apply firstQuarter _ h
    linarith only [hz.1]
  rcases le_total (4 * z) 2 with h' | h'
  · exact secondQuarter h h'
  rcases le_total (4 * z) 3 with h'' | h''
  · exact thirdQuarter h' h''
  apply fourthQuarter h''
  linarith only [hz.2]

/-- Helper for sec:finite-comparison. Clamp a rescaled radius to the
unit interval before evaluating the cutoff polynomial. -/
def clip (s : ℝ) : ℝ := min (max s 0) 1

/-- Helper for sec:finite-comparison. The clamping map is nonexpanding. -/
theorem clipLipschitz : LipschitzWith 1 clip :=
  (LipschitzWith.id.max_const 0).min_const 1

/-- Helper for sec:finite-comparison. The argument used in the cutoff. -/
def coordinate (r : ℝ) : ℝ := clip ((3 * r - 1) / 2)

/-- Helper for sec:finite-comparison. The argument remains in the closed
transition interval even in the two constant regions. -/
theorem coordinate_mem (r : ℝ) : coordinate r ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨le_min (le_max_right _ _) zero_le_one, min_le_right _ _⟩

/-- Helper for sec:finite-comparison. The clamped argument agrees with the
linear parameter on the transition region. -/
theorem coordinate_eq {r : ℝ} (hr : r ∈ Set.Icc (1 / 3 : ℝ) 1) :
    coordinate r = (3 * r - 1) / 2 := by
  have hl : 0 ≤ (3 * r - 1) / 2 := by linarith only [hr.1]
  have hu : (3 * r - 1) / 2 ≤ 1 := by linarith only [hr.2]
  rw [coordinate, clip, max_eq_left hl, min_eq_left hu]

/-- Helper for sec:finite-comparison. The normalized radial cutoff. -/
def profile (r : ℝ) : ℝ := quintic (coordinate r)

/-- sec:finite-comparison. The cutoff is one on the inner third and zero
at and beyond the outer radius. Both derivative coefficients vanish there. -/
theorem flatPieces (r : ℝ) :
    (r ≤ 1 / 3 → profile r = 1 ∧ tangential (coordinate r) = 0 ∧
      curvature (coordinate r) = 0) ∧
    (1 ≤ r → profile r = 0 ∧ tangential (coordinate r) = 0 ∧
      curvature (coordinate r) = 0) := by
  constructor
  · intro hr
    have h : (3 * r - 1) / 2 ≤ 0 := by linarith
    have he : coordinate r = 0 := by
      rw [coordinate, clip, max_eq_right h, min_eq_left zero_le_one]
    norm_num [profile, he, quintic, tangential, curvature]
  · intro hr
    have h : 1 ≤ (3 * r - 1) / 2 := by linarith
    have he : coordinate r = 1 := by
      rw [coordinate, clip, min_eq_right (h.trans (le_max_left _ _))]
    norm_num [profile, he, quintic, tangential, curvature]

/-- Helper for sec:finite-comparison. A function with zero derivative at
the clamped argument has zero derivative after composition with the clamp. -/
private theorem flatComposition {f : ℝ → ℝ} {s : ℝ} (hf : HasDerivAt f 0 (clip s)) :
    HasDerivAt (fun t ↦ f (clip t)) 0 s := by
  rw [hasDerivAt_iff_isLittleO] at hf ⊢
  simp only [smul_zero, sub_zero] at hf ⊢
  apply (hf.comp_tendsto (clipLipschitz.continuous.tendsto s)).trans_isBigO
  apply Asymptotics.isBigO_of_le
  intro t
  simpa only [Function.comp_apply, dist_eq_norm, NNReal.coe_one, one_mul] using
    clipLipschitz.dist_le_mul t s

/-- Helper for sec:finite-comparison. Vanishing endpoint derivatives give
a differentiable constant extension of a transition polynomial. -/
private theorem clippedDerivative {f d : ℝ → ℝ} (hf : ∀ t, HasDerivAt f (d t) t)
    (h₀ : d 0 = 0) (h₁ : d 1 = 0) (s : ℝ) :
    HasDerivAt (fun t ↦ f (clip t)) (d (clip s)) s := by
  by_cases h : s ∈ Set.Ioo (0 : ℝ) 1
  · have he (t : ℝ) (ht : t ∈ Set.Ioo (0 : ℝ) 1) : clip t = t := by
      rw [clip, max_eq_left ht.1.le, min_eq_left ht.2.le]
    rw [he s h]
    apply (hf s).congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds h.1 h.2] with t ht
    rw [he t ht]
  have hflat : d (clip s) = 0 := by
    rcases le_or_gt s 0 with hle | hpos
    · rw [clip, max_eq_right hle, min_eq_left zero_le_one, h₀]
    have hu := le_of_not_gt (fun hs ↦ h ⟨hpos, hs⟩)
    rw [clip, min_eq_right (hu.trans (le_max_left _ _)), h₁]
  rw [hflat]
  apply flatComposition
  rw [← hflat]
  exact hf _

/-- Helper for sec:finite-comparison. The change of variable from the
normalized radius to the clipped polynomial argument multiplies by `3/2`. -/
private theorem radialDerivative {f d : ℝ → ℝ}
    (hf : ∀ t, HasDerivAt f (2 / 3 * d t) t)
    (h₀ : d 0 = 0) (h₁ : d 1 = 0) (r : ℝ) :
    HasDerivAt (fun s ↦ f (coordinate s)) (d (coordinate r)) r := by
  have h₀' : 2 / 3 * d 0 = 0 := by rw [h₀, mul_zero]
  have h₁' : 2 / 3 * d 1 = 0 := by rw [h₁, mul_zero]
  have h := clippedDerivative (d := fun t ↦ 2 / 3 * d t) hf h₀' h₁' ((3 * r - 1) / 2)
  have ht := (((hasDerivAt_id' r).const_mul 3).sub_const 1).div_const 2
  have he : 2 / 3 * d (clip ((3 * r - 1) / 2)) * (3 * 1 / 2) = d (coordinate r) := by
    rw [coordinate]
    ring
  rw [← he]
  have hh := h.comp r ht
  exact hh

/-- sec:finite-comparison. The first derivative formula holds at both
interfaces as well as in the open annulus. -/
theorem profileDerivative (r : ℝ) :
    HasDerivAt profile (tangential (coordinate r)) r := by
  apply radialDerivative (f := quintic) (d := tangential)
  · intro t
    unfold quintic tangential
    convert! ((((hasDerivAt_id' t).pow 3).const_mul 10).const_sub 1).add
      (((hasDerivAt_id' t).pow 4).const_mul 15) |>.sub
        (((hasDerivAt_id' t).pow 5).const_mul 6) using 1
    ring
  · norm_num [tangential]
  · norm_num [tangential]

/-- sec:finite-comparison. The second radial derivative also extends
continuously across the inner and outer interfaces. -/
theorem secondDerivative (r : ℝ) :
    HasDerivAt (fun s ↦ tangential (coordinate s)) (curvature (coordinate r)) r := by
  apply radialDerivative
  · intro t
    unfold tangential curvature
    convert! (((hasDerivAt_id' t).pow 2).const_mul (-45)).mul
      (((hasDerivAt_id' t).const_sub 1).pow 2) using 1
    simp only [Pi.pow_apply]
    ring
  · norm_num [curvature]
  · norm_num [curvature]

/-- sec:finite-comparison. The piecewise cutoff is twice continuously
differentiable on the full real line. -/
theorem profileSmooth : ContDiff ℝ 2 profile := by
  have hd : deriv profile = fun r ↦ tangential (coordinate r) :=
    funext fun r ↦ (profileDerivative r).deriv
  have hdd : deriv (fun r ↦ tangential (coordinate r)) = fun r ↦ curvature (coordinate r) :=
    funext fun r ↦ (secondDerivative r).deriv
  apply (contDiff_succ_iff_deriv (n := 1)).mpr
  rw [hd]
  refine ⟨fun r ↦ (profileDerivative r).differentiableAt, ?_, ?_⟩
  · intro h
    simp at h
  rw [contDiff_one_iff_deriv, hdd]
  refine ⟨fun r ↦ (secondDerivative r).differentiableAt, ?_⟩
  unfold coordinate clip curvature
  fun_prop

/-- sec:finite-comparison. The polynomial expression for the radial entry
remains valid on the two constant pieces. -/
theorem radial_eq (r : ℝ) :
    radial (coordinate r) = 2 * tangential (coordinate r) + r * curvature (coordinate r) := by
  rcases le_or_gt r (1 / 3) with hl | hl
  · have h : (3 * r - 1) / 2 ≤ 0 := by linarith
    simp [coordinate, clip, max_eq_right h, radial, tangential, curvature]
  rcases le_or_gt 1 r with hu | hu
  · have h : 1 ≤ (3 * r - 1) / 2 := by linarith
    simp [coordinate, clip, min_eq_right (h.trans (le_max_left _ _)), radial,
      tangential, curvature]
  rw [coordinate_eq ⟨hl.le, hu.le⟩, radial, tangential, curvature]
  ring

/-- sec:finite-comparison. In a radial frame the squared Frobenius norm of
the unscaled correction is at most `(21/2)²` times the squared coefficient norm. -/
theorem frobeniusBound {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1) (d e : ℝ) :
    (d * radial z) ^ 2 + 2 * (e * tangential z) ^ 2 + (d * tangential z) ^ 2 ≤
      (21 / 2) ^ 2 * (d ^ 2 + e ^ 2) := by
  have hd : diagonalSquare z ≤ (21 / 2) ^ 2 := by
    apply (bernsteinBound hz).trans
    norm_num
  have he : 2 * tangential z ^ 2 ≤ (21 / 2) ^ 2 := by
    have hh := pow_le_pow_left₀ (abs_nonneg _) (tangentialBound hz) 2
    rw [sq_abs] at hh
    linarith only [hh]
  rw [diagonalSquare] at hd
  linarith only [mul_le_mul_of_nonneg_right hd (sq_nonneg d),
    mul_le_mul_of_nonneg_right he (sq_nonneg e)]

/-- Helper for sec:finite-comparison. The two-dimensional Cauchy bound
for the action of a symmetric matrix in an orthonormal frame. -/
private theorem frameBound (a b c u v : ℝ) :
    (a * u + b * v) ^ 2 + (b * u + c * v) ^ 2 ≤
      (a ^ 2 + 2 * b ^ 2 + c ^ 2) * (u ^ 2 + v ^ 2) := by
  linarith only [sq_nonneg (a * v - b * u), sq_nonneg (b * v - c * u)]

open DFP.PlanarConvergence (planarNormalTangentDecomposition innerPerpSelf)
open EuclideanPlane (perp)

/-- Helper for sec:finite-comparison. In the radial and tangential frame
the normal and tangential coordinates satisfy Parseval's identity. -/
private theorem frameNorm {n : EuclideanSpace ℝ (Fin 2)} (hn : ‖n‖ = 1)
    (v : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ n v ^ 2 + inner ℝ (perp n) v ^ 2 = ‖v‖ ^ 2 := by
  have h := congrArg (fun w ↦ inner ℝ w v) (planarNormalTangentDecomposition n v hn)
  simp only [inner_add_left, real_inner_smul_left, ← sq, real_inner_self_eq_norm_sq] at h
  exact h.symm

/-- Helper for sec:finite-comparison. Squared norm of a vector specified
by its two coordinates in the radial frame. -/
private theorem sumNorm {n : EuclideanSpace ℝ (Fin 2)} (hn : ‖n‖ = 1) (d e : ℝ) :
    ‖d • n + e • perp n‖ ^ 2 = d ^ 2 + e ^ 2 := by
  have hp : inner ℝ (perp n) n = 0 := (real_inner_comm _ _).trans (innerPerpSelf n)
  rw [← frameNorm hn]
  simp only [inner_add_right, real_inner_smul_right, innerPerpSelf, hp,
    real_inner_self_eq_norm_sq, perp.norm_map, hn, one_pow, mul_one, mul_zero,
    add_zero, zero_add]

/-- Helper for sec:finite-comparison. The linear map with entries
`d A, e B, e B, d B` expressed without choosing coordinate vectors. -/
def frameMap (n a : EuclideanSpace ℝ (Fin 2)) (z : ℝ) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (tangential z * inner ℝ n a) • ContinuousLinearMap.id ℝ _ +
    tangential z • ((innerSL ℝ n).smulRight a + (innerSL ℝ a).smulRight n) +
    ((radial z - 3 * tangential z) * inner ℝ n a) • (innerSL ℝ n).smulRight n

/-- Helper for sec:finite-comparison. Action of the frame operator on an
arbitrary vector, before choosing a tangential coordinate. -/
theorem frameMap_apply (n a : EuclideanSpace ℝ (Fin 2)) (z : ℝ)
    (v : EuclideanSpace ℝ (Fin 2)) :
    frameMap n a z v =
      (tangential z * inner ℝ n a) • v +
      tangential z • (inner ℝ n v • a + inner ℝ a v • n) +
      ((radial z - 3 * tangential z) * inner ℝ n a) • (inner ℝ n v • n) := by
  simp only [frameMap, add_apply, smul_apply,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]

/-- sec:finite-comparison. In the basis `(n, perp n)`, the two columns of
the unscaled Hessian correction are `(d A,e B)` and `(e B,d B)`. -/
theorem frameColumns {n : EuclideanSpace ℝ (Fin 2)} (hn : ‖n‖ = 1)
    (a : EuclideanSpace ℝ (Fin 2)) (z : ℝ) :
    let d := inner ℝ n a
    let e := inner ℝ (perp n) a
    frameMap n a z n = (d * radial z) • n + (e * tangential z) • perp n ∧
    frameMap n a z (perp n) =
      (e * tangential z) • n + (d * tangential z) • perp n := by
  dsimp only
  constructor
  · rw [frameMap_apply, real_inner_self_eq_norm_sq, hn, real_inner_comm n a,
      one_pow, one_smul, one_smul]
    have he := planarNormalTangentDecomposition n a hn
    linear_combination (norm := module) tangential z • he
  · rw [frameMap_apply, innerPerpSelf, real_inner_comm a (perp n), zero_smul]
    module

/-- sec:finite-comparison. The Euclidean operator norm of the frame
matrix is bounded uniformly over all directions and radii. -/
theorem frameOperatorBound {n : EuclideanSpace ℝ (Fin 2)} (hn : ‖n‖ = 1)
    (a : EuclideanSpace ℝ (Fin 2)) {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    ‖frameMap n a z‖ ≤ 21 / 2 * ‖a‖ := by
  have hpos : 0 ≤ 21 / 2 * ‖a‖ := by positivity
  apply ContinuousLinearMap.opNorm_le_bound _ hpos
  intro v
  let d := inner ℝ n a
  let e := inner ℝ (perp n) a
  let u := inner ℝ n v
  let w := inner ℝ (perp n) v
  have he : frameMap n a z v =
      (d * radial z * u + e * tangential z * w) • n +
      (e * tangential z * u + d * tangential z * w) • perp n := by
    have hv : v = u • n + w • perp n := planarNormalTangentDecomposition n v hn
    obtain ⟨hc₁, hc₂⟩ := frameColumns hn a z
    rw [hv, map_add, map_smul, map_smul, hc₁, hc₂]
    dsimp only [d, e]
    module
  rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg hpos (norm_nonneg v)), he, sumNorm hn]
  apply (frameBound _ _ _ _ _).trans
  have hb := mul_le_mul_of_nonneg_right (frobeniusBound hz d e)
    (add_nonneg (sq_nonneg u) (sq_nonneg w))
  simpa only [u, w, d, e, frameNorm hn, mul_pow] using hb

/-- Helper for sec:finite-comparison. Outward radial direction from a
correction center, with the zero vector assigned at the center. -/
def direction (y : EuclideanSpace ℝ (Fin 2)) := ‖y‖⁻¹ • y

/-- Helper for sec:finite-comparison. The outward direction has unit
length off the center. -/
theorem direction_unit {y : EuclideanSpace ℝ (Fin 2)} (hy : y ≠ 0) :
    ‖direction y‖ = 1 := by
  rw [direction, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy)]

/-- Helper for sec:finite-comparison. The derivative of the distance from
the center is the radial component of the displacement. -/
private theorem normDerivative {y : EuclideanSpace ℝ (Fin 2)} (hy : y ≠ 0) :
    HasFDerivAt (fun w ↦ ‖w‖) (innerSL ℝ (direction y)) y := by
  have hp := norm_ne_zero_iff.mpr hy
  have h := (hasFDerivAt_id (𝕜 := ℝ) y).norm_sq.sqrt (pow_ne_zero 2 hp)
  simp only [id_eq, Real.sqrt_sq (norm_nonneg _)] at h
  apply h.congr_fderiv
  ext v
  simp only [direction, smul_apply, add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply, innerSL_apply_apply, real_inner_smul_left, smul_eq_mul,
    two_smul]
  field_simp
  all_goals ring

/-- Helper for sec:finite-comparison. Differentiating the unit direction
projects onto the tangent line and divides by the radius. -/
private theorem directionDerivative {y : EuclideanSpace ℝ (Fin 2)} (hy : y ≠ 0) :
    HasFDerivAt direction (‖y‖⁻¹ • (ContinuousLinearMap.id ℝ _ -
      (innerSL ℝ (direction y)).smulRight (direction y))) y := by
  have h := (hasDerivAt_inv (norm_ne_zero_iff.mpr hy)).comp_hasFDerivAt y (normDerivative hy)
  have hd := h.fun_smul (hasFDerivAt_id (𝕜 := ℝ) y)
  apply hd.congr_fderiv
  ext v : 1
  simp only [Function.comp_apply, id_eq, direction, add_apply, smul_apply, sub_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply,
    innerSL_apply_apply, real_inner_smul_left, smul_eq_mul, ← inv_pow]
  module

/-- Helper for sec:finite-comparison. One affine correction with its
center translated to the origin. -/
def patch (a : EuclideanSpace ℝ (Fin 2)) (σ : ℝ) (y : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  profile (‖y‖ / σ) * inner ℝ a y

/-- Helper for sec:finite-comparison. The patch agrees with its prescribed
linear part throughout the open core, including the center. -/
theorem patch_core (a : EuclideanSpace ℝ (Fin 2)) {σ : ℝ} (hσ : 0 < σ)
    {y : EuclideanSpace ℝ (Fin 2)} (hy : ‖y‖ < σ / 3) :
    patch a σ =ᶠ[𝓝 y] inner ℝ a := by
  filter_upwards [continuous_norm.continuousAt.eventually_lt_const hy] with w hw
  have h : ‖w‖ / σ ≤ 1 / 3 := by
    rw [div_le_iff₀ hσ]
    linarith only [hw]
  rw [patch, ((flatPieces _).1 h).1, one_mul]

/-- sec:finite-comparison. Each affine correction is globally `C²`,
including the center and both circular interfaces. -/
theorem patchSmooth (a : EuclideanSpace ℝ (Fin 2)) {σ : ℝ} (hσ : 0 < σ) :
    ContDiff ℝ 2 (patch a σ) := by
  rw [contDiff_iff_contDiffAt]
  intro y
  by_cases hy : y = 0
  · subst y
    have h0 : ‖(0 : EuclideanSpace ℝ (Fin 2))‖ < σ / 3 := by
      rw [norm_zero]
      positivity
    exact (innerSL ℝ a).contDiff.contDiffAt.congr_of_eventuallyEq (patch_core a hσ h0)
  have hr : ContDiffAt ℝ 2 (fun w ↦ ‖w‖ / σ) y :=
    (contDiffAt_id.norm ℝ hy).div_const σ
  exact (profileSmooth.contDiffAt.comp y hr).mul (innerSL ℝ a).contDiff.contDiffAt

/-- Helper for sec:finite-comparison. Normalizing the radius multiplies
its derivative by the inverse support width. -/
private theorem scaledNormDerivative (σ : ℝ) {y : EuclideanSpace ℝ (Fin 2)} (hy : y ≠ 0) :
    HasFDerivAt (fun w ↦ ‖w‖ / σ) (σ⁻¹ • innerSL ℝ (direction y)) y := by
  simpa only [div_eq_mul_inv] using (normDerivative hy).mul_const σ⁻¹

/-- Helper for sec:finite-comparison. Off the center the gradient is the
cutoff times the coefficient plus a purely radial term. -/
theorem patchGradient (a : EuclideanSpace ℝ (Fin 2)) (σ : ℝ)
    {y : EuclideanSpace ℝ (Fin 2)} (hy : y ≠ 0) :
    gradient (patch a σ) y = profile (‖y‖ / σ) • a +
      (inner ℝ a y * σ⁻¹ * tangential (coordinate (‖y‖ / σ))) • direction y := by
  apply HasGradientAt.gradient
  rw [hasGradientAt_iff_hasFDerivAt]
  have h := (profileDerivative (‖y‖ / σ)).comp_hasFDerivAt y (scaledNormDerivative σ hy)
  have hd := h.fun_mul (innerSL ℝ a).hasFDerivAt
  apply hd.congr_fderiv
  ext v
  simp only [Function.comp_apply, InnerProductSpace.toDual_apply_apply, inner_add_left,
    real_inner_smul_left, add_apply, smul_apply, smul_eq_mul, innerSL_apply_apply]
  ring

/-- Helper for sec:finite-comparison. In the inner third the patch
gradient is constant and its derivative vanishes. -/
theorem gradientCore (a : EuclideanSpace ℝ (Fin 2)) {σ : ℝ} (hσ : 0 < σ)
    {y : EuclideanSpace ℝ (Fin 2)} (hy : ‖y‖ < σ / 3) :
    gradient (patch a σ) y = a ∧ HasFDerivAt (𝕜 := ℝ) (gradient (patch a σ)) 0 y := by
  have h (w : EuclideanSpace ℝ (Fin 2)) : gradient (inner ℝ a) w = a := by
    apply HasGradientAt.gradient
    rw [hasGradientAt_iff_hasFDerivAt]
    exact (innerSL ℝ a).hasFDerivAt
  have hlocal := (patch_core a hσ hy).gradient
  rw [funext h] at hlocal
  exact ⟨hlocal.eq_of_nhds, (hasFDerivAt_const a y).congr_of_eventuallyEq hlocal⟩

/-- Helper for sec:finite-comparison. The normal component of the
coefficient times the radius is the original linear factor. -/
private theorem linearFactor (a : EuclideanSpace ℝ (Fin 2))
    {y : EuclideanSpace ℝ (Fin 2)} (hy : y ≠ 0) :
    inner ℝ a y = ‖y‖ * inner ℝ (direction y) a := by
  rw [direction, real_inner_smul_left, ← mul_assoc, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hy),
    one_mul, real_inner_comm]

/-- Helper for sec:finite-comparison. Differentiating the radial component
of the gradient gives the two entries of the correction in the radial frame. -/
private theorem offCenterDerivative (a : EuclideanSpace ℝ (Fin 2)) (σ : ℝ)
    {y : EuclideanSpace ℝ (Fin 2)} (hy : y ≠ 0) :
    HasFDerivAt (gradient (patch a σ))
      (σ⁻¹ • frameMap (direction y) a (coordinate (‖y‖ / σ))) y := by
  have hr := scaledNormDerivative σ hy
  have hf := (profileDerivative (‖y‖ / σ)).comp_hasFDerivAt y hr
  have hb := (secondDerivative (‖y‖ / σ)).comp_hasFDerivAt y hr
  have hc := ((innerSL ℝ a).hasFDerivAt.mul_const σ⁻¹).fun_mul hb
  have hd := (hf.smul_const a).fun_add (hc.fun_smul (directionDerivative hy))
  have hgrad := hd.congr_of_eventuallyEq (f₁ := gradient (patch a σ))
  refine HasFDerivAt.congr_fderiv (hgrad ?_) ?_
  · filter_upwards [eventually_ne_nhds hy] with w hw
    exact patchGradient a σ hw
  · ext v : 1
    simp only [add_apply, smul_apply, sub_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.id_apply, Function.comp_apply, innerSL_apply_apply, smul_eq_mul,
      frameMap_apply, radial_eq, div_eq_mul_inv]
    have he (b : ℝ) : inner ℝ a y * σ⁻¹ * b * ‖y‖⁻¹ =
        inner ℝ (direction y) a * σ⁻¹ * b := by
      have hp := norm_ne_zero_iff.mpr hy
      rw [linearFactor a hy]
      field_simp
    rw [smul_smul (inner ℝ a y * σ⁻¹ * _) ‖y‖⁻¹, he, linearFactor a hy]
    module

/-- Helper for sec:finite-comparison. Vanishing of both coefficients
annihilates the entire linear map. -/
private theorem frameZero (n a : EuclideanSpace ℝ (Fin 2)) {r : ℝ}
    (hb : tangential (coordinate r) = 0) (hc : curvature (coordinate r) = 0) :
    frameMap n a (coordinate r) = 0 := by
  rw [frameMap, radial_eq, hb, hc]
  simp

/-- sec:finite-comparison. The Hessian formula is valid at every point.
The zero gradient of the cutoff at the center removes the singular direction. -/
theorem patchDerivative (a : EuclideanSpace ℝ (Fin 2)) {σ : ℝ} (hσ : 0 < σ)
    (y : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (gradient (patch a σ))
      (σ⁻¹ • frameMap (direction y) a (coordinate (‖y‖ / σ))) y := by
  by_cases hy : y = 0
  · subst y
    have h0 : ‖(0 : EuclideanSpace ℝ (Fin 2))‖ < σ / 3 := by
      rw [norm_zero]
      positivity
    have hc : (0 : ℝ) ≤ 1 / 3 := by norm_num
    obtain ⟨_, hb, ht⟩ := (flatPieces _).1 hc
    rw [norm_zero, zero_div, frameZero _ _ hb ht]
    apply (gradientCore a hσ h0).2.congr_fderiv
    ext v : 1
    simp
  exact offCenterDerivative a σ hy

/-- sec:finite-comparison. The actual Hessian is the radial frame operator
scaled by the inverse support radius. -/
theorem patchHessian (a : EuclideanSpace ℝ (Fin 2)) {σ : ℝ} (hσ : 0 < σ)
    (y : EuclideanSpace ℝ (Fin 2)) :
    hessian (patch a σ) y = σ⁻¹ • frameMap (direction y) a (coordinate (‖y‖ / σ)) := by
  rw [hessian_def]
  exact (patchDerivative a hσ y).fderiv

/-- Helper for sec:finite-comparison. The value and first two derivatives
of a patch vanish on the closed exterior of its support disk. -/
theorem exterior (a : EuclideanSpace ℝ (Fin 2)) {σ : ℝ} (hσ : 0 < σ)
    {y : EuclideanSpace ℝ (Fin 2)} (hy : σ ≤ ‖y‖) :
    patch a σ y = 0 ∧ gradient (patch a σ) y = 0 ∧ hessian (patch a σ) y = 0 := by
  obtain ⟨hv, hb, hc⟩ := (flatPieces _).2 ((one_le_div hσ).mpr hy)
  rw [patchGradient a σ (norm_pos_iff.mp (hσ.trans_le hy)), patchHessian a hσ,
    frameZero _ _ hb hc, patch, hv, hb]
  simp

/-- sec:finite-comparison. The `21/2` estimate applies to the Euclidean
operator norm of the Hessian of the actual correction. -/
theorem patchBound (a : EuclideanSpace ℝ (Fin 2)) {σ : ℝ} (hσ : 0 < σ)
    (y : EuclideanSpace ℝ (Fin 2)) :
    ‖hessian (patch a σ) y‖ ≤ 21 / 2 * (‖a‖ / σ) := by
  by_cases hy : y = 0
  · subst y
    have h0 : ‖(0 : EuclideanSpace ℝ (Fin 2))‖ < σ / 3 := by
      rw [norm_zero]
      positivity
    rw [hessian_def, (gradientCore a hσ h0).2.fderiv, norm_zero]
    positivity
  rw [patchHessian a hσ, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hσ,
    ← div_eq_inv_mul, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right
    (frameOperatorBound (direction_unit hy) a (coordinate_mem _)) hσ.le

/-- Helper for sec:finite-comparison. The rank-one operator defined by
two smooth vector fields varies smoothly with their common argument. -/
private theorem outerSmooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → EuclideanSpace ℝ (Fin 2)} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) :
    ContDiff ℝ 1 (fun x ↦ (innerSL ℝ (f x)).smulRight (g x)) := by
  let D : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := innerSL ℝ
  let T := ContinuousLinearMap.smulRightL ℝ (EuclideanSpace ℝ (Fin 2))
    (EuclideanSpace ℝ (Fin 2))
  exact (T.contDiff.comp (D.contDiff.comp hf)).clm_apply hg

/-- Helper for sec:finite-comparison. The frame operator depends smoothly
on the direction and the polynomial argument treated as independent variables. -/
private theorem frameSmooth (a : EuclideanSpace ℝ (Fin 2)) (σ : ℝ) :
    ContDiff ℝ 1 (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ σ⁻¹ • frameMap p.1 a p.2) := by
  have h : ContDiff ℝ 1 (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ inner ℝ p.1 a) :=
    contDiff_fst.inner ℝ contDiff_const
  have hB : ContDiff ℝ 1 (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ tangential p.2) := by
    unfold tangential
    fun_prop
  have hA : ContDiff ℝ 1 (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ radial p.2) := by
    unfold radial
    fun_prop
  have hf : ContDiff ℝ 1 (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ p.1) := contDiff_fst
  have ha : ContDiff ℝ 1 (fun _ : EuclideanSpace ℝ (Fin 2) × ℝ ↦ a) := contDiff_const
  have hid : ContDiff ℝ 1 (fun _ : EuclideanSpace ℝ (Fin 2) × ℝ ↦
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) := contDiff_const
  have hsub := hA.sub ((contDiff_const (c := (3 : ℝ))).mul hB)
  have hsum := (outerSmooth hf ha).add (outerSmooth ha hf)
  have hterms := ((hB.mul h).smul hid).add (hB.smul hsum) |>.add
    ((hsub.mul h).smul (outerSmooth hf hf))
  exact (contDiff_const (c := σ⁻¹)).smul hterms

/-- Helper for sec:finite-comparison. A smooth first coordinate and a
locally Lipschitz second coordinate give a locally Lipschitz composite
at each point where the first coordinate is regular. -/
private theorem lipschitzPair {E F T : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [PseudoMetricSpace T]
    {f : E → F} {g : E → ℝ} {φ : F × ℝ → T} {y : E}
    (hf : ContDiffAt ℝ 1 f y) (hg : LocallyLipschitz g) (hφ : LocallyLipschitz φ) :
    ∃ K, ∃ t ∈ 𝓝 y, LipschitzOnWith K (fun w ↦ φ (f w, g w)) t := by
  obtain ⟨K₁, s, hs, h₁⟩ := hf.exists_lipschitzOnWith
  obtain ⟨K₂, t, ht, h₂⟩ := hg y
  let p := fun w ↦ (f w, g w)
  have hp : ContinuousAt p y := hf.continuousAt.prodMk hg.continuous.continuousAt
  obtain ⟨K₃, u, hu, h₃⟩ := hφ (p y)
  let v := (s ∩ t) ∩ p ⁻¹' u
  have hv : v ∈ 𝓝 y := inter_mem (inter_mem hs ht) (hp.preimage_mem_nhds hu)
  have hs' : v ⊆ s := fun _ hx ↦ hx.1.1
  have ht' : v ⊆ t := fun _ hx ↦ hx.1.2
  have hpv : LipschitzOnWith (max K₁ K₂) p v := (h₁.mono hs').prodMk (h₂.mono ht')
  have hmaps : Set.MapsTo p v u := fun _ hx ↦ hx.2
  exact ⟨K₃ * max K₁ K₂, v, hv, h₃.comp hpv hmaps⟩

/-- Helper for sec:finite-comparison. Local Lipschitz continuity of the
Hessian across both interfaces follows from clamping the polynomial argument. -/
theorem patchLocallyLipschitz (a : EuclideanSpace ℝ (Fin 2)) {σ : ℝ} (hσ : 0 < σ) :
    LocallyLipschitz (hessian (patch a σ)) := by
  intro y
  by_cases hy : y = 0
  · subst y
    have ht : ‖(0 : EuclideanSpace ℝ (Fin 2))‖ < σ / 3 := by
      rw [norm_zero]
      positivity
    refine ⟨0, {w | ‖w‖ < σ / 3}, continuous_norm.continuousAt.eventually_lt_const ht, ?_⟩
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro x hx z hz
    rw [hessian_def, hessian_def, (gradientCore a hσ hx).2.fderiv,
      (gradientCore a hσ hz).2.fderiv, dist_self]
    positivity
  have hd : ContDiffAt ℝ 1 direction y :=
    ((contDiffAt_id.norm ℝ hy).inv (norm_ne_zero_iff.mpr hy)).smul contDiffAt_id
  have hc : ContDiff ℝ 1 (fun r : ℝ ↦ (3 * (r / σ) - 1) / 2) := by fun_prop
  have hz : LocallyLipschitz (fun w : EuclideanSpace ℝ (Fin 2) ↦ coordinate (‖w‖ / σ)) :=
    clipLipschitz.locallyLipschitz.comp
      (hc.locallyLipschitz.comp lipschitzWith_one_norm.locallyLipschitz)
  rw [funext (patchHessian a hσ)]
  exact lipschitzPair hd hz (frameSmooth a σ).locallyLipschitz

/-- Helper for sec:finite-comparison. A locally Lipschitz map with
bounded values and bounded support in the plane is globally Lipschitz. -/
private theorem lipschitzOfBoundedSupport {E : Type*} [NormedAddCommGroup E]
    {g : EuclideanSpace ℝ (Fin 2) → E} {R B : ℝ} (hB : 0 ≤ B)
    (hl : LocallyLipschitz g) (hb : ∀ x, ‖g x‖ ≤ B)
    (he : ∀ x, R ≤ ‖x‖ → g x = 0) :
    ∃ K, LipschitzWith K g := by
  obtain ⟨K, hk⟩ := hl.locallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (isCompact_closedBall 0 (R + 1))
  let L : NNReal := max K ⟨B, hB⟩
  refine ⟨L, LipschitzWith.of_dist_le_mul ?_⟩
  intro x y
  wlog hxy : ‖x‖ ≤ ‖y‖ generalizing x y
  · rw [dist_comm, dist_comm x y]
    exact this y x (le_of_not_ge hxy)
  rcases le_or_gt ‖y‖ (R + 1) with hy | hy
  · have hx' : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (R + 1) := by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact hxy.trans hy
    have hy' : y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (R + 1) := by
      rwa [Metric.mem_closedBall, dist_zero_right]
    have hkl : (K : ℝ) ≤ L := NNReal.coe_le_coe.mpr (le_max_left _ _)
    exact (hk.dist_le_mul x hx' y hy').trans
      (mul_le_mul_of_nonneg_right hkl dist_nonneg)
  have hry : R ≤ ‖y‖ := by linarith only [hy]
  rw [he y hry, dist_zero_right]
  rcases le_or_gt R ‖x‖ with hx | hx
  · rw [he x hx, norm_zero]
    positivity
  have hd : 1 ≤ dist x y := by
    rw [dist_comm, dist_eq_norm]
    linarith only [norm_sub_norm_le y x, hy, hx]
  have hbl : B ≤ (L : ℝ) := NNReal.coe_le_coe.mpr (le_max_right K ⟨B, hB⟩)
  exact (hb x).trans (hbl.trans (le_mul_of_one_le_right (NNReal.coe_nonneg L) hd))

/-- sec:finite-comparison. Each localized correction has a globally
Lipschitz Hessian, including pairs that cross either support interface. -/
theorem patchLipschitz (a : EuclideanSpace ℝ (Fin 2)) {σ : ℝ} (hσ : 0 < σ) :
    ∃ K, LipschitzWith K (hessian (patch a σ)) := by
  have hB : 0 ≤ 21 / 2 * (‖a‖ / σ) := by positivity
  exact lipschitzOfBoundedSupport hB (patchLocallyLipschitz a hσ) (patchBound a hσ)
    (fun _ hy ↦ (exterior a hσ hy).2.2)

end FiniteExperiment

end DFPWolfe.AdaptivePolar
