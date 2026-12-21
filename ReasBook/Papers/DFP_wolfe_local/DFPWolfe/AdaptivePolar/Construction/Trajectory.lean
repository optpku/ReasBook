/-
Copyright (c) 2026 Zichen Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang
-/
module

public import DFPWolfe.AdaptivePolar.Polar.Cycles
import all DFPWolfe.Support.FixedPolar.SingleStepLimit
import all ReasLib.LinearAlgebra.Matrix.RealSymmetric2

/-!
# Separation, radial products and interpolation of the adaptive orbit
-/

@[expose] public section
noncomputable section

open Filter
open scoped Matrix Topology ContDiff

namespace DFPWolfe.AdaptivePolar

open DFP.Polar.General
open DFPWolfe.Support.FixedPolar.SingleStepLimit

open DFP.Polar (polarUnit)

/-- Helper for lem:fixed-geometry. For an angle of at least one radian,
changes of scale and accumulated angle are paid for by the radial drop. -/
private theorem farSeparation {r θ b : ℕ → ℝ} {A c : ℝ} (hA : 0 < A) (hc : 0 < c)
    (hb : ∀ k, 0 < b k) (hm : Antitone b)
    (hd : ∀ k, b k - b (k + 1) ≤ A * b k ^ 2)
    (hu : ∀ k, θ (k + 1) - θ k ≤ A * b k)
    (hr : ∀ k, c * b k ^ 2 ≤ r k - r (k + 1))
    {k m : ℕ} (hkm : k ≤ m) (hθ : 1 ≤ θ m - θ k) :
    c / (2 * A) * b k ≤ r k - r m := by
  have hsum (i : ℕ) (hi : i ∈ Finset.Ico k m) :
      c * ((b i - b (i + 1)) + b m * (θ (i + 1) - θ i)) ≤
        2 * A * (r i - r (i + 1)) := by
    have h₁ := mul_le_mul_of_nonneg_left (hu i) (hb m).le
    have h₂ := mul_le_mul_of_nonneg_right (hm (Finset.mem_Ico.mp hi).2.le)
      (mul_pos hA (hb i)).le
    have h₃ : (b i - b (i + 1)) + b m * (θ (i + 1) - θ i) ≤ 2 * A * b i ^ 2 := by
      linarith only [h₁, h₂, hd i]
    linarith only [mul_le_mul_of_nonneg_left h₃ hc.le,
      mul_le_mul_of_nonneg_left (hr i) hA.le]
  have h := Finset.sum_le_sum hsum
  rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_Ico_sub θ hkm, Geometry.sum_radius_drop_Ico b k m hkm,
    Geometry.sum_radius_drop_Ico r k m hkm] at h
  rw [div_mul_eq_mul_div, div_le_iff₀ (mul_pos zero_lt_two hA)]
  have hle : b k ≤ b k - b m + b m * (θ m - θ k) := by
    linarith only [mul_le_mul_of_nonneg_left hθ (hb m).le]
  exact (mul_le_mul_of_nonneg_left hle hc.le).trans (h.trans_eq (mul_comm _ _))

/-- Helper for lem:fixed-geometry. The near and far cases give the separation
bound of eq:fixed-separation for arbitrary decreasing adaptive scales. -/
theorem polarSeparation {r θ b : ℕ → ℝ} {a A c : ℝ} (ha : 0 < a) (hA : 0 < A)
    (hc : 0 < c) (hr : ∀ k, 1 ≤ r k) (hb : ∀ k, 0 < b k) (hm : Antitone b)
    (hd : ∀ k, b k - b (k + 1) ≤ A * b k ^ 2)
    (hl : ∀ k, a * b k ≤ θ (k + 1) - θ k)
    (hu : ∀ k, θ (k + 1) - θ k ≤ A * b k)
    (hdrop : ∀ k, c * b k ^ 2 ≤ r k - r (k + 1)) :
    ∀ k m, k ≠ m → min (2 / Real.pi * a) (c / (2 * A)) * max (b k) (b m) ≤
      dist (Geometry.point r θ k) (Geometry.point r θ m) := by
  have hmono : StrictMono θ := strictMono_nat_of_lt_succ
    (fun i ↦ sub_pos.mp ((mul_pos ha (hb i)).trans_le (hl i)))
  intro k m hne
  wlog hkm : k < m generalizing k m
  · rw [max_comm, dist_comm]
    exact this m k hne.symm (lt_of_le_of_ne (le_of_not_gt hkm) hne.symm)
  rw [max_eq_left (hm hkm.le), dist_comm, dist_eq_norm]
  have hrk := zero_lt_one.trans_le (hr k)
  have hrm := zero_lt_one.trans_le (hr m)
  rcases le_total 1 (θ m - θ k) with hfar | hnear
  · apply le_trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (hb k).le)
    exact (farSeparation hA hc hb hm hd hu hdrop hkm.le hfar).trans
      (Geometry.radius_sub_le_point_distance k m hrk.le hrm.le)
  · have hπ : (1 : ℝ) ≤ Real.pi := by linarith [Real.two_le_pi]
    have ht : a * b k ≤ θ m - θ k :=
      (hl k).trans (sub_le_sub (hmono.monotone hkm) le_rfl)
    have hch := DFP.Polar.PointGeometry.polarChord_angle_lower (r m) (r k) (θ m) (θ k)
      (hr m) (hr k) (sub_nonneg.mpr (hmono hkm).le) (hnear.trans hπ)
    apply le_trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (hb k).le)
    rw [mul_assoc, Geometry.point_def, Geometry.point_def]
    exact (mul_le_mul_of_nonneg_left ht (div_pos zero_lt_two Real.pi_pos).le).trans hch

/-- Helper for lem:fixed-realization. Passing to a cluster point of the same
angle gives the distance from each support center to the closed unit disk. -/
theorem diskMargin {r θ b : ℕ → ℝ} {κ : ℝ} (hκ : 0 < κ)
    (hr : ∀ k, 1 ≤ r k) (hc : ∀ φ, MapClusterPt (polarUnit φ) atTop (Geometry.point r θ))
    (hsep : ∀ k m, k ≠ m → κ * max (b k) (b m) ≤
      dist (Geometry.point r θ k) (Geometry.point r θ m)) (k : ℕ) :
    1 + κ * b k ≤ r k := by
  obtain ⟨j, hj, ht⟩ := (hc (θ k)).tendsto_subseq
  have h : κ * b k ≤ dist (Geometry.point r θ k) (polarUnit (θ k)) := by
    apply ge_of_tendsto (tendsto_const_nhds.dist ht)
    filter_upwards [hj.tendsto_atTop.eventually (eventually_gt_atTop k)] with i hi
    exact (mul_le_mul_of_nonneg_left (le_max_left _ _) hκ.le).trans (hsep k _ hi.ne)
  have he : r k • polarUnit (θ k) - polarUnit (θ k) = (r k - 1) • polarUnit (θ k) := by
    rw [sub_smul, one_smul]
  rw [dist_eq_norm, Geometry.point_def, he, norm_smul,
    Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (hr k)),
    DFP.Polar.PointGeometry.polarUnit_norm, mul_one] at h
  linarith

/-- Helper for lem:fixed-realization. The separated polar data of Lemma 5
give the prescribed jets and the global Hessian estimates on the very same
points for every permitted support width. The constant is independent of `τ₀`. -/
theorem realizeSeparatedData {β : ℝ} (hβ : 0 < β) (hβ' : β < 1) :
    ∃ C ≥ 0, ∀ (r θ b ζ : ℕ → ℝ) (κ σ τ₀ : ℝ),
      0 < σ → σ < κ / 4 → 0 < τ₀ → (∀ k, 0 < b k) → (∀ k, b k ≤ τ₀) →
      Tendsto b atTop (𝓝 0) → (∀ k, 1 ≤ r k) → (∀ k, r k ≤ 2) →
      Tendsto r atTop (𝓝 1) →
      (∀ φ, MapClusterPt (polarUnit φ) atTop (Geometry.point r θ)) →
      (∀ k m, k ≠ m → κ * max (b k) (b m) ≤
        dist (Geometry.point r θ k) (Geometry.point r θ m)) →
      (∀ k, |ζ k - 1| ≤ b k ^ (1 + β)) →
      let x := Geometry.point r θ
      let f := DFP.Polar.InterpolationSum.objective x (fun k ↦ σ * b k)
        (fun k ↦ (ζ k - 1) • x k)
      ContDiff ℝ 2 f ∧
      (∀ k, f (x k) = (1 / 2 : ℝ) * r k ^ 2 ∧ gradient f (x k) = ζ k • x k ∧
        hessian f (x k) = 1) ∧
      (∀ y, ‖y‖ ≤ 1 → f y = (1 / 2 : ℝ) * ‖y‖ ^ 2) ∧
      (∀ y, ‖hessian f y - 1‖ ≤ C * (2 / σ) * τ₀ ^ β) ∧
      (∀ y z, ‖hessian f y - hessian f z‖ ≤
        2 * C * (2 * σ ^ (-(1 + β))) * ‖y - z‖ ^ β) := by
  obtain ⟨C, hC, hbound⟩ := InterpolationBounds.exists_objective_bounds_of_powerScale
    (E := EuclideanSpace ℝ (Fin 2))
  refine ⟨C, hC, ?_⟩
  intro r θ b ζ κ σ τ₀ hσ hσκ hτ hb hupper hlim hr htwo hr₀ hc hsep hζ x f
  have hκ : 0 < κ := by linarith
  have hsmall : 2 * σ ≤ κ := by linarith
  have hnorm (k) : ‖x k‖ = r k :=
    Geometry.point_norm k (zero_le_one.trans (hr k))
  let a := fun k ↦ (ζ k - 1) • x k
  have hcoef (k) : ‖a k‖ ≤ 2 * b k ^ (1 + β) := by
    dsimp only [a]
    rw [mul_comm, norm_smul, Real.norm_eq_abs, hnorm]
    exact mul_le_mul (hζ k) (htwo k) (zero_le_one.trans (hr k))
      (Real.rpow_nonneg (hb k).le _)
  have hgeom : DFP.Polar.InterpolationSum.Geometry x (fun k ↦ σ * b k) a := by
    refine ⟨fun k ↦ mul_pos hσ (hb k),
      Geometry.supportBalls_disjoint_of_separation (fun i ↦ (hb i).le) hσ.le hsmall hsep,
      ?_, ?_, Geometry.coefficient_div_radius_tendsto_zero hb hlim hσ hβ hcoef⟩
    · simp only [hnorm]
      exact hr₀
    · intro k
      rw [hnorm, ← mul_assoc]
      exact (add_le_add le_rfl (mul_le_mul_of_nonneg_right hsmall (hb k).le)).trans
        (diskMargin hκ hr hc hsep k)
  obtain ⟨hf, hh, hholder⟩ := hbound β hβ.le hβ'.le x (fun i ↦ σ * b i) a b σ 2 τ₀
    hgeom hσ zero_le_two hτ hb hupper (fun _ ↦ rfl) hcoef
  refine ⟨hf, ?_, fun _ hy ↦
    DFP.Polar.InterpolationSum.objective_eq_quadratic_of_norm_le_one hgeom hy, hh, hholder⟩
  intro k
  refine ⟨?_, ?_, ?_⟩
  · exact (DFP.Polar.InterpolationSum.objective_center hgeom k).trans
      (congrArg (fun t : ℝ ↦ (1 / 2 : ℝ) * t ^ 2) (hnorm k))
  · apply (DFP.Polar.InterpolationSum.gradient_objective_center hgeom k).trans
    simp only [a, sub_smul, one_smul]
    abel
  · rw [hessian_def]
    exact DFP.Polar.InterpolationSum.hessian_objective_center hgeom k

namespace Reference

open DFP.Polar (omegaOf radiusRatioOf)
open RadiusBounds (radiusAtSlope radiusCoefficient)

/-- Helper for lem:fixed-geometry. The bounds on the turn and the radial factor
and the two strict Wolfe inequalities after multiplication by the positive
denominators in eq:fixed-wolfe-ratios. -/
def StepBounds (d D c₁ c₂ : ℝ) (Z : Matrix (Fin 2) (Fin 2) ℝ) (δ ζ η b : ℝ) : Prop :=
  let w := radiusRatioOf Z δ
  let q := omegaOf Z
  b / d ≤ δ ∧ δ ≤ D * b ∧
  b ^ 2 / d ≤ w - 1 ∧ w - 1 ≤ D * b ^ 2 ∧
  c₁ * (2 * ζ * q * Real.sin δ * w) < w ^ 2 - 1 ∧
  η * |q * Real.cos δ - Real.sin δ| < c₂ * (ζ * q * w)

/-- Helper for lem:fixed-geometry. The two stages have common geometric
constants and the same Wolfe coefficients at each cycle boundary. -/
def CycleBounds (p : Reference) (d D c₁ c₂ β : ℝ) (z : Boundary) : Prop :=
  let ζ := Real.exp (-(z.1 ^ (1 + β)))
  StepBounds d D c₁ c₂ (p.evenMatrix z) (p.firstTurn z.2 * z.1) 1 ζ z.1 ∧
    StepBounds d D c₁ c₂ (p.oddMatrix β z) (p.secondTurn * z.1) ζ 1 z.1

/-- Helper for thm:concrete. The numerical bounds for the fixed reference. -/
def Margins (Z : Matrix (Fin 2) (Fin 2) ℝ) (δ ζ η b : ℝ) : Prop :=
  StepBounds 2 2 (1 / 4) (1 / 2) Z δ ζ η b

/-- Helper for thm:concrete. A positive scale restores the original
inequalities from the continuous expressions at the two reference states. -/
private theorem restoreMargins (x : State) {t : ℝ} (ht : 0 < t) (a ζ η : ℝ)
    (ha : 1 / 2 < a) (ha' : a < 2)
    (hd : 1 / 2 < radiusCoefficient a t (Normalized.slope x))
    (hd' : radiusCoefficient a t (Normalized.slope x) < 2)
    (hA : let q := Normalized.slope x
          let d := radiusCoefficient a t q
          (1 / 4 : ℝ) * (2 * ζ * q * a * Real.sinc (a * t) * radiusAtSlope a t q) <
            2 * d + t ^ 2 * d ^ 2)
    (hC : let q := Normalized.slope x
          η * |q * Real.cos (a * t) - a * Real.sinc (a * t)| <
            (1 / 2 : ℝ) * (ζ * q * radiusAtSlope a t q)) :
    Margins (rawMatrix x t) (a * t) ζ η t := by
  let q := Normalized.slope x
  let d := radiusCoefficient a t q
  have hw : radiusRatioOf (rawMatrix x t) (a * t) = radiusAtSlope a t q := by
    rw [DFP.Polar.radiusRatioOf_def, rawSlope, RadiusBounds.radiusAtSlope_def]
  have hsin : Real.sin (a * t) = a * t * Real.sinc (a * t) :=
    (RadiusBounds.mul_sinc_eq_sin _).symm
  have hsq : radiusAtSlope a t q ^ 2 - 1 = t ^ 2 * (2 * d + t ^ 2 * d ^ 2) := by
    rw [RadiusBounds.radiusAtSlope_eq_one_add_sq]
    unfold d
    ring
  simp only [Margins, StepBounds, hw, rawSlope]
  refine ⟨?_, mul_le_mul_of_nonneg_right ha'.le ht.le, ?_, ?_, ?_, ?_⟩
  · linarith only [mul_lt_mul_of_pos_right ha ht]
  · rw [RadiusBounds.radiusAtSlope_eq_one_add_sq]
    linarith only [mul_lt_mul_of_pos_left hd (sq_pos_of_pos ht)]
  · rw [RadiusBounds.radiusAtSlope_eq_one_add_sq]
    linarith only [mul_lt_mul_of_pos_left hd' (sq_pos_of_pos ht)]
  · rw [hsq, hsin]
    dsimp only [d, q]
    linarith only [mul_lt_mul_of_pos_left hA (sq_pos_of_pos ht)]
  · have he : t * Normalized.slope x * Real.cos (a * t) - Real.sin (a * t) =
        t * (q * Real.cos (a * t) - a * Real.sinc (a * t)) := by
      rw [hsin]
      unfold q
      ring
    rw [he, abs_mul, abs_of_pos ht]
    unfold q
    linarith only [mul_lt_mul_of_pos_left hC ht]

/-- Helper for thm:concrete. Both reference slopes lie strictly inside
the open region given by the canceled radial and Wolfe inequalities. -/
private theorem nearbyMargins {E : Type*} [TopologicalSpace E] {z : E}
    {X : E → State} {a τ ζ η : E → ℝ} (hX : ContinuousAt X z)
    (ha : ContinuousAt a z) (hτ : ContinuousAt τ z) (hζ : ContinuousAt ζ z)
    (hη : ContinuousAt η z) (hc : (X z).2.1 ≠ 0)
    (ha₀ : a z = 1) (hτ₀ : τ z = 0) (hζ₀ : ζ z = 1) (hη₀ : η z = 1)
    (hq₀ : Normalized.slope (X z) = 4 / 3 ∨ Normalized.slope (X z) = 5 / 3) :
    ∀ᶠ y in 𝓝 z, 0 < τ y →
      Margins (rawMatrix (X y) (τ y)) (a y * τ y) (ζ y) (η y) (τ y) := by
  let q := fun y ↦ Normalized.slope (X y)
  let d := fun y ↦ radiusCoefficient (a y) (τ y) (q y)
  let w := fun y ↦ radiusAtSlope (a y) (τ y) (q y)
  let s := fun y ↦ Real.sinc (a y * τ y)
  have hq : ContinuousAt q z := by
    simp only [q, Normalized.slope_def]
    exact hX.snd.snd.div hX.snd.fst hc
  have hs : ContinuousAt s z := Real.continuous_sinc.continuousAt.comp (ha.mul hτ)
  have hh := Real.continuous_sinc.continuousAt.comp ((ha.mul hτ).div_const 2)
  have hd : ContinuousAt d z := by
    simp only [d, RadiusBounds.radiusCoefficient_def]
    exact ((ha.mul hq).mul hs).sub (((ha.pow 2).div_const 2).mul (hh.pow 2))
  have hw : ContinuousAt w z := by
    simp only [w, RadiusBounds.radiusAtSlope_def]
    fun_prop
  have h₀ : 1 / 2 < a z ∧ a z < 2 ∧ 1 / 2 < d z ∧ d z < 2 ∧
      (1 / 4 : ℝ) * (2 * ζ z * q z * a z * s z * w z) < 2 * d z + τ z ^ 2 * d z ^ 2 ∧
      η z * |q z * Real.cos (a z * τ z) - a z * s z| < (1 / 2 : ℝ) * (ζ z * q z * w z) := by
    rcases hq₀ with h | h
    all_goals norm_num [d, w, q, s, h, ha₀, hτ₀, hζ₀, hη₀, RadiusBounds.radiusCoefficient_zero,
      RadiusBounds.radiusAtSlope_def]
  obtain ⟨ha₁, ha₂, hd₁, hd₂, hA, hC⟩ := h₀
  have hAc : ContinuousAt (fun y ↦ (1 / 4 : ℝ) * (2 * ζ y * q y * a y * s y * w y)) z := by
    fun_prop
  have hAr : ContinuousAt (fun y ↦ 2 * d y + τ y ^ 2 * d y ^ 2) z := by fun_prop
  have hCc : ContinuousAt (fun y ↦ η y * |q y * Real.cos (a y * τ y) - a y * s y|) z := by
    fun_prop
  have hCr : ContinuousAt (fun y ↦ (1 / 2 : ℝ) * (ζ y * q y * w y)) z := by fun_prop
  filter_upwards [ha.eventually (Ioi_mem_nhds ha₁), ha.eventually (Iio_mem_nhds ha₂),
    hd.eventually (Ioi_mem_nhds hd₁), hd.eventually (Iio_mem_nhds hd₂),
    hAc.eventually_lt hAr hA, hCc.eventually_lt hCr hC] with y hy hy' hm hm' hA' hC' ht
  exact restoreMargins _ ht _ _ _ hy hy' hm hm' hA' hC'

/-- Helper for thm:concrete. Both strict Wolfe margins apply at a
boundary of the prescribed recursion. -/
def CycleMargins (β : ℝ) (z : Boundary) : Prop :=
  let ζ := Real.exp (-(z.1 ^ (1 + β)))
  Margins (concrete.evenMatrix z) (concrete.firstTurn z.2 * z.1) 1 ζ z.1 ∧
    Margins (concrete.oddMatrix β z) (concrete.secondTurn * z.1) ζ 1 z.1

/-- Helper for thm:concrete. The actual odd state and the variable
first turn obey the strict inequalities at all sufficiently close boundaries. -/
theorem eventuallyMargins {β : ℝ} (hβ : 0 < β) :
    ∀ᶠ z in 𝓝 ((0, concrete.center) : Boundary), 0 < z.1 → CycleMargins β z := by
  let p := concrete
  let z₀ : Boundary := (0, p.center)
  have hc : 0 < p.center.1 := mul_pos p.gamma_pos (p.odd_pos.trans p.lt)
  have he : 0 < 1 + β := by positivity
  have ht : ContinuousAt (fun z : Boundary ↦ z.1 ^ (1 + β)) z₀ := by
    fun_prop (disch := positivity)
  have hzero : z₀.1 ^ (1 + β) = 0 := Real.zero_rpow he.ne'
  have hζ : ContinuousAt (fun z : Boundary ↦ Real.exp (-(z.1 ^ (1 + β)))) z₀ :=
    Real.continuous_exp.continuousAt.comp ht.neg
  have hζ₀ : Real.exp (-(z₀.1 ^ (1 + β))) = 1 := by rw [hzero, neg_zero, Real.exp_zero]
  have hX : ContinuousAt (fun z : Boundary ↦ (p.γ, z.2)) z₀ :=
    continuousAt_const.prodMk continuousAt_snd
  have ha : ContinuousAt (fun z : Boundary ↦ p.firstTurn z.2) z₀ := by
    simp only [firstTurn, Normalized.slope_def]
    fun_prop (disch := exact hc.ne')
  obtain ⟨hy, hy₀⟩ := p.oddOutputAtCenter hβ
  have hq : Normalized.slope (p.γ, z₀.2) = 4 / 3 := by
    norm_num [Normalized.slope_def, z₀, center, p, concrete]
  have hq' : Normalized.slope (p.oddOutput z₀.2 (inputs β z₀.1)) = 5 / 3 := by
    rw [hy₀, cycleState_apply]
    norm_num [Normalized.slope_def, p, concrete]
  have hc' : (p.oddOutput z₀.2 (inputs β z₀.1)).2.1 ≠ 0 := by
    rw [hy₀, cycleState_apply]
    exact (mul_pos p.gamma_pos p.odd_pos).ne'
  have h₁ := nearbyMargins hX ha continuousAt_fst (continuousAt_const (y := (1 : ℝ)))
    hζ hc.ne' concreteValues.1 rfl rfl hζ₀ (Or.inl hq)
  have h₂ := nearbyMargins hy (continuousAt_const (y := p.secondTurn)) continuousAt_fst
    hζ (continuousAt_const (y := (1 : ℝ))) hc' concreteValues.2.1 rfl hζ₀ rfl (Or.inr hq')
  filter_upwards [h₁, h₂] with z hz hz' ht'
  exact ⟨hz ht', hz' ht'⟩

/-- Helper for lem:fixed-geometry. The inverse clock orders positive scales. -/
private theorem clockOrder {β u v : ℝ} (hβ : 0 < β) (hu : 0 < u) (hv : 0 < v) :
    clock β v ≤ clock β u ↔ u ≤ v := by
  have he : 0 < 1 + β := by positivity
  rw [clock, clock, inv_le_inv₀ (Real.rpow_pos_of_pos hv _) (Real.rpow_pos_of_pos hu _),
    Real.rpow_le_rpow_iff hu.le hv.le he]

/-- Helper for lem:fixed-geometry. Multiplying the inverse clock by
a positive constant rescales the time variable by a fixed power. -/
private theorem clockScale {β a : ℝ} (hβ : 0 < β) (ha : 0 < a) (j : ℕ) :
    clock β ((a⁻¹) ^ (1 + β)⁻¹ * scale β 1 j) = a * (1 + j) := by
  have he : 0 < 1 + β := by positivity
  rw [clock, Real.mul_rpow (Real.rpow_nonneg (inv_nonneg.mpr ha.le) _)
    (scale_pos β Nat.one_pos j).le, Real.rpow_inv_rpow (inv_nonneg.mpr ha.le) he.ne',
    scale_rpow_one_add hβ, ← mul_inv, inv_inv, Nat.cast_add, Nat.cast_one]

/-- Helper for lem:fixed-geometry. A uniform clock increment controls
the decrease of the scale by its square on the unit interval. -/
theorem scaleDrop {β x y L : ℝ} (hβ : 0 < β) (hβ' : β < 1)
    (hx : 0 < x) (hx' : x ≤ 1) (hy : 0 < y) (hle : y ≤ x)
    (hd : clock β y - clock β x ≤ L) : x - y ≤ L * x ^ 2 := by
  have he : x / y ≤ (x / y) ^ (1 + β) := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
      ((one_le_div hy).mpr hle) (le_add_of_nonneg_right hβ.le : (1 : ℝ) ≤ 1 + β)
  have ht := Real.rpow_pos_of_pos hx (1 + β)
  have ht' := (amplitudeBounds hx hx' hβ hβ').2
  rw [Real.div_rpow hx.le hy.le] at he
  have h₁ : x / y - 1 ≤ L * x ^ (1 + β) := by
    have h := mul_le_mul_of_nonneg_right hd ht.le
    rw [clock, clock, sub_mul, inv_mul_cancel₀ ht.ne', inv_mul_eq_div] at h
    exact (sub_le_sub he le_rfl).trans h
  have hL : 0 ≤ L := (sub_nonneg.mpr ((clockOrder hβ hy hx).mpr hle)).trans hd
  have h₂ := mul_le_mul_of_nonneg_right (h₁.trans (mul_le_mul_of_nonneg_left ht' hL)) hy.le
  rw [sub_mul, div_mul_cancel₀ _ hy.ne', one_mul] at h₂
  rw [pow_two, ← mul_assoc]
  exact h₂.trans (mul_le_mul_of_nonneg_left hle (mul_nonneg hL hx.le))

/-- Helper for lem:fixed-geometry. A shifted summable power sequence
majorizes all squared scales with arbitrarily small total mass. -/
theorem smallWeightedSquares {β l D : ℝ} (hβ : 0 < β) (hβ' : β < 1) (hl : 0 < l)
    (hD : 0 < D) :
    ∃ ε > 0, ∀ τ₀ : ℝ, 0 < τ₀ → τ₀ < ε → ∀ s : ℕ → ℝ, (∀ j, 0 < s j) →
      (∀ j : ℕ, clock β τ₀ + j * l ≤ clock β (s j)) →
      Summable (fun j ↦ 2 * D * s j ^ 2) ∧ (∑' j, 2 * D * s j ^ 2) ≤ Real.log 2 := by
  let C := (l⁻¹) ^ (1 + β)⁻¹
  have hC : 0 < C := by
    unfold C
    positivity
  let f := fun j ↦ 2 * D * (C * scale β 1 j) ^ 2
  have hf : Summable f := by
    simpa only [f, mul_pow] using ((summable_scale_sq hβ hβ' 1).mul_left (C ^ 2)).mul_left (2 * D)
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  obtain ⟨n, hn⟩ := ((tendsto_sum_nat_add f).eventually (gt_mem_nhds hlog)).exists
  refine ⟨_, mul_pos hC (scale_pos β Nat.one_pos n), ?_⟩
  intro τ₀ hτ hsmall s hs hg
  have hbase := (clockOrder hβ hτ (mul_pos hC (scale_pos β Nat.one_pos n))).mpr hsmall.le
  rw [clockScale hβ hl] at hbase
  have hmaj (j : ℕ) : 2 * D * s j ^ 2 ≤ f (j + n) := by
    have hu : s j ≤ C * scale β 1 (j + n) := by
      apply (clockOrder hβ (hs j) (mul_pos hC (scale_pos β Nat.one_pos (j + n)))).mp
      rw [clockScale hβ hl, Nat.cast_add]
      linarith only [hbase, hg j]
    apply mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hs j).le hu 2)
    exact (mul_pos zero_lt_two hD).le
  have htail : Summable (fun j ↦ f (j + n)) := (summable_nat_add_iff n).mpr hf
  have hnn (j : ℕ) : 0 ≤ 2 * D * s j ^ 2 := by positivity
  have hsum := Summable.of_nonneg_of_le hnn hmaj htail
  exact ⟨hsum, (hsum.tsum_le_tsum hmaj htail).trans hn.le⟩

/-- Helper for lem:fixed-geometry. A shifted summable power sequence
majorizes all squared scales with arbitrarily small total mass. -/
theorem smallSquares {β l : ℝ} (hβ : 0 < β) (hβ' : β < 1) (hl : 0 < l) :
    ∃ ε > 0, ∀ τ₀ : ℝ, 0 < τ₀ → τ₀ < ε → ∀ s : ℕ → ℝ, (∀ j, 0 < s j) →
      (∀ j : ℕ, clock β τ₀ + j * l ≤ clock β (s j)) →
      Summable (fun j ↦ 4 * s j ^ 2) ∧ (∑' j, 4 * s j ^ 2) ≤ Real.log 2 := by
  have hD : (0 : ℝ) < 2 := zero_lt_two
  have hfour : (2 : ℝ) * 2 = 4 := by norm_num
  simpa only [hfour] using smallWeightedSquares hβ hβ' hl hD

/-- Helper for lem:fixed-geometry. Paired tail product of all the
remaining radial factors, starting in either phase. -/
def radii (w : ℕ → ℝ) :=
  Geometry.pairedRadius (fun j ↦ w (2 * j)) (fun j ↦ w (2 * j + 1))

/-- Helper for lem:fixed-geometry. The exact radial recurrence, monotonicity
and uniform bounds follow from the logarithmic series of paired factors. -/
theorem radialBoundsOfWeightedSquares {s w : ℕ → ℝ} {D : ℝ}
    (hs : Summable (fun j ↦ 2 * D * s j ^ 2))
    (hs' : (∑' j, 2 * D * s j ^ 2) ≤ Real.log 2) (hw : ∀ k, 1 < w k)
    (hb : ∀ k, w k - 1 ≤ D * s (k / 2) ^ 2) :
    (∀ k, radii w k = w k * radii w (k + 1)) ∧ StrictAnti (radii w) ∧
      (∀ k, 1 < radii w k) ∧ (∀ k, radii w k ≤ 2) ∧ Tendsto (radii w) atTop (𝓝 1) := by
  let u := fun j ↦ w (2 * j)
  let v := fun j ↦ w (2 * j + 1)
  have hu (j) : 1 < u j := hw _
  have hv (j) : 1 < v j := hw _
  have hup (j) := zero_lt_one.trans (hu j)
  have hvp (j) := zero_lt_one.trans (hv j)
  have hnn (j) : 0 ≤ Real.log (u j * v j) :=
    Real.log_nonneg ((hu j).trans (lt_mul_of_one_lt_right (hup j) (hv j))).le
  have hmaj (j) : Real.log (u j * v j) ≤ 2 * D * s j ^ 2 := by
    rw [Real.log_mul (hup j).ne' (hvp j).ne']
    have he : u j - 1 ≤ D * s j ^ 2 := by
      simpa only [Nat.mul_div_cancel_left _ Nat.zero_lt_two] using hb (2 * j)
    have hi : (2 * j + 1) / 2 = j := by omega
    have ho : v j - 1 ≤ D * s j ^ 2 := by simpa only [hi] using hb (2 * j + 1)
    linarith only [Real.log_le_sub_one_of_pos (hup j), Real.log_le_sub_one_of_pos (hvp j), he, ho]
  have hlog := Summable.of_nonneg_of_le hnn hmaj hs
  have hm := Geometry.pairedRadius_strictAnti hu hv hlog
  have hseq : DFP.twoStepSequence u v = w := by
    funext k
    rcases Nat.even_or_odd' k with ⟨j, rfl | rfl⟩
    · exact DFP.twoStepSequence_even u v j
    · exact DFP.twoStepSequence_odd u v j
  refine ⟨?_, hm, Geometry.pairedRadius_gt_one hu hv hlog, ?_,
    Geometry.pairedRadius_tendsto_one hu hv hlog⟩
  · intro k
    have hr := Geometry.pairedRadius_recurrence hup hvp hlog k
    rw [hseq] at hr
    exact hr
  · intro k
    apply (hm.antitone (Nat.zero_le k)).trans
    have h₀ := Geometry.pairedRadius_even u v 0
    rw [Nat.mul_zero, DFP.Polar.RadiusProducts.tailProduct_eq_exp
      (fun j ↦ mul_pos (hup j) (hvp j)) hlog, DFP.Polar.RadiusProducts.logTail_def] at h₀
    rw [h₀, ← Real.le_log_iff_exp_le zero_lt_two]
    simpa only [zero_add] using (hlog.tsum_le_tsum hmaj hs).trans hs'

/-- Helper for lem:fixed-geometry. The exact radial recurrence, monotonicity
and uniform bounds follow from the logarithmic series of paired factors. -/
theorem radialBounds {s w : ℕ → ℝ} (hs : Summable (fun j ↦ 4 * s j ^ 2))
    (hs' : (∑' j, 4 * s j ^ 2) ≤ Real.log 2) (hw : ∀ k, 1 < w k)
    (hb : ∀ k, w k - 1 ≤ 2 * s (k / 2) ^ 2) :
    (∀ k, radii w k = w k * radii w (k + 1)) ∧ StrictAnti (radii w) ∧
      (∀ k, 1 < radii w k) ∧ (∀ k, radii w k ≤ 2) ∧ Tendsto (radii w) atTop (𝓝 1) := by
  have hfour : (2 : ℝ) * 2 = 4 := by norm_num
  refine radialBoundsOfWeightedSquares ?_ ?_ hw hb
  · simpa only [hfour] using hs
  · simpa only [hfour] using hs'

end Reference

namespace Adaptive

open Reference
open DFP.Polar (radiusRatioOf)

variable (p : Reference)

/-- Helper for thm:main. The cycle scale is used at both steps
before the diagonal is reset. -/
def b (β τ : ℝ) (k : ℕ) := (p.orbit β τ (k / 2)).1

/-- Helper for thm:main. The raw matrix sequence at both phases. -/
def matrix (β τ : ℝ) := DFP.twoStepSequence
  (fun j ↦ p.evenMatrix (p.orbit β τ j))
  (fun j ↦ p.oddMatrix β (p.orbit β τ j))

/-- Helper for thm:main. Alternating radial gradient multipliers. -/
def multiplier (β τ : ℝ) := DFP.twoStepSequence (fun _ ↦ (1 : ℝ))
  (fun j ↦ Real.exp (-((p.orbit β τ j).1 ^ (1 + β))))

/-- Helper for thm:main. The actual angular increments of the recursion. -/
def turn (β τ : ℝ) := DFP.twoStepSequence
  (fun j ↦ p.firstTurn (p.orbit β τ j).2 * (p.orbit β τ j).1)
  (fun j ↦ p.secondTurn * (p.orbit β τ j).1)

/-- Helper for thm:main. Angle lifted to the real line. -/
def angle (β τ : ℝ) (k : ℕ) := ∑ i ∈ Finset.range k, turn p β τ i

/-- Helper for thm:main. Ratio of successive radii. -/
def factor (β τ : ℝ) (k : ℕ) := radiusRatioOf (matrix p β τ k) (turn p β τ k)

/-- Helper for thm:main. The prescribed radial sequence. -/
def radius (β τ : ℝ) := radii (factor p β τ)

/-- Helper for thm:main. The planar centers of the interpolation balls. -/
def point (β τ : ℝ) := Geometry.point (radius p β τ) (angle p β τ)

/-- Helper for thm:main. The gradient data at the centers. -/
def gradients (β τ : ℝ) (k : ℕ) := multiplier p β τ k • point p β τ k

/-- Helper for thm:main. Formula eq:objective with the support
radii from eq:fixed-support. -/
def objective (β τ σ : ℝ) :=
  DFP.Polar.InterpolationSum.objective (point p β τ) (fun k ↦ σ * b p β τ k)
    (fun k ↦ (multiplier p β τ k - 1) • point p β τ k)

/-- Helper for thm:main. The unreduced angle increments equal
the chosen turns at every physical index. -/
theorem angle_succ (β τ : ℝ) (k : ℕ) :
    angle p β τ (k + 1) = angle p β τ k + turn p β τ k := Finset.sum_range_succ _ _

/-- Helper for thm:main. A bound on the gradient perturbation
valid at every index. -/
theorem multiplierBounds (β τ : ℝ) (k : ℕ) (hb : 0 < b p β τ k) :
    0 < multiplier p β τ k ∧ |multiplier p β τ k - 1| ≤ b p β τ k ^ (1 + β) := by
  have ht := Real.rpow_pos_of_pos hb (1 + β)
  rcases Nat.even_or_odd' k with ⟨j, rfl | rfl⟩
  · simp only [multiplier, DFP.twoStepSequence_even, sub_self, abs_zero]
    exact ⟨zero_lt_one, ht.le⟩
  · have hi : (2 * j + 1) / 2 = j := by omega
    simp only [multiplier, DFP.twoStepSequence_odd, b, hi] at ht ⊢
    refine ⟨Real.exp_pos _, ?_⟩
    rw [abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht.le)))]
    linarith only [Real.add_one_le_exp (-((p.orbit β τ j).1 ^ (1 + β)))]

/-- Helper for thm:main. The two steps of each cycle give the
raw recursion, feasibility and strict Wolfe margins at every index. -/
theorem allSteps {p : Reference} {a₀ A₀ c₁ c₂ : ℝ} {β τ B l L : ℝ} (ht : p.Tube β τ B l L)
    (hf : ∀ j, p.FeasibleCycle β (p.orbit β τ j) ∧
      p.CycleBounds a₀ A₀ c₁ c₂ β (p.orbit β τ j)) (k : ℕ) :
    Feasible (matrix p β τ k) (turn p β τ k) (multiplier p β τ k) (multiplier p β τ (k + 1)) ∧
    StepBounds a₀ A₀ c₁ c₂ (matrix p β τ k) (turn p β τ k) (multiplier p β τ k) (multiplier p β τ (k + 1)) (b p β τ k) ∧
    matrix p β τ (k + 1) = DFP.Polar.matrixStep (matrix p β τ k) (turn p β τ k)
      (multiplier p β τ k) (multiplier p β τ (k + 1)) := by
  rcases Nat.even_or_odd' k with ⟨j, rfl | rfl⟩
  · have h := p.rawCycle β (p.orbit β τ j) (ht.pos j) (ht.pos (j + 1))
    simp only [matrix, turn, multiplier, b, DFP.twoStepSequence_even, DFP.twoStepSequence_odd,
      Nat.mul_div_cancel_left _ Nat.zero_lt_two]
    refine ⟨(hf j).1.1, (hf j).2.1, ?_⟩
    rw [h.2.1]
    exact h.2.2.1
  · have h := p.rawCycle β (p.orbit β τ j) (ht.pos j) (ht.pos (j + 1))
    have hi : (2 * j + 1) / 2 = j := by omega
    have hn : 2 * j + 1 + 1 = 2 * (j + 1) := by omega
    simp only [matrix, turn, multiplier, b, hi, hn, DFP.twoStepSequence_even, DFP.twoStepSequence_odd]
    exact ⟨(hf j).1.2, (hf j).2.2, h.2.2.2⟩

/-- Helper for thm:main. Hypotheses for the physical realization,
all evaluated along the single prescribed trajectory. -/
structure Data (a₀ A₀ c₁ c₂ β τ κ : ℝ) : Prop where
  /-- Helper for thm:main. Scales stay positive. -/
  positive : ∀ k, 0 < b p β τ k
  /-- Helper for thm:main. The initial scale bounds every scale. -/
  upper : ∀ k, b p β τ k ≤ τ
  /-- Helper for thm:main. Scales vanish. -/
  limit : Tendsto (b p β τ) atTop (𝓝 0)
  /-- Helper for thm:main. Feasibility of every step. -/
  feasible : ∀ k, Feasible (matrix p β τ k) (turn p β τ k) (multiplier p β τ k) (multiplier p β τ (k + 1))
  /-- Helper for thm:main. Strict radial and Wolfe estimates. -/
  margins : ∀ k, StepBounds a₀ A₀ c₁ c₂ (matrix p β τ k) (turn p β τ k) (multiplier p β τ k)
    (multiplier p β τ (k + 1)) (b p β τ k)
  /-- Helper for thm:main. Raw matrix evolution. -/
  step : ∀ k, matrix p β τ (k + 1) = DFP.Polar.matrixStep (matrix p β τ k) (turn p β τ k)
    (multiplier p β τ k) (multiplier p β τ (k + 1))
  /-- Helper for thm:main. Exact radius rule. -/
  balance : ∀ k, radius p β τ k = factor p β τ k * radius p β τ (k + 1)
  /-- Helper for thm:main. Every point lies outside the disk. -/
  outside : ∀ k, 1 < radius p β τ k
  /-- Helper for thm:main. Uniform upper bound on all radii. -/
  bounded : ∀ k, radius p β τ k ≤ 2
  /-- Helper for thm:main. Radii decrease to one. -/
  radialLimit : Tendsto (radius p β τ) atTop (𝓝 1)
  /-- Helper for thm:main. The cluster set is the unit circle. -/
  cluster : ∀ x, MapClusterPt x atTop (point p β τ) ↔ ‖x‖ = 1
  /-- Helper for thm:main. Uniform separation for the prescribed scales. -/
  separation : ∀ k m, k ≠ m → κ * max (b p β τ k) (b p β τ m) ≤ dist (point p β τ k) (point p β τ m)

/-- Helper for lem:fixed-geometry. The total angle diverges by comparison
with a divergent power sum, even when the initial scale is arbitrarily small. -/
private theorem winding {p : Reference} {a₀ β τ B l L : ℝ} (ha₀ : 0 < a₀) (hβ : 0 < β) (hτ : 0 < τ)
    (ht : p.Tube β τ B l L)
    (ha : ∀ k, b p β τ k / a₀ ≤ angle p β τ (k + 1) - angle p β τ k) :
    Tendsto (angle p β τ) atTop atTop := by
  let a := max (clock β τ) L
  have hp : 0 < clock β τ := inv_pos.mpr (Real.rpow_pos_of_pos hτ _)
  have hpos : 0 < a := hp.trans_le (le_max_left _ _)
  have hC : 0 < (a⁻¹) ^ (1 + β)⁻¹ := by positivity
  apply Geometry.angle_tendsto_atTop_of_increment_lower hβ Nat.one_pos (div_pos hC ha₀)
  intro k
  have hlow : (a⁻¹) ^ (1 + β)⁻¹ * scale β 1 (k / 2) ≤ b p β τ k := by
    apply (clockOrder hβ (mul_pos hC (scale_pos β Nat.one_pos _)) (ht.pos _)).mp
    rw [clockScale hβ hpos]
    have hm : (↑(k / 2) : ℝ) * L ≤ ↑(k / 2) * a :=
      mul_le_mul_of_nonneg_left (le_max_right _ _) (Nat.cast_nonneg _)
    apply (ht.growth (k / 2)).2.trans
    have hle : clock β τ ≤ a := le_max_left _ _
    linarith only [hle, hm]
  rw [div_mul_eq_mul_div]
  exact (div_le_div_of_nonneg_right hlow ha₀.le).trans (ha k)

/-- Helper for lem:fixed-geometry. A fixed constant controls the variation
of both copies of the scale, including the boundary between two cycles. -/
private theorem scaleVariation {p : Reference} {A₀ β τ B l L : ℝ}
    (hA₀ : 0 < A₀) (hβ : 0 < β) (hβ' : β < 1) (hτ : τ ≤ 1)
    (ht : p.Tube β τ B l L) (k : ℕ) :
    b p β τ k - b p β τ (k + 1) ≤ max A₀ L * b p β τ k ^ 2 := by
  have hA : 0 < max A₀ L := hA₀.trans_le (le_max_left _ _)
  rcases Nat.even_or_odd' k with ⟨j, rfl | rfl⟩
  · have hi : (2 * j + 1) / 2 = 2 * j / 2 := by omega
    simp only [b, hi, sub_self]
    positivity
  · have hi : (2 * j + 1) / 2 = j := by omega
    have hn : (2 * j + 1 + 1) / 2 = j + 1 := by omega
    rw [b, b, hi, hn]
    have hu : (p.orbit β τ j).1 ≤ τ := ht.decreasing.antitone (Nat.zero_le j)
    exact (scaleDrop hβ hβ' (ht.pos j) (hu.trans hτ) (ht.pos (j + 1))
      (ht.decreasing.antitone (Nat.le_succ j)) (ht.increment j)).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))

/-- Helper for lem:fixed-geometry. Uniform turn and radius bounds at the two
reference stages suffice for separation and a full unit circle of cluster points. -/
theorem geometry {p : Reference} {a₀ A₀ c₁ c₂ β : ℝ}
    (ha₀ : 0 < a₀) (hA₀ : 0 < A₀) (hβ : 0 < β) (hβ' : β < 1)
    (hbounds : ∀ᶠ z in 𝓝 ((0, p.center) : Boundary),
      0 < z.1 → p.CycleBounds a₀ A₀ c₁ c₂ β z) :
    ∃ κ > 0, ∃ ε > 0, ∀ τ : ℝ, 0 < τ → τ < ε → Data p a₀ A₀ c₁ c₂ β τ κ := by
  obtain ⟨B, _, l, hl, L, _, ε, hε, ho⟩ := p.uniformOrbit hβ hβ'
    ((p.eventuallyFeasible hβ).and hbounds)
  obtain ⟨δ, hδ, hs⟩ := smallWeightedSquares hβ hβ' hl hA₀
  let A := max A₀ L
  have hA : 0 < A := hA₀.trans_le (le_max_left _ _)
  have hh := one_div_pos.mpr ha₀
  have hk : 0 < min (2 / Real.pi * (1 / a₀)) ((1 / a₀) / (2 * A)) := by positivity
  have he : 0 < min ε (min δ 1) := by positivity
  refine ⟨_, hk, _, he, ?_⟩
  intro τ hτ hτ'
  obtain ⟨hε', hδ', hτ₁⟩ := (lt_min_iff.mp hτ').imp_right lt_min_iff.mp
  obtain ⟨ht, hf⟩ := ho τ hτ hε'
  have hstep := allSteps ht (fun j ↦ ⟨(hf j).1 (ht.pos j), (hf j).2 (ht.pos j)⟩)
  have hm (k) := (hstep k).2.1
  have hb (k) : 0 < b p β τ k := ht.pos _
  have hu (k) : b p β τ k ≤ τ := ht.decreasing.antitone (Nat.zero_le (k / 2))
  have hlim : Tendsto (b p β τ) atTop (𝓝 0) :=
    ht.limit.comp DFP.Polar.AngularGeometry.halfIndex_tendsto
  have hw (k) : 1 < factor p β τ k :=
    sub_pos.mp ((div_pos (sq_pos_of_pos (hb k)) ha₀).trans_le (hm k).2.2.1)
  obtain ⟨hsum, htotal⟩ := hs τ hτ hδ' _ ht.pos (fun j ↦ (ht.growth j).1)
  obtain ⟨hr, _, hr₁, hr₂, hr₀⟩ := radialBoundsOfWeightedSquares hsum htotal hw (fun k ↦ (hm k).2.2.2.1)
  have hlo (k) : b p β τ k / a₀ ≤ angle p β τ (k + 1) - angle p β τ k := by
    rw [angle_succ, add_sub_cancel_left]
    exact (hm k).1
  have hhi (k) : angle p β τ (k + 1) - angle p β τ k ≤ A * b p β τ k := by
    rw [angle_succ, add_sub_cancel_left]
    exact (hm k).2.1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hb k).le)
  have hθ (k) := (div_pos (hb k) ha₀).trans_le (hlo k)
  have hmono : StrictMono (angle p β τ) := strictMono_nat_of_lt_succ (fun k ↦ sub_pos.mp (hθ k))
  have htend : Tendsto (fun k ↦ angle p β τ (k + 1) - angle p β τ k) atTop (𝓝 0) := by
    apply squeeze_zero (fun k ↦ (hθ k).le) hhi
    simpa only [mul_zero] using hlim.const_mul A
  refine ⟨hb, hu, hlim, fun k ↦ (hstep k).1, hm, fun k ↦ (hstep k).2.2,
    hr, hr₁, hr₂, hr₀, ?_, ?_⟩
  · exact Geometry.point_cluster_iff (fun k ↦ (zero_lt_one.trans (hr₁ k)).le) hr₀ hmono
      (winding ha₀ hβ hτ ht hlo) htend
  · have hanti : Antitone (b p β τ) :=
      fun _ _ hij ↦ ht.decreasing.antitone (Nat.div_le_div_right hij)
    apply polarSeparation hh hA hh (fun k ↦ (hr₁ k).le) hb hanti
      (scaleVariation hA₀ hβ hβ' hτ₁.le ht) _ hhi
    · intro k
      have hl : b p β τ k ^ 2 / a₀ ≤ factor p β τ k - 1 := (hm k).2.2.1
      have h := mul_le_mul_of_nonneg_left (hr₁ (k + 1)).le (sub_nonneg.mpr (hw k).le)
      rw [hr k]
      rw [one_div, inv_mul_eq_div]
      linarith only [hl, h]
    · intro k
      rw [one_div, inv_mul_eq_div]
      exact hlo k

open DFP.Polar (rotationMatrix omegaOf)
open DFP.Polar.PhysicalRealization

/-- Helper for thm:main. The actual inverse Hessian approximation in
the original coordinates. -/
def inverseHessian (β τ : ℝ) (k : ℕ) :=
  rotationMatrix (angle p β τ k) * (matrix p β τ k)⁻¹ * (rotationMatrix (angle p β τ k)).transpose

/-- Helper for thm:main. The positive step length of Lemma 3(i). -/
def stepLength (β τ : ℝ) (k : ℕ) :=
  (matrix p β τ k).det * Real.sin (turn p β τ k) /
    (multiplier p β τ k * matrix p β τ k 0 1 * factor p β τ k)

variable {p : Reference} {a₀ A₀ c₁ c₂ β τ κ : ℝ}

/-- Helper for thm:main. The radial recurrence in the form used in
the polar search and secant equations. -/
theorem Data.radialStep (d : Data p a₀ A₀ c₁ c₂ β τ κ) (k : ℕ) :
    radius p β τ (k + 1) * radiusRatioOf (matrix p β τ k) (turn p β τ k) = radius p β τ k :=
  (mul_comm _ _).trans (d.balance k).symm

/-- Helper for thm:main. Every physical inverse matrix is positive definite. -/
theorem Data.positiveDefinite (d : Data p a₀ A₀ c₁ c₂ β τ κ) (k : ℕ) : (inverseHessian p β τ k).PosDef :=
  conjugate_posDef _ _ (rotation_orthogonal _) (d.feasible k).1.inv

/-- Helper for thm:main. The chord between the prescribed centers
is precisely the DFP step with the positive polar step length. -/
theorem Data.chord (d : Data p a₀ A₀ c₁ c₂ β τ κ) (k : ℕ) :
    0 < stepLength p β τ k ∧
    DFP.steps (stepLength p β τ) (DFP.directions (inverseHessian p β τ) (gradients p β τ)) k =
      point p β τ (k + 1) - point p β τ k := by
  obtain ⟨hZ, hC, ha, ha', hw, _⟩ := d.feasible k
  have hζ := (multiplierBounds p β τ k (d.positive k)).1
  have hsin := Real.sin_pos_of_pos_of_lt_pi ha ha'
  refine ⟨div_pos (mul_pos hZ.det_pos hsin) (mul_pos (mul_pos hζ hC) hw), ?_⟩
  have hs : WithLp.ofLp (point p β τ (k + 1) - point p β τ k) =
      (-stepLength p β τ k) • (inverseHessian p β τ k *ᵥ WithLp.ofLp (gradients p β τ k)) := by
    simp only [gradients, point, Geometry.point_def, angle_succ, stepLength, inverseHessian, factor]
    exact search_step _ _ _ _ _ _ (d.radialStep k) hZ.isHermitian hC.ne' hZ.det_pos.ne' hζ.ne' hw.ne'
  apply WithLp.ofLp_injective
  simpa only [DFP.steps_apply, DFP.directions_apply, WithLp.ofLp_smul,
    WithLp.ofLp_neg, WithLp.ofLp_toLp, neg_smul, smul_neg] using hs.symm

/-- Helper for thm:main. The secant product is positive and the
updated physical inverse is exactly the next rotated inverse matrix. -/
theorem Data.inverseStep (d : Data p a₀ A₀ c₁ c₂ β τ κ) (k : ℕ) :
    let s := WithLp.ofLp (point p β τ (k + 1) - point p β τ k)
    let y := WithLp.ofLp (gradients p β τ (k + 1) - gradients p β τ k)
    0 < s ⬝ᵥ y ∧ inverseHessian p β τ (k + 1) =
      Matrix.inverseDFPUpdate (inverseHessian p β τ k) s y := by
  obtain ⟨hZ, _, ha, ha', _, hσ⟩ := d.feasible k
  have hsin := Real.sin_pos_of_pos_of_lt_pi ha ha'
  have hr := zero_lt_one.trans (d.outside (k + 1))
  simp only [inverseHessian, d.step k, gradients, point, Geometry.point_def, angle_succ]
  exact ⟨secant_pairing_pos _ _ _ _ _ _ _ (d.radialStep k) hr hsin hσ,
    physicalInverseHessian_step _ _ _ _ _ _ _ (d.radialStep k) hZ hr hsin hσ⟩

/-- Helper for thm:main. Realization of the actual classical DFP orbit
for a function with the prescribed gradients. -/
theorem Data.isOrbit (d : Data p a₀ A₀ c₁ c₂ β τ κ) {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hg : ∀ k, HasGradientAt f (gradients p β τ k) (point p β τ k)) :
    DFP.IsOrbit f (stepLength p β τ) (point p β τ) (gradients p β τ) (inverseHessian p β τ) := by
  refine ⟨fun k ↦ (d.chord k).1, hg, ?_, ?_⟩
  · intro k
    rw [(d.chord k).2]
    abel
  · intro k
    rw [(d.chord k).2, DFP.gradientChanges_apply]
    exact (d.inverseStep k).2

/-- Helper for thm:main. Multiplying the strict scalar margins by
the squared next radius yields the actual decrease and curvature estimates. -/
private theorem slopeBounds {Z : Matrix (Fin 2) (Fin 2) ℝ} {θ δ ζ η r u t : ℝ}
    (hc₂ : 0 ≤ c₂) (hf : Feasible Z δ ζ η) (hm : StepBounds a₀ A₀ c₁ c₂ Z δ ζ η t)
    (hu : 0 < u) (hη : 0 < η) (hr : u * radiusRatioOf Z δ = r) :
    let s := u • polarUnit (θ + δ) - r • polarUnit θ
    (1 / 2 : ℝ) * u ^ 2 ≤ (1 / 2 : ℝ) * r ^ 2 +
      c₁ * inner ℝ (ζ • r • polarUnit θ) s ∧
    |inner ℝ (η • u • polarUnit (θ + δ)) s| ≤
      c₂ * |inner ℝ (ζ • r • polarUnit θ) s| := by
  have hsin := Real.sin_pos_of_pos_of_lt_pi hf.2.2.1 hf.2.2.2.1
  obtain ⟨hA, hC⟩ := hm.2.2.2.2
  dsimp only
  rw [DFP.Polar.WolfeRatios.radial_start_pairing _ _ _ _ _ _ hr,
    DFP.Polar.WolfeRatios.radial_end_pairing _ _ _ _ _ _ hr, ← hr]
  constructor
  · linarith only [mul_lt_mul_of_pos_left hA (sq_pos_of_pos hu)]
  · rw [abs_mul, abs_of_pos (mul_pos (mul_pos hη (sq_pos_of_pos hu)) hsin),
      abs_sub_comm, abs_neg]
    apply le_trans _ (mul_le_mul_of_nonneg_left (le_abs_self _) hc₂)
    linarith only [mul_lt_mul_of_pos_left hC (mul_pos (sq_pos_of_pos hu) hsin)]

/-- Helper for thm:main. The strict scalar margins give the actual
strong Wolfe inequalities for the same objective at every index. -/
theorem Data.strongWolfe (d : Data p a₀ A₀ c₁ c₂ β τ κ) {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hg : ∀ k, HasGradientAt f (gradients p β τ k) (point p β τ k))
    (hc₁ : 0 < c₁) (hc₁₂ : c₁ < c₂) (hc₂ : c₂ < 1)
    (hv : ∀ k, f (point p β τ k) = (1 / 2 : ℝ) * radius p β τ k ^ 2) (k : ℕ) :
    LineSearch.IsStrongWolfe c₁ c₂ f (point p β τ k) (point p β τ (k + 1) - point p β τ k) := by
  have hn : point p β τ k + (point p β τ (k + 1) - point p β τ k) = point p β τ (k + 1) := by abel
  have hgn : HasGradientAt f (gradients p β τ (k + 1))
      (point p β τ k + (point p β τ (k + 1) - point p β τ k)) := by
    rw [hn]
    exact hg _
  have h := slopeBounds (θ := angle p β τ k) (hc₁.trans hc₁₂).le (d.feasible k) (d.margins k)
    (zero_lt_one.trans (d.outside (k + 1))) (multiplierBounds p β τ _ (d.positive _)).1
    (d.radialStep k)
  apply LineSearch.IsStrongWolfe.ofHasGradientAt hc₁ hc₁₂ hc₂ (hg k) hgn
  · rw [hn, hv, hv]
    simp only [gradients, point, Geometry.point_def, angle_succ]
    exact h.1
  · simp only [gradients, point, Geometry.point_def, angle_succ]
    exact h.2

/-- Helper for lem:fixed-geometry. Consecutive positive radii have quotient
tending to one, and the gradient multiplier approaches one globally. -/
theorem Data.scalarLimits (d : Data p a₀ A₀ c₁ c₂ β τ κ) (hβ : 0 < β) :
    Tendsto (factor p β τ) atTop (𝓝 1) ∧ Tendsto (multiplier p β τ) atTop (𝓝 1) := by
  constructor
  · have ht := d.radialLimit.div ((tendsto_add_atTop_iff_nat 1).mpr d.radialLimit) one_ne_zero
    rw [div_one] at ht
    apply ht.congr'
    filter_upwards with k
    rw [Pi.div_apply, d.balance k, mul_div_cancel_right₀ _ (zero_lt_one.trans (d.outside _)).ne']
  · apply tendsto_iff_norm_sub_tendsto_zero.mpr
    simp only [Real.norm_eq_abs]
    exact squeeze_zero (fun _ ↦ abs_nonneg _)
      (fun k ↦ (multiplierBounds p β τ k (d.positive k)).2)
        (d.limit.rpow_const_nhds_zero (add_pos zero_lt_one hβ))

/-- Helper for thm:main. The actual gradient norms converge to one
because both the radii and the radial multipliers do. -/
theorem Data.gradientLimit (d : Data p a₀ A₀ c₁ c₂ β τ κ) (hβ : 0 < β) :
    Tendsto (fun k ↦ ‖gradients p β τ k‖) atTop (𝓝 1) := by
  have hz := (d.scalarLimits hβ).2
  have heq (k) : ‖gradients p β τ k‖ = multiplier p β τ k * radius p β τ k := by
    rw [gradients, norm_smul, Real.norm_eq_abs,
      abs_of_pos (multiplierBounds p β τ k (d.positive k)).1, point,
      Geometry.point_norm k (zero_lt_one.trans (d.outside k)).le]
  simpa only [heq, one_mul] using hz.mul d.radialLimit

/-- Helper for lem:fixed-realization. The adaptive orbit realizes its jets
and has a global Hölder bound with constants uniform in the initial scale.
Only the deviation from the identity depends on that scale. -/
theorem interpolationBounds {β : ℝ} (hβ : 0 < β) (hβ' : β < 1) :
    ∃ C ≥ 0, ∀ {p : Reference} {a A c₁ c₂ κ σ τ : ℝ},
      0 < σ → σ < κ / 4 → 0 < τ → Data p a A c₁ c₂ β τ κ →
      let f := objective p β τ σ
      let x := point p β τ
      ContDiff ℝ 2 f ∧
      (∀ k, f (x k) = 1 / 2 * radius p β τ k ^ 2 ∧ gradient f (x k) = gradients p β τ k ∧
        hessian f (x k) = 1) ∧
      (∀ y, ‖y‖ ≤ 1 → f y = 1 / 2 * ‖y‖ ^ 2) ∧
      (∀ y, ‖hessian f y - 1‖ ≤ C * (2 / σ) * τ ^ β) ∧
      (∀ y z, ‖hessian f y - hessian f z‖ ≤
        2 * C * (2 * σ ^ (-(1 + β))) * ‖y - z‖ ^ β) := by
  obtain ⟨C, hC, hreal⟩ := realizeSeparatedData hβ hβ'
  refine ⟨C, hC, ?_⟩
  intro p a A c₁ c₂ κ σ τ hσ hσκ hτ d
  have hcircle (φ) : MapClusterPt (polarUnit φ) atTop (point p β τ) :=
    (d.cluster _).mpr (DFP.Polar.PointGeometry.polarUnit_norm φ)
  exact hreal (radius p β τ) (angle p β τ) (b p β τ) (multiplier p β τ)
    κ σ τ hσ hσκ hτ d.positive d.upper d.limit (fun k ↦ (d.outside k).le)
    d.bounded d.radialLimit hcircle d.separation (fun k ↦ (multiplierBounds p β τ k (d.positive k)).2)

/-- Helper for thm:main. A Hessian within half a unit of the identity
has the stated spectral bounds and gives a strongly convex objective. -/
private theorem convexity {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : ContDiff ℝ 2 f) (hn : ∀ x, ‖hessian f x - 1‖ ≤ 1 / 2) :
    HasHessianBounds (1 / 2) (3 / 2) f ∧ StrongConvexOn Set.univ (1 / 2) f := by
  have h := Objective.hessianBounds_of_identity_norm hf hn
  norm_num at h
  have hl (x v : EuclideanSpace ℝ (Fin 2)) : (1 / 2 : ℝ) * ‖v‖ ^ 2 ≤
      inner ℝ (fderiv ℝ (gradient f) x v) v := by
    simpa only [hessian_def] using ((h.at x).quadraticForm v).1
  exact ⟨h, ContDiff.strongConvexOnOfHessianLowerBound f _ hf (half_pos zero_lt_one) hl⟩

/-- Helper for thm:main. The orbit and analytic conclusions for the explicit
objective and all the iterates, with an arbitrary exponent in the open unit interval. -/
def Conclusion (p : Reference) (c₁ c₂ β τ σ : ℝ) : Prop :=
  let f := objective p β τ σ
  let x := point p β τ
  let H := inverseHessian p β τ
  ContDiff ℝ 2 f ∧ StrongConvexOn Set.univ (1 / 2) f ∧ HasHessianBounds (1 / 2) (3 / 2) f ∧
  (∃ C ≥ 0, ∀ y z, ‖hessian f y - hessian f z‖ ≤ C * ‖y - z‖ ^ β) ∧
  (∀ y, ‖y‖ ≤ 1 → f y = (1 / 2 : ℝ) * ‖y‖ ^ 2) ∧
  (∀ k, f (x k) = (1 / 2 : ℝ) * radius p β τ k ^ 2 ∧ gradient f (x k) = gradients p β τ k ∧
    hessian f (x k) = 1) ∧
  (∀ k, (H k).PosDef) ∧ DFP.IsOrbit f (stepLength p β τ) x (gradients p β τ) H ∧
  (∀ k, LineSearch.IsStrongWolfe c₁ c₂ f (x k) (x (k + 1) - x k)) ∧
  Tendsto (fun k ↦ ‖gradient f (x k)‖) atTop (𝓝 1) ∧
  (∀ y, MapClusterPt y atTop x ↔ ‖y‖ = 1)

/-- Helper for thm:main. For every support width below the separation threshold,
a single cutoff objective realizes the orbit at any requested Hessian accuracy. -/
theorem realization {ε : ℝ} (hc₁ : 0 < c₁) (hc₁₂ : c₁ < c₂) (hc₂ : c₂ < 1)
    (hβ : 0 < β) (hβ' : β < 1) (hε : 0 < ε)
    (hgeo : ∃ κ > 0, ∃ δ > 0, ∀ τ : ℝ, 0 < τ → τ < δ → Data p a₀ A₀ c₁ c₂ β τ κ) :
    ∃ κ > 0, ∀ σ : ℝ, 0 < σ → σ < κ / 4 → ∃ t > 0,
      ∀ τ : ℝ, 0 < τ → τ < t → Data p a₀ A₀ c₁ c₂ β τ κ ∧
        (∀ y, ‖hessian (objective p β τ σ) y - 1‖ ≤ ε) ∧ Conclusion p c₁ c₂ β τ σ := by
  obtain ⟨κ, hκ, δ, hδ, hdata⟩ := hgeo
  obtain ⟨C, hC, hreal⟩ := interpolationBounds hβ hβ'
  refine ⟨κ, hκ, ?_⟩
  intro σ hσ hσκ
  have hc : ContinuousAt (fun t : ℝ ↦ C * (2 / σ) * t ^ β) 0 := by
    fun_prop (disch := positivity)
  have hc₀ : C * (2 / σ) * (0 : ℝ) ^ β < min ε (1 / 2) := by
    rw [Real.zero_rpow hβ.ne', mul_zero]
    exact lt_min hε (half_pos zero_lt_one)
  obtain ⟨t, ht₀, hsmall⟩ := Metric.eventually_nhds_iff.mp (hc.eventually (Iio_mem_nhds hc₀))
  refine ⟨min δ t, lt_min hδ ht₀, ?_⟩
  intro τ hτ ht
  have d := hdata τ hτ (lt_min_iff.mp ht).1
  have hball : dist τ 0 < t := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hτ]
    exact (lt_min_iff.mp ht).2
  have hsize : C * (2 / σ) * τ ^ β < min ε (1 / 2) := hsmall hball
  obtain ⟨hsmallε, hhalf⟩ := lt_min_iff.mp hsize
  obtain ⟨hf, hj, hdisk, hbound, hholder⟩ := hreal hσ hσκ hτ d
  obtain ⟨hh, hstrong⟩ := convexity hf (fun x ↦ (hbound x).trans hhalf.le)
  have htwo : (2 : WithTop ℕ∞) ≠ 0 := by norm_num
  have hg (k) : HasGradientAt (objective p β τ σ) (gradients p β τ k) (point p β τ k) := by
    have hgrad := (hf.differentiable htwo (point p β τ k)).hasGradientAt
    rwa [(hj k).2.1] at hgrad
  refine ⟨d, fun y ↦ (hbound y).trans hsmallε.le, hf, hstrong, hh, ⟨_, ?_, hholder⟩, hdisk, hj, d.positiveDefinite,
    d.isOrbit hg, d.strongWolfe hg hc₁ hc₁₂ hc₂ (fun k ↦ (hj k).1), ?_, d.cluster⟩
  · positivity
  · have heq (k) : gradient (objective p β τ σ) (point p β τ k) = gradients p β τ k := (hj k).2.1
    simpa only [heq] using d.gradientLimit hβ

end Adaptive

end DFPWolfe.AdaptivePolar
