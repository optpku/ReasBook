/-
Copyright (c) 2026 Zichen Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang
-/
module

public import DFPWolfe.AdaptivePolar.Polar.Cycles
import all DFPWolfe.Support.FixedPolar.SingleStepLimit
import all ReasLib.Optimization.DFP.Polar.General.Normalized
import all ReasLib.LinearAlgebra.Matrix.RealSymmetric2

/-!
# Section 2.2. Two explicit updates and their asymptotic expansions
-/

@[expose] public section
noncomputable section

open Filter
open scoped Matrix Topology ContDiff

namespace DFPWolfe.AdaptivePolar

open DFP.Polar.General
open DFPWolfe.Support.FixedPolar.SingleStepLimit

namespace WorkedCycle

open Asymptotics Reference
open scoped Asymptotics

/-- Helper for sec:worked-cycle. The size of the two independent perturbations,
the exponent of the gradient correction and the square of the turn. -/
def size (u : ℝ → ℝ) (s : ℝ) : ℝ := max |u s| (s ^ 2)

/-- Helper for sec:worked-cycle. Joint first-order expansion in `u s` and `s ^ 2`.
The quadratic error keeps the uncorrected case sharp when `u = 0`. -/
structure Expansion (u f : ℝ → ℝ) (a b c : ℝ) : Prop where
  /-- The gradient perturbation in sec:worked-cycle vanishes with the turn. -/
  small : Tendsto u (𝓝[>] 0) (𝓝 0)
  /-- The error in sec:worked-cycle is quadratic in the larger perturbation. -/
  remainder : (fun s ↦ f s - a - b * u s - c * s ^ 2) =O[𝓝[>] (0 : ℝ)]
    (fun s ↦ size u s ^ 2)

variable {u f g : ℝ → ℝ} {a b c d e k : ℝ}

/-- Helper for sec:worked-cycle. The turn tends to zero from the right. -/
private theorem turnLimit : Tendsto (fun s : ℝ ↦ s) (𝓝[>] 0) (𝓝 0) :=
  tendsto_id.mono_left nhdsWithin_le_nhds

/-- Helper for sec:worked-cycle. The perturbation size vanishes. -/
private theorem sizeLimit (hu : Tendsto u (𝓝[>] 0) (𝓝 0)) :
    Tendsto (size u) (𝓝[>] 0) (𝓝 0) := by
  unfold size
  simpa only [abs_zero, zero_pow (OfNat.ofNat_ne_zero 2), max_self] using
    hu.abs.max (turnLimit.pow 2)

/-- Helper for sec:worked-cycle. Both input variables are bounded by the size. -/
private theorem inputBounds (u : ℝ → ℝ) :
    u =O[𝓝[>] (0 : ℝ)] size u ∧ (fun s ↦ s ^ 2) =O[𝓝[>] (0 : ℝ)] size u := by
  constructor
  · apply isBigO_of_le
    intro s
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    exact (le_max_left _ _).trans (le_abs_self _)
  · apply isBigO_of_le
    intro s
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact (le_max_right _ _).trans (le_abs_self _)

/-- Helper for sec:worked-cycle. A bounded factor preserves an error estimate. -/
private theorem boundedProduct (hf : f =O[𝓝[>] (0 : ℝ)] g) {v : ℝ → ℝ}
    (hv : Tendsto v (𝓝[>] 0) (𝓝 a)) :
    (fun s ↦ f s * v s) =O[𝓝[>] (0 : ℝ)] g := by
  simpa only [mul_one] using hf.mul (hv.isBigO_one ℝ)

namespace Expansion

/-- Helper for sec:worked-cycle. Replacing expansion coefficients by equal values
preserves the same quadratic remainder. -/
private theorem coefficients (hf : Expansion u f a b c) (ha : a = d) (hb : b = e)
    (hc : c = k) : Expansion u f d e k := by
  rwa [← ha, ← hb, ← hc]

/-- Helper for sec:worked-cycle. Only values at sufficiently small positive turns
affect the expansion. -/
private theorem congr (hf : Expansion u f a b c) (he : f =ᶠ[𝓝[>] 0] g) :
    Expansion u g a b c := by
  refine ⟨hf.small, hf.remainder.congr' ?_ EventuallyEq.rfl⟩
  filter_upwards [he] with s hs
  rw [hs]

/-- Helper for sec:worked-cycle. The departure from the constant term is at most
linear in the perturbation size. -/
private theorem linear (hf : Expansion u f a b c) :
    (fun s ↦ f s - a) =O[𝓝[>] (0 : ℝ)] size u := by
  have hs := boundedProduct (isBigO_refl (size u) _) (sizeLimit hf.small)
  simp only [← sq] at hs
  obtain ⟨hu, ht⟩ := inputBounds u
  have hr := ((hf.remainder.trans hs).add (hu.const_mul_left b)).add (ht.const_mul_left c)
  refine hr.congr ?_ (fun _ ↦ rfl)
  intro s
  ring

/-- Helper for sec:worked-cycle. The constant coefficient is the right limit. -/
theorem limit (hf : Expansion u f a b c) : Tendsto f (𝓝[>] 0) (𝓝 a) := by
  simpa only [sub_add_cancel, zero_add] using
    (hf.linear.trans_tendsto (sizeLimit hf.small)).add_const a

/-- Helper for sec:worked-cycle. Constant data have no linear or quadratic error. -/
private theorem const (hu : Tendsto u (𝓝[>] 0) (𝓝 0)) (a : ℝ) :
    Expansion u (fun _ ↦ a) a 0 0 := by
  refine ⟨hu, ?_⟩
  simp only [sub_self, zero_mul]
  exact isBigO_zero _ _

/-- Helper for sec:worked-cycle. The squared turn is the second input coordinate. -/
private theorem turnSq (hu : Tendsto u (𝓝[>] 0) (𝓝 0)) :
    Expansion u (fun s ↦ s ^ 2) 0 0 1 := by
  refine ⟨hu, ?_⟩
  simp only [zero_mul, sub_zero, one_mul, sub_self]
  exact isBigO_zero _ _

/-- Helper for sec:worked-cycle. Addition preserves the two linear coefficients. -/
private theorem add (hf : Expansion u f a b c) (hg : Expansion u g d e k) :
    Expansion u (fun s ↦ f s + g s) (a + d) (b + e) (c + k) := by
  refine ⟨hf.small, (hf.remainder.add hg.remainder).congr ?_ (fun _ ↦ rfl)⟩
  intro s
  ring

/-- Helper for sec:worked-cycle. Differences preserve the quadratic error. -/
private theorem sub (hf : Expansion u f a b c) (hg : Expansion u g d e k) :
    Expansion u (fun s ↦ f s - g s) (a - d) (b - e) (c - k) := by
  refine ⟨hf.small, (hf.remainder.sub hg.remainder).congr ?_ (fun _ ↦ rfl)⟩
  intro s
  ring

/-- Helper for sec:worked-cycle. The product of the two departures from the
constant terms is absorbed by the quadratic remainder. -/
private theorem mul (hf : Expansion u f a b c) (hg : Expansion u g d e k) :
    Expansion u (fun s ↦ f s * g s) (a * d) (a * e + b * d) (a * k + c * d) := by
  have h := hf.linear.mul hg.linear
  simp only [← sq] at h
  refine ⟨hf.small, ((h.add (hg.remainder.const_mul_left a)).add
    (hf.remainder.const_mul_left d)).congr ?_ (fun _ ↦ rfl)⟩
  intro s
  ring

/-- Helper for sec:worked-cycle. Reciprocals at nonzero constant terms preserve
the quadratic remainder. -/
private theorem inv (hf : Expansion u f a b c) (ha : a ≠ 0) :
    Expansion u (fun s ↦ (f s)⁻¹) a⁻¹ (-b / a ^ 2) (-c / a ^ 2) := by
  have h := (boundedProduct (hf.linear.pow 2) (hf.limit.inv₀ ha)).sub hf.remainder
  refine ⟨hf.small, (h.const_mul_left (a ^ 2)⁻¹).congr' ?_ EventuallyEq.rfl⟩
  filter_upwards [hf.limit.eventually_ne ha] with s hs
  field_simp
  ring

/-- Helper for sec:worked-cycle. Square roots at positive constant terms have a
quadratic error, obtained by squaring their increments. -/
private theorem sqrt (hf : Expansion u f a b c) (ha : 0 < a) :
    Expansion u (fun s ↦ √(f s)) (√a) (b / (2 * √a)) (c / (2 * √a)) := by
  have h := ((Real.hasDerivAt_sqrt ha.ne').isBigO_sub.comp_tendsto hf.limit).trans hf.linear
  have he := hf.remainder.sub (h.pow 2)
  refine ⟨hf.small, (he.const_mul_left (2 * √a)⁻¹).congr' ?_ EventuallyEq.rfl⟩
  filter_upwards [hf.limit.eventually_const_lt ha] with s hs
  simp only [Function.comp_apply]
  have h₀ := Real.sqrt_pos.2 ha
  field_simp
  nlinarith only [Real.sq_sqrt ha.le, Real.sq_sqrt hs.le]

end Expansion

/-- Helper for sec:worked-cycle. The gradient multiplier has linear coefficient
`-1` in the correction and no pure squared-turn term. -/
private theorem gradientExpansion (hu : Tendsto u (𝓝[>] 0) (𝓝 0)) :
    Expansion u (fun s ↦ Real.exp (-u s)) 1 (-1) 0 := by
  refine ⟨hu, IsBigO.trans ?_ ((inputBounds u).1.pow 2)⟩
  apply IsBigO.of_bound'
  have h : Tendsto (fun s ↦ |-u s|) (𝓝[>] 0) (𝓝 0) := by
    simpa only [neg_zero, abs_zero] using hu.neg.abs
  filter_upwards [h.eventually_lt_const zero_lt_one] with s hs
  simpa only [Real.norm_eq_abs, zero_mul, sub_zero, neg_one_mul, neg_sq,
    abs_of_nonneg (sq_nonneg (u s))] using Real.abs_exp_sub_one_sub_id_le hs.le

/-- Helper for sec:worked-cycle. The first correction in the regularized sine
is `-s ^ 2 / 6` with fourth-order error. -/
private theorem sincExpansion (hu : Tendsto u (𝓝[>] 0) (𝓝 0)) :
    Expansion u Real.sinc 1 0 (-1 / 6) := by
  refine ⟨hu, IsBigO.trans ?_ ((inputBounds u).2.pow 2)⟩
  apply IsBigO.of_bound (1 / 100)
  filter_upwards [Ioc_mem_nhdsGT (zero_lt_one' ℝ)] with s hs
  have hp := hs.1
  have hx : |s| ≤ 1 := (abs_of_pos hp).trans_le hs.2
  have he : Real.sinc s - 1 - 0 * u s - -1 / 6 * s ^ 2 =
      (Real.sin s - (s - s ^ 3 / 6)) / s := by
    rw [Real.sinc_of_ne_zero hp.ne']
    field_simp
    ring
  rw [he, Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_of_pos hp,
    abs_of_nonneg (sq_nonneg (s ^ 2)), div_le_iff₀ hp]
  apply (Real.sin_bound hx).trans
  rw [abs_of_pos hp]
  apply le_of_eq
  ring

/-- Helper for sec:worked-cycle. The cosine contributes `-s ^ 2 / 2` with a
fourth-order remainder. -/
private theorem cosExpansion (hu : Tendsto u (𝓝[>] 0) (𝓝 0)) :
    Expansion u Real.cos 1 0 (-1 / 2) := by
  refine ⟨hu, IsBigO.trans ?_ ((inputBounds u).2.pow 2)⟩
  apply IsBigO.of_bound (5 / 96)
  filter_upwards [Ioc_mem_nhdsGT (zero_lt_one' ℝ)] with s hs
  have hx : |s| ≤ 1 := (abs_of_pos hs.1).trans_le hs.2
  have he : Real.cos s - 1 - 0 * u s - -1 / 2 * s ^ 2 =
      Real.cos s - (1 - s ^ 2 / 2) := by ring
  rw [he, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (s ^ 2))]
  apply (Real.cos_bound hx).trans
  rw [abs_of_pos hs.1]
  apply le_of_eq
  ring

/-- Helper for sec:worked-cycle. The regularized cotangent in both updates
has squared-turn coefficient `-1 / 3`. -/
private theorem cotExpansion (hu : Tendsto u (𝓝[>] 0) (𝓝 0)) :
    Expansion u (Normalized.cotFactor 1) 1 0 (-1 / 3) := by
  have h := (cosExpansion hu).mul ((sincExpansion hu).inv one_ne_zero)
  refine (h.coefficients ?_ ?_ ?_).congr ?_
  · norm_num
  · norm_num
  · norm_num
  · filter_upwards with s
    simp only [Normalized.cotFactor_def, Normalized.sinFactor_def, Normalized.stageAngle_def,
      one_mul, div_eq_mul_inv]

/-- Helper for eq:worked-z2-expansion. The first weight is the old quadratic
form evaluated on the covector of the secant projection. -/
private def weight (x : State) (h r : ℝ) : ℝ :=
  x.1 * (1 + h * r) * (1 + h * r) - 2 * x.2.1 * (1 + h * r) * r + x.2.2 * r * r

/-- Helper for eq:worked-z2-expansion. Scalar evaluation of the quadratic form
in the first rank-one term. -/
private theorem weight_eq (x : State) (h r : ℝ) :
    (![1 + h * r, -r] ᵥ* RealSymmetric2.matrix x.1 x.2.1 x.2.2) ⬝ᵥ ![1 + h * r, -r] =
      weight x h r := by
  simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two, RealSymmetric2.matrix_eq, weight]
  ring

/-- Helper for eq:worked-z2-expansion. The normalized rotation acts on both
rank-one vectors by this same regular map at a unit turn coefficient. -/
private theorem rotation_apply (s x y : ℝ) :
    Normalized.rotation 1 s *ᵥ ![x, y] =
    ![Real.cos s * x + s ^ 2 * Real.sinc s * y, Real.cos s * y - Real.sinc s * x] := by
  ext i
  fin_cases i
  all_goals simp [Normalized.rotation_def, Normalized.stageAngle_def,
    Normalized.sinFactor_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  ring

/-- Helper for eq:worked-z2-expansion. The two weighted squares and the mixed
product give the three independent entries on the common scale. -/
private def entries (B d U V W Y : ℝ) : State :=
  (B * (U * U) + d * (W * W), B * (U * V) + d * (W * Y),
    B * (V * V) + d * (Y * Y))

/-- Helper for eq:worked-z2-expansion. Entrywise form of either normalized DFP
update, with the secant denominator kept explicit. -/
private theorem stageEntries (x : State) (s ζ η h q σ : ℝ)
    (hh : h = Normalized.slope x)
    (hq : q = (η - ζ) * Normalized.cotFactor 1 s - ζ * s ^ 2 * h)
    (he : σ = η - h * q) (hs : σ ≠ 0) :
    Normalized.stage 1 s x ζ η =
      entries (weight x h (q * σ⁻¹)) σ⁻¹
        (Real.cos s + s ^ 2 * Real.sinc s * h) (Real.cos s * h - Real.sinc s)
        (Real.cos s * q + s ^ 2 * Real.sinc s * η) (Real.cos s * η - Real.sinc s * q) := by
  have hv : Normalized.stepV x = ![-h, 1] := by rw [hh, Normalized.stepV_def]
  have hw : Normalized.stepW 1 s x ζ η = ![q, η] := by
    rw [hq, hh, Normalized.stepW_def]
  have hσ : Normalized.stageSigma 1 s x ζ η = σ := by
    rw [Normalized.stageSigma_def, hw, hv, he]
    simp [dotProduct, Fin.sum_univ_two]
    ring
  have hne : Normalized.stageSigma 1 s x ζ η ≠ 0 := hσ.symm ▸ hs
  simp only [Normalized.stage_apply, scaledUpdate x 1 s ζ η hne, hσ, hw, ← hh,
    Matrix.cons_val_zero, weight_eq, rotation_apply, mul_one, entries, Matrix.add_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply, Matrix.cons_val_one]

/-- Helper for sec:worked-cycle. The three independent normalized entries share
the same error order. The coefficient matrices are in constant, gradient and
squared-turn order. -/
structure MatrixExpansion (u : ℝ → ℝ) (X : ℝ → State) (x y z : State) : Prop where
  /-- Radial entry in sec:worked-cycle. -/
  radial : Expansion u (fun s ↦ (X s).1) x.1 y.1 z.1
  /-- Off-diagonal entry in sec:worked-cycle. -/
  mixed : Expansion u (fun s ↦ (X s).2.1) x.2.1 y.2.1 z.2.1
  /-- Tangential entry in sec:worked-cycle. -/
  tangent : Expansion u (fun s ↦ (X s).2.2) x.2.2 y.2.2 z.2.2

variable {X Y : ℝ → State} {x y z : State}

/-- Helper for sec:worked-cycle. The same asymptotic formula holds for
pointwise equal stage matrices near the origin. -/
private theorem MatrixExpansion.congr (hX : MatrixExpansion u X x y z)
    (he : X =ᶠ[𝓝[>] 0] Y) : MatrixExpansion u Y x y z := by
  refine ⟨hX.radial.congr ?_, hX.mixed.congr ?_, hX.tangent.congr ?_⟩
  all_goals filter_upwards [he] with s hs
  all_goals rw [hs]

/-- Helper for sec:worked-cycle. Entrywise arithmetic determines the three
coefficient matrices. -/
private theorem MatrixExpansion.coefficients (hX : MatrixExpansion u X x y z)
    {x' y' z' : State} (hx : x = x') (hy : y = y') (hz : z = z') :
    MatrixExpansion u X x' y' z' := by
  rwa [← hx, ← hy, ← hz]

/-- Helper for eq:worked-z2-expansion. To first order only the radial and
mixed entries enter the variation of the old quadratic form. -/
private theorem weightExpansion {H r : ℝ → ℝ} {h i j m n : ℝ}
    (hX : MatrixExpansion u X x y z) (hH : Expansion u H h i j)
    (hr : Expansion u r 0 m n) :
    Expansion u (fun s ↦ weight (X s) (H s) (r s)) x.1
      (y.1 + 2 * (x.1 * h - x.2.1) * m) (z.1 + 2 * (x.1 * h - x.2.1) * n) := by
  have hv := (Expansion.const hr.small 1).add (hH.mul hr)
  have hA := (hX.radial.mul hv).mul hv
  have hC := (((Expansion.const hr.small 2).mul hX.mixed).mul hv).mul hr
  have hV := (hX.tangent.mul hr).mul hr
  refine ((hA.sub hC).add hV).coefficients ?_ ?_ ?_
  all_goals ring

/-- Helper for eq:worked-z2-expansion. Variations of a pair of weighted
rank-one matrices in the two perturbation variables. -/
private theorem entriesExpansion {B D U V W L : ℝ → ℝ} {h i j l m n : ℝ}
    (hB : Expansion u B a b c) (hD : Expansion u D 1 d e)
    (hU : Expansion u U 1 0 k) (hV : Expansion u V h i j)
    (hW : Expansion u W 0 l m) (hL : Expansion u L 1 n k) :
    MatrixExpansion u (fun s ↦ entries (B s) (D s) (U s) (V s) (W s) (L s))
      (a, a * h, a * h ^ 2 + 1)
      (b, b * h + a * i + l, b * h ^ 2 + 2 * a * h * i + d + 2 * n)
      (c + 2 * a * k, (c + a * k) * h + a * j + m,
        c * h ^ 2 + 2 * a * h * j + e + 2 * k) := by
  constructor
  · refine ((hB.mul (hU.mul hU)).add (hD.mul (hW.mul hW))).coefficients ?_ ?_ ?_
    all_goals ring
  · refine ((hB.mul (hU.mul hV)).add (hD.mul (hW.mul hL))).coefficients ?_ ?_ ?_
    all_goals ring
  · refine ((hB.mul (hV.mul hV)).add (hD.mul (hL.mul hL))).coefficients ?_ ?_ ?_
    all_goals ring

/-- Helper for eq:worked-z2-expansion. Both unit turns obey the same expansion.
Here `h` is the leading normalized slope and `α, β` are the incoming and outgoing
gradient coefficients. The secant denominator tends to one in either phase. -/
private theorem stageExpansion {ζ η : ℝ → ℝ} {h i j α β : ℝ}
    (hX : MatrixExpansion u X x y z)
    (hH : Expansion u (fun s ↦ Normalized.slope (X s)) h i j)
    (hζ : Expansion u ζ 1 α 0) (hη : Expansion u η 1 β 0) :
    let l := β - α
    let v := h - 1
    let k := h - 1 / 2
    let t := j - h / 2 + 1 / 6
    let b := y.1 + 2 * (x.1 * h - x.2.1) * l
    let c := z.1 + 2 * (x.1 * h - x.2.1) * (-h)
    Expansion u (fun s ↦ Normalized.stageSigma 1 s (X s) (ζ s) (η s))
      1 (β - h * l) (h ^ 2) ∧
    MatrixExpansion u (fun s ↦ Normalized.stage 1 s (X s) (ζ s) (η s))
      (x.1, x.1 * v, x.1 * v ^ 2 + 1)
      (b, b * v + x.1 * i + l, b * v ^ 2 + 2 * x.1 * v * i - (β - h * l) + 2 * α)
      (c + 2 * x.1 * k, (c + x.1 * k) * v + x.1 * t + (1 - h),
        c * v ^ 2 + 2 * x.1 * v * t - h ^ 2 + 2 * k) := by
  let H := fun s ↦ Normalized.slope (X s)
  let q := fun s ↦ (η s - ζ s) * Normalized.cotFactor 1 s - ζ s * s ^ 2 * H s
  let σ := fun s ↦ η s - H s * q s
  have hs := Expansion.turnSq hH.small
  have hq : Expansion u q 0 (β - α) (-h) := by
    refine (((hη.sub hζ).mul (cotExpansion hH.small)).sub
      ((hζ.mul hs).mul hH)).coefficients ?_ ?_ ?_
    all_goals ring
  have hσ : Expansion u σ 1 (β - h * (β - α)) (h ^ 2) := by
    refine (hη.sub (hH.mul hq)).coefficients ?_ ?_ ?_
    all_goals ring
  constructor
  · apply hσ.congr
    filter_upwards with s
    simp [Normalized.stageSigma_def, Normalized.stepV_def, Normalized.stepW_def,
      dotProduct, Fin.sum_univ_two, H, q, σ]
    ring
  have hd : Expansion u (fun s ↦ (σ s)⁻¹) 1 (-(β - h * (β - α))) (-(h ^ 2)) := by
    refine (hσ.inv one_ne_zero).coefficients ?_ ?_ ?_
    all_goals ring
  have hr : Expansion u (fun s ↦ q s * (σ s)⁻¹) 0 (β - α) (-h) := by
    refine (hq.mul hd).coefficients ?_ ?_ ?_
    all_goals ring
  have hB := weightExpansion hX hH hr
  have hC := cosExpansion hH.small
  have hS := sincExpansion hH.small
  have hU : Expansion u (fun s ↦ Real.cos s + s ^ 2 * Real.sinc s * H s)
      1 0 (h - 1 / 2) := by
    refine (hC.add ((hs.mul hS).mul hH)).coefficients ?_ ?_ ?_
    all_goals ring
  have hV : Expansion u (fun s ↦ Real.cos s * H s - Real.sinc s)
      (h - 1) i (j - h / 2 + 1 / 6) := by
    refine ((hC.mul hH).sub hS).coefficients ?_ ?_ ?_
    all_goals ring
  have hW : Expansion u (fun s ↦ Real.cos s * q s + s ^ 2 * Real.sinc s * η s)
      0 (β - α) (1 - h) := by
    refine ((hC.mul hq).add ((hs.mul hS).mul hη)).coefficients ?_ ?_ ?_
    all_goals ring
  have hL : Expansion u (fun s ↦ Real.cos s * η s - Real.sinc s * q s)
      1 α (h - 1 / 2) := by
    refine ((hC.mul hη).sub (hS.mul hq)).coefficients ?_ ?_ ?_
    all_goals ring
  have hE := entriesExpansion hB hd hU hV hW hL
  simp only [← sub_eq_add_neg] at hE
  apply hE.congr
  filter_upwards [hσ.limit.eventually_ne one_ne_zero] with s hne
  exact (stageEntries (X s) s (ζ s) (η s) (H s) (q s) (σ s) rfl rfl rfl hne).symm

/-- eq:worked-z1-expansion. The first secant pairing
and all three entries of `Sₛ Z₁ Sₛ`, with their joint quadratic error. -/
theorem firstUpdate (hu : Tendsto u (𝓝[>] 0) (𝓝 0)) :
    Expansion u (fun s ↦ Normalized.stageSigma 1 s (concrete.γ, concrete.center)
      1 (Real.exp (-u s))) 1 (1 / 3) (16 / 9) ∧
    MatrixExpansion u (fun s ↦ concrete.oddOutput concrete.center (s, u s))
      (9 / 4, 3 / 4, 5 / 4) (-3, -2, -2 / 3) (-1 / 4, -13 / 6, -47 / 36) := by
  have hx : (concrete.γ, concrete.center) = ((9 / 4, 3 / 2, 2) : State) := by
    norm_num [center, concrete]
  have hX : MatrixExpansion u (fun _ ↦ (concrete.γ, concrete.center))
      (9 / 4, 3 / 2, 2) (0, 0, 0) (0, 0, 0) := by
    rw [hx]
    exact ⟨Expansion.const hu _, Expansion.const hu _, Expansion.const hu _⟩
  have hh : Expansion u (fun _ ↦ Normalized.slope (concrete.γ, concrete.center))
      (4 / 3) 0 0 := by
    have he : Normalized.slope (concrete.γ, concrete.center) = 4 / 3 := by
      rw [hx, Normalized.slope_def]
      norm_num
    rw [he]
    exact Expansion.const hu _
  obtain ⟨hσ, hY⟩ := stageExpansion hX hh (Expansion.const hu 1) (gradientExpansion hu)
  simp only [oddOutput, concreteValues.1]
  refine ⟨hσ.coefficients rfl ?_ ?_, hY.coefficients ?_ ?_ ?_⟩
  all_goals norm_num

/-- Helper for eq:worked-z2-expansion. The slope used in the second update
is `h₁ / s`, with both the gradient and the geometric correction retained. -/
theorem secondSlope (hu : Tendsto u (𝓝[>] 0) (𝓝 0)) :
    Expansion u (fun s ↦ Normalized.slope (concrete.oddOutput concrete.center (s, u s)))
      (5 / 3) (32 / 9) (83 / 27) := by
  have hY := (firstUpdate hu).2
  have hc : (3 / 4 : ℝ) ≠ 0 := by norm_num
  have h := hY.tangent.mul (hY.mixed.inv hc)
  refine (h.coefficients ?_ ?_ ?_).congr ?_
  · norm_num
  · norm_num
  · norm_num
  · filter_upwards with s
    rw [Normalized.slope_def, div_eq_mul_inv]

/-- eq:worked-z2-expansion. The second secant pairing and the entries of
`Sₛ Z₂ Sₛ`, still on the original scale. The radial coefficient changes
from `-3` to `3`, giving a contribution of `6` in the second update. -/
theorem secondUpdate (hu : Tendsto u (𝓝[>] 0) (𝓝 0)) :
    Expansion u (fun s ↦ Normalized.stageSigma 1 s
      (concrete.oddOutput concrete.center (s, u s)) (Real.exp (-u s)) 1)
      1 (-5 / 3) (25 / 9) ∧
    MatrixExpansion u (fun s ↦ concrete.output concrete.center (s, u s))
      (9 / 4, 3 / 2, 2) (3, 11, 35 / 3) (-5, -1 / 3, 20 / 9) := by
  obtain ⟨hσ, hW⟩ := stageExpansion (firstUpdate hu).2 (secondSlope hu)
    (gradientExpansion hu) (Expansion.const hu 1)
  simp only [output, concreteValues.2.1]
  refine ⟨hσ.coefficients rfl ?_ ?_, hW.coefficients ?_ ?_ ?_⟩
  all_goals norm_num

/-- Helper for eq:worked-rescale. The normalized radial entry after both
updates determines the exact first variation of the scale ratio. -/
theorem scaleRatioExpansion (hu : Tendsto u (𝓝[>] 0) (𝓝 0)) :
    Expansion u (fun s ↦ concrete.scaleRatio concrete.center (s, u s))
      1 (-2 / 3) (10 / 9) := by
  have hW := (secondUpdate hu).2.radial
  have hA : Expansion u (fun s ↦ (concrete.output concrete.center (s, u s)).1 / concrete.γ)
      1 (4 / 3) (-20 / 9) := by
    have h := hW.mul ((Expansion.const hu concrete.γ).inv concrete.gamma_pos.ne')
    refine (h.coefficients ?_ ?_ ?_).congr ?_
    · norm_num [concrete]
    · norm_num [concrete]
    · norm_num [concrete]
    · filter_upwards with s
      rw [div_eq_mul_inv]
  have hs := hA.sqrt zero_lt_one
  rw [Real.sqrt_one] at hs
  refine (hs.inv one_ne_zero).coefficients ?_ ?_ ?_
  all_goals norm_num

/-- Helper for eq:worked-rescale. The gradient exponent used in the numerical
example is exactly the product of the turn and its square root. -/
private theorem correction_eq {s : ℝ} (hs : 0 < s) :
    s ^ (3 / 2 : ℝ) = s * √s := by
  have he : (3 / 2 : ℝ) = 1 + 1 / 2 := by norm_num
  rw [he, Real.rpow_add hs, Real.rpow_one, Real.sqrt_eq_rpow]

/-- Helper for eq:worked-rescale. The corrected exponent tends to zero. -/
private theorem correctionLimit :
    Tendsto (fun s : ℝ ↦ s ^ (3 / 2 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
  have hp : (0 : ℝ) < 3 / 2 := by norm_num
  simpa only [Real.zero_rpow hp.ne'] using turnLimit.rpow_const (.inr hp.le)

/-- Helper for eq:worked-rescale. For a small positive turn the corrected
gradient exponent dominates the squared turn. -/
private theorem correctedSize {s : ℝ} (hs : s ∈ Set.Ioc (0 : ℝ) 1) :
    size (fun x ↦ x ^ (3 / 2 : ℝ)) s = s ^ (3 / 2 : ℝ) := by
  have he : (3 / 2 : ℝ) ≤ 2 := by norm_num
  rw [size, abs_of_pos (Real.rpow_pos_of_pos hs.1 _), max_eq_left]
  rw [← Real.rpow_two]
  exact Real.rpow_le_rpow_of_exponent_ge hs.1 hs.2 he

/-- Helper for sec:worked-cycle. With the prescribed gradient correction
the error in each normalized entry is cubic. -/
theorem Expansion.corrected (hf : Expansion (fun s ↦ s ^ (3 / 2 : ℝ)) f a b c) :
    (fun s ↦ f s - a - b * s ^ (3 / 2 : ℝ) - c * s ^ 2) =O[𝓝[>] (0 : ℝ)]
      (fun s ↦ s ^ 3) := by
  refine hf.remainder.congr' EventuallyEq.rfl ?_
  filter_upwards [Ioc_mem_nhdsGT (zero_lt_one' ℝ)] with s hs
  rw [correctedSize hs, correction_eq hs.1, mul_pow, Real.sq_sqrt hs.1.le]
  ring

/-- Helper for sec:worked-cycle. Without the gradient correction the error
in each normalized entry has order four. -/
theorem Expansion.uncorrected (hf : Expansion (fun _ ↦ 0) f a b c) :
    (fun s ↦ f s - a - c * s ^ 2) =O[𝓝[>] (0 : ℝ)] (fun s ↦ s ^ 4) := by
  refine hf.remainder.congr ?_ ?_
  · intro s
    rw [mul_zero, sub_zero]
  · intro s
    rw [size, abs_zero, max_eq_right (sq_nonneg s)]
    ring

/-- Helper for eq:worked-rescale. Dividing a quadratic remainder by the
positive expansion variable gives a linear remainder. -/
private theorem cancelOrder {r v : ℝ → ℝ}
    (hr : r =O[𝓝[>] (0 : ℝ)] (fun s ↦ v s ^ 2))
    (hv : ∀ᶠ s in 𝓝[>] 0, 0 < v s) :
    (fun s ↦ r s / v s) =O[𝓝[>] (0 : ℝ)] v := by
  obtain ⟨C, hc⟩ := hr.bound
  apply IsBigO.of_bound C
  filter_upwards [hv, hc] with s hs h
  rw [norm_div, div_le_iff₀ (norm_pos_iff.mpr hs.ne'), mul_assoc, ← sq, ← norm_pow]
  exact h

/-- Helper for eq:worked-rescale. Dividing by the gradient exponent yields
the square-root correction with an error of order `s ^ (3 / 2 : ℝ)`. -/
private theorem Expansion.normalized
    (hf : Expansion (fun s ↦ s ^ (3 / 2 : ℝ)) f a b c) :
    (fun s ↦ (f s - a) / s ^ (3 / 2 : ℝ) - b - c * √s) =O[𝓝[>] (0 : ℝ)]
      (fun s ↦ s ^ (3 / 2 : ℝ)) := by
  have hp : ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < s ^ (3 / 2 : ℝ) := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact Real.rpow_pos_of_pos hs _
  have he : (fun s ↦ size (fun x ↦ x ^ (3 / 2 : ℝ)) s ^ 2) =ᶠ[𝓝[>] 0]
      (fun s ↦ (s ^ (3 / 2 : ℝ)) ^ 2) := by
    filter_upwards [Ioc_mem_nhdsGT (zero_lt_one' ℝ)] with s hs
    rw [correctedSize hs]
  refine (cancelOrder (hf.remainder.congr' EventuallyEq.rfl he) hp).congr'
    ?_ EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin] with s hs
  have h : 0 < s := hs
  rw [correction_eq h]
  have hh := Real.sqrt_pos.mpr h
  field_simp
  rw [Real.sq_sqrt h.le]
  ring

/-- eq:worked-rescale. The actual first scale ratio has the two terms
`-2/3` and `10/9` with a cubic remainder. -/
theorem correctedScaleRatio :
    Expansion (fun s ↦ s ^ (3 / 2 : ℝ))
      (fun s ↦ (concrete.orbit (1 / 2) s 1).1 / s) 1 (-2 / 3) (10 / 9) := by
  apply (scaleRatioExpansion correctionLimit).congr
  filter_upwards [self_mem_nhdsWithin] with s hs
  have h : 0 < (concrete.orbit (1 / 2) s 0).1 := hs
  have he : (1 + 1 / 2 : ℝ) = 3 / 2 := by norm_num
  simpa only [orbit, inputs, he] using (concrete.scaleRatio_eq 0 h).symm

/-- Helper for eq:worked-rescale. Suppressing the correction preserves the
positive geometric term and leaves an error of order four. -/
theorem uncorrectedScaleRatio :
    (fun s ↦ concrete.scaleRatio concrete.center (s, 0) - 1 - 10 / 9 * s ^ 2)
      =O[𝓝[>] (0 : ℝ)] (fun s ↦ s ^ 4) :=
  (scaleRatioExpansion tendsto_const_nhds).uncorrected

/-- Helper for eq:worked-rescale. The scale drop relative to the corrected
amplitude tends to `2 / 3`. -/
theorem correctedVariation :
    Tendsto (fun s ↦ ((concrete.orbit (1 / 2) s 1).1 / s - 1) / s ^ (3 / 2 : ℝ))
      (𝓝[>] 0) (𝓝 (-2 / 3)) := by
  have h := correctedScaleRatio.normalized.trans_tendsto correctionLimit
  have hs := turnLimit.sqrt.const_mul (10 / 9)
  have ht := (h.add hs).add_const (-2 / 3)
  rw [Real.sqrt_zero, mul_zero, zero_add, zero_add] at ht
  apply ht.congr'
  filter_upwards with s
  ring

/-- Helper for eq:worked-rescale. The uncorrected scale increase relative to
the squared turn tends to `10 / 9`. -/
theorem uncorrectedVariation :
    Tendsto (fun s ↦ (concrete.scaleRatio concrete.center (s, 0) - 1) / s ^ 2)
      (𝓝[>] 0) (𝓝 (10 / 9)) := by
  have hp : ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < s ^ 2 := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact pow_pos hs _
  have he (s : ℝ) : s ^ 4 = (s ^ 2) ^ 2 := by ring
  have h := cancelOrder (uncorrectedScaleRatio.congr (fun _ ↦ rfl) he) hp
  have hs : Tendsto (fun s : ℝ ↦ s ^ 2) (𝓝[>] 0) (𝓝 0) := by
    simpa only [zero_pow (OfNat.ofNat_ne_zero 2)] using turnLimit.pow 2
  have ht := (h.trans_tendsto hs).add_const (10 / 9)
  rw [zero_add] at ht
  refine ht.congr' ?_
  filter_upwards [hp] with s hs'
  rw [sub_div, mul_div_cancel_right₀ _ hs'.ne', sub_add_cancel]

/-- Helper for eq:worked-rescale. With the same initial matrix and both
turns fixed, the corrected scale decreases while the uncorrected one increases.
In both cases the scale remains positive. -/
theorem oppositeScaleChanges :
    ∀ᶠ s : ℝ in 𝓝[>] 0,
      0 < (concrete.orbit (1 / 2) s 1).1 ∧ (concrete.orbit (1 / 2) s 1).1 < s ∧
      s < s * concrete.scaleRatio concrete.center (s, 0) := by
  have hc : (-2 / 3 : ℝ) < 0 := by norm_num
  have hu : (0 : ℝ) < 10 / 9 := by norm_num
  filter_upwards [self_mem_nhdsWithin, correctedScaleRatio.limit.eventually_const_lt zero_lt_one,
    correctedVariation.eventually_lt_const hc,
    uncorrectedVariation.eventually_const_lt hu] with s hs hpos hd hi
  have hp : 0 < s := hs
  have h₁ := (div_lt_iff₀ (Real.rpow_pos_of_pos hp (3 / 2))).mp hd
  have h₂ := (lt_div_iff₀ (pow_pos hp 2)).mp hi
  rw [zero_mul, sub_neg] at h₁
  rw [zero_mul, sub_pos] at h₂
  rw [div_lt_iff₀ hp, one_mul] at h₁
  rw [lt_div_iff₀ hp, zero_mul] at hpos
  exact ⟨hpos, h₁, lt_mul_of_one_lt_right hp h₂⟩

/-- Helper for eq:worked-rescale. The first increment of the inverse amplitude
is `1 - 5 / 3 * √s` up to an error of order `s ^ (3 / 2 : ℝ)`. -/
theorem firstClockIncrement :
    (fun s ↦ clock (1 / 2) (concrete.orbit (1 / 2) s 1).1 - clock (1 / 2) s -
      1 - (-5 / 3) * √s) =O[𝓝[>] (0 : ℝ)] (fun s ↦ s ^ (3 / 2 : ℝ)) := by
  let r := fun s ↦ (concrete.orbit (1 / 2) s 1).1 / s
  have hr : Expansion (fun s ↦ s ^ (3 / 2 : ℝ)) r 1 (-2 / 3) (10 / 9) :=
    correctedScaleRatio
  have hs := hr.sqrt zero_lt_one
  rw [Real.sqrt_one] at hs
  have ht : Expansion (fun s ↦ s ^ (3 / 2 : ℝ)) (fun s ↦ (r s * √(r s))⁻¹)
      1 1 (-5 / 3) := by
    refine ((hr.mul hs).inv (mul_ne_zero one_ne_zero one_ne_zero)).coefficients ?_ ?_ ?_
    all_goals norm_num
  refine ht.normalized.congr' ?_ EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin, oppositeScaleChanges] with s hs' ho
  have hp : 0 < s := hs'
  have hv : 0 < r s := div_pos ho.1 hp
  have he : (1 + 1 / 2 : ℝ) = 3 / 2 := by norm_num
  have hx : (concrete.orbit (1 / 2) s 1).1 = r s * s := (div_mul_cancel₀ _ hp.ne').symm
  rw [← correction_eq hv, clock, clock, he, hx, Real.mul_rpow hv.le hp.le]
  field_simp

/-- Helper for eq:worked-next-cycle in sec:worked-cycle. Rescaling after two updates restores the
leading diagonal exactly. The free entries have amplitude coefficients `10`
and `35 / 3`, and squared-turn coefficients `4 / 3` and `20 / 9`. -/
theorem nextBoundary :
    MatrixExpansion (fun s ↦ s ^ (3 / 2 : ℝ))
      (fun s ↦ (concrete.γ, (concrete.orbit (1 / 2) s 1).2))
      (9 / 4, 3 / 2, 2) (0, 10, 35 / 3) (0, 4 / 3, 20 / 9) := by
  have hW := (secondUpdate correctionLimit).2
  have hr := scaleRatioExpansion correctionLimit
  have he : (1 + 1 / 2 : ℝ) = 3 / 2 := by norm_num
  constructor
  · exact Expansion.const correctionLimit (9 / 4)
  · have h := hW.mixed.mul hr
    refine (h.coefficients ?_ ?_ ?_).congr ?_
    · norm_num
    · norm_num
    · norm_num
    · filter_upwards with s
      simp only [orbit, advance, inputs, rescaled, scaleRatio, he, ← div_eq_mul_inv]
  · apply hW.tangent.congr
    filter_upwards with s
    simp only [orbit, advance, inputs, rescaled, he]

/-- Helper for sec:worked-cycle. The next normalized first turn incorporates
the mixed and tangential perturbations. The returning turn is unchanged. -/
theorem nextTurns :
    Expansion (fun s ↦ s ^ (3 / 2 : ℝ))
      (fun s ↦ concrete.firstTurn (concrete.orbit (1 / 2) s 1).2)
      1 (-10 / 9) (8 / 27) ∧ concrete.secondTurn = 1 := by
  have hc : (3 / 2 : ℝ) ≠ 0 := by norm_num
  have h := (nextBoundary.tangent.mul (nextBoundary.mixed.inv hc)).sub
    (Expansion.const correctionLimit concrete.o)
  refine ⟨(h.coefficients ?_ ?_ ?_).congr ?_, concreteValues.2.1⟩
  · norm_num [concrete]
  · norm_num
  · norm_num
  · filter_upwards with s
    simp only [firstTurn, Normalized.slope_def, ← div_eq_mul_inv]

/-- Helper for sec:worked-cycle. The radial, mixed and tangential entries of
a raw polar matrix have respective errors of orders one, two and three. -/
structure PolarExpansion (Z : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (x y z : State) : Prop where
  /-- The radial expansion in sec:worked-cycle contains a pole of order two. -/
  radial : (fun s ↦ Z s 0 0 - x.1 / s ^ 2 - y.1 / √s - z.1) =O[𝓝[>] (0 : ℝ)]
    (fun s ↦ s)
  /-- The mixed expansion in sec:worked-cycle contains a simple pole. -/
  mixed : (fun s ↦ Z s 0 1 - x.2.1 / s - y.2.1 * √s - z.2.1 * s) =O[𝓝[>] (0 : ℝ)]
    (fun s ↦ s ^ 2)
  /-- The tangential expansion in sec:worked-cycle is regular at zero. -/
  tangent : (fun s ↦ Z s 1 1 - x.2.2 - y.2.2 * s ^ (3 / 2 : ℝ) - z.2.2 * s ^ 2)
    =O[𝓝[>] (0 : ℝ)] (fun s ↦ s ^ 3)

/-- Helper for sec:worked-cycle. Undoing the common scale transforms the
normalized cubic error into the three raw entry estimates. -/
private theorem rawExpansion {Z : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    (hX : MatrixExpansion (fun s ↦ s ^ (3 / 2 : ℝ)) X x y z)
    (he : ∀ᶠ s in 𝓝[>] 0, Z s = rawMatrix (X s) s) :
    PolarExpansion Z x y z := by
  have hr (s : ℝ) (hs : Z s = rawMatrix (X s) s) :
      Z s 0 0 = (X s).1 / s ^ 2 ∧ Z s 0 1 = (X s).2.1 / s ∧ Z s 1 1 = (X s).2.2 := by
    simp only [hs, rawEntries, RealSymmetric2.matrix_eq, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, and_self]
  constructor
  · have hw := hX.radial.corrected.mul (isBigO_refl (fun s : ℝ ↦ (s ^ 2)⁻¹) _)
    refine hw.congr' ?_ ?_
    · filter_upwards [self_mem_nhdsWithin, he] with s hs hz
      have hp : 0 < s := hs
      have hsqrt := Real.sqrt_pos.mpr hp
      rw [(hr s hz).1, correction_eq hp]
      field_simp
      linear_combination -y.1 * s * Real.sq_sqrt hp.le
    · filter_upwards [self_mem_nhdsWithin] with s hs
      have hp : 0 < s := hs
      field_simp
  · have hw := hX.mixed.corrected.mul (isBigO_refl (fun s : ℝ ↦ s⁻¹) _)
    refine hw.congr' ?_ ?_
    · filter_upwards [self_mem_nhdsWithin, he] with s hs hz
      have hp : 0 < s := hs
      rw [(hr s hz).2.1, correction_eq hp]
      field_simp
    · filter_upwards [self_mem_nhdsWithin] with s hs
      have hp : 0 < s := hs
      field_simp
  · refine hX.tangent.corrected.congr' ?_ EventuallyEq.rfl
    filter_upwards [he] with s hz
    rw [(hr s hz).2.2]

/-- Helper for eq:worked-z1-expansion in sec:worked-cycle. The unscaled matrices at the first odd and
next even points obey all six entry expansions for the actual feedback orbit. -/
theorem polarUpdates :
    PolarExpansion (fun s ↦ concrete.oddMatrix (1 / 2) (concrete.orbit (1 / 2) s 0))
      (9 / 4, 3 / 4, 5 / 4) (-3, -2, -2 / 3) (-1 / 4, -13 / 6, -47 / 36) ∧
    PolarExpansion (fun s ↦ concrete.evenMatrix (concrete.orbit (1 / 2) s 1))
      (9 / 4, 3 / 2, 2) (3, 11, 35 / 3) (-5, -1 / 3, 20 / 9) := by
  have he : (1 + 1 / 2 : ℝ) = 3 / 2 := by norm_num
  constructor
  · apply rawExpansion (firstUpdate correctionLimit).2
    filter_upwards with s
    simp only [oddMatrix, orbit, inputs, he]
  · have hw := (secondUpdate correctionLimit).2
    have hp : (0 : ℝ) < 9 / 4 := by norm_num
    apply rawExpansion hw
    filter_upwards [hw.radial.limit.eventually_const_lt hp] with s hs
    simp only [evenMatrix, orbit, advance, inputs, he]
    exact concrete.rawRescale hs s

end WorkedCycle

end DFPWolfe.AdaptivePolar
