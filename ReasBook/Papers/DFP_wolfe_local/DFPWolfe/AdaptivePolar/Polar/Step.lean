/-
Copyright (c) 2026 Zichen Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang
-/
module

public import DFPWolfe.Support.FixedPolar.Results
public import DFPWolfe.Support.FixedPolar.SingleStepLimit
import all DFPWolfe.Support.FixedPolar.SingleStepLimit
import all ReasLib.Optimization.DFP.Polar.General.Normalized

/-!
# Lemma 3. Polar steps and estimates for the continuation argument
-/

@[expose] public section
noncomputable section

open Filter
open scoped Matrix Topology ContDiff

namespace DFPWolfe.AdaptivePolar

open DFP.Polar.General
open DFPWolfe.Support.FixedPolar.SingleStepLimit

/-- lem:polar-dfp (Lemma 3(i)). The polar radius equation characterizes the
existence of a unique positive search coefficient in physical coordinates. -/
theorem uniquePolarStep_iff (Z : Matrix (Fin 2) (Fin 2) ℝ)
    (θ δ r rNext ζ : ℝ) (hZ : Z.PosDef) (hC : 0 < Z 0 1)
    (hr : 0 < r) (hrNext : 0 < rNext) (hζ : 0 < ζ)
    (hδ : 0 < δ) (hδπ : δ < Real.pi) :
    (∃! α : ℝ, 0 < α ∧
      WithLp.ofLp (rNext • DFP.Polar.polarUnit (θ + δ) -
        r • DFP.Polar.polarUnit θ) = (-α) •
          ((DFP.Polar.rotationMatrix θ * Z⁻¹ *
            (DFP.Polar.rotationMatrix θ).transpose) *ᵥ
            WithLp.ofLp (ζ • (r • DFP.Polar.polarUnit θ)))) ↔
      r / rNext = Real.cos δ + (Z 1 1 / Z 0 1) * Real.sin δ := by
  have h := DFPWolfe.Support.FixedPolar.lemma3_positiveStep_iff Z θ δ r rNext ζ hZ hC hr hrNext hζ hδ hδπ
  constructor
  · exact fun hs ↦ h.mp hs.exists
  · intro hratio
    obtain ⟨α, hα, hs⟩ := h.mpr hratio
    refine ⟨α, ⟨hα, hs⟩, ?_⟩
    intro α' hα'
    exact (DFPWolfe.Support.FixedPolar.lemma3_stepFormulaAndUniqueness Z θ δ r rNext ζ α hZ hC hr
      hrNext hζ hs).2 α' hα'.2

/-- Helper for lem:polar-dfp. The positive search coefficient from
eq:fixed-step as a function of the turn at a fixed polar matrix. -/
def polarStepLength (Z : Matrix (Fin 2) (Fin 2) ℝ) (ζ δ : ℝ) : ℝ :=
  Z.det * Real.sin δ / (ζ * Z 0 1 * DFP.Polar.radiusRatioOf Z δ)

/-- Helper for lem:polar-dfp. Under the radius equation, the search equation
for any real scalar holds exactly at the explicit positive coefficient. -/
theorem polarStepFormula {Z : Matrix (Fin 2) (Fin 2) ℝ} (θ : ℝ) {δ r u ζ : ℝ}
    (hZ : Z.PosDef) (hC : 0 < Z 0 1) (hr : 0 < r) (hu : 0 < u) (hζ : 0 < ζ)
    (hδ : 0 < δ) (hδπ : δ < Real.pi) (he : r / u = DFP.Polar.radiusRatioOf Z δ) :
    let x := r • DFP.Polar.polarUnit θ
    let y := u • DFP.Polar.polarUnit (θ + δ)
    let R := DFP.Polar.rotationMatrix θ
    0 < polarStepLength Z ζ δ ∧
      ∀ α : ℝ, (y - x).ofLp = (-α) • ((R * Z⁻¹ * R.transpose) *ᵥ (ζ • x).ofLp) ↔
        α = polarStepLength Z ζ δ := by
  have he' := he
  rw [DFP.Polar.radiusRatioOf_def, DFP.Polar.omegaOf_def] at he'
  obtain ⟨α, ⟨hα, hstep⟩, _⟩ :=
    (uniquePolarStep_iff Z θ δ r u ζ hZ hC hr hu hζ hδ hδπ).mpr he'
  obtain ⟨hf, huniq⟩ :=
    DFPWolfe.Support.FixedPolar.lemma3_stepFormulaAndUniqueness Z θ δ r u ζ α hZ hC hr hu hζ hstep
  have hval : α = polarStepLength Z ζ δ := by rwa [polarStepLength, ← he]
  dsimp only
  rw [← hval]
  refine ⟨hα, fun a ↦ ⟨huniq a, ?_⟩⟩
  rintro rfl
  exact hstep

/-- Helper for lem:polar-dfp. At every nonsingular turn the derivative of
the sine divided by the radius ratio is the inverse squared ratio. -/
theorem polarTurnDerivative (Z : Matrix (Fin 2) (Fin 2) ℝ) {δ : ℝ}
    (hδ : DFP.Polar.radiusRatioOf Z δ ≠ 0) :
    HasDerivAt (fun t ↦ Real.sin t / DFP.Polar.radiusRatioOf Z t)
      (1 / DFP.Polar.radiusRatioOf Z δ ^ 2) δ := by
  have hr : HasDerivAt (DFP.Polar.radiusRatioOf Z)
      (-Real.sin δ + DFP.Polar.omegaOf Z * Real.cos δ) δ := by
    rw [funext (DFP.Polar.radiusRatioOf_def Z)]
    exact (Real.hasDerivAt_cos δ).add ((Real.hasDerivAt_sin δ).const_mul (DFP.Polar.omegaOf Z))
  have h := (Real.hasDerivAt_sin δ).div hr hδ
  have he : Real.cos δ * DFP.Polar.radiusRatioOf Z δ -
      Real.sin δ * (-Real.sin δ + DFP.Polar.omegaOf Z * Real.cos δ) = 1 := by
    rw [DFP.Polar.radiusRatioOf_def]
    linear_combination Real.sin_sq_add_cos_sq δ
  rw [he] at h
  exact h

/-- Helper for lem:polar-dfp. On the entire set of feasible turns the
explicit step length increases strictly with the angle. -/
theorem polarStepLength_strictMonoOn {Z : Matrix (Fin 2) (Fin 2) ℝ} {ζ : ℝ}
    (hZ : Z.PosDef) (hC : 0 < Z 0 1) (hζ : 0 < ζ) :
    StrictMonoOn (polarStepLength Z ζ)
      {δ | δ ∈ Set.Ioo 0 Real.pi ∧ 0 < DFP.Polar.radiusRatioOf Z δ} := by
  intro x hx y hy hxy
  have hs := Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr hxy)
    ((sub_lt_self y hx.1.1).trans hy.1.2)
  have he : Real.sin y * DFP.Polar.radiusRatioOf Z x -
      Real.sin x * DFP.Polar.radiusRatioOf Z y = Real.sin (y - x) := by
    rw [DFP.Polar.radiusRatioOf_def, DFP.Polar.radiusRatioOf_def, Real.sin_sub]
    ring
  rw [polarStepLength, polarStepLength, div_lt_div_iff₀
    (mul_pos (mul_pos hζ hC) hx.2) (mul_pos (mul_pos hζ hC) hy.2)]
  rw [← he] at hs
  apply sub_pos.mp
  have hp := mul_pos (mul_pos hZ.det_pos (mul_pos hζ hC)) hs
  linarith only [hp]

/-- Helper for lem:polar-dfp. Orthogonal coordinates recover the polar
matrix uniquely from a positive definite rotated inverse. The candidate
polar matrix need not be assumed invertible. -/
private theorem recoverPolar {ι : Type*} [Fintype ι] [DecidableEq ι]
    {R Z H : Matrix ι ι ℝ} (hR : R ∈ Matrix.orthogonalGroup ι ℝ) (hH : H.PosDef)
    (he : R * Z⁻¹ * R.transpose = H) :
    Z.PosDef ∧ Z = R.transpose * H⁻¹ * R := by
  have hleft := (Matrix.mem_orthogonalGroup_iff' _ _).mp hR
  have ht : R.transpose ∈ Matrix.orthogonalGroup ι ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff, Matrix.transpose_transpose]
    exact hleft
  have hz : R.transpose * H * R = Z⁻¹ := by
    rw [← he, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hleft, Matrix.one_mul,
      Matrix.mul_assoc, hleft, Matrix.mul_one]
  have hp := DFP.Polar.PhysicalRealization.conjugate_posDef _ _ ht hH
  rw [Matrix.transpose_transpose, hz] at hp
  have hu := (Matrix.isUnit_iff_isUnit_det Z).mp (Matrix.isUnit_nonsing_inv_iff.mp hp.isUnit)
  have hi := DFP.Polar.PhysicalRealization.conjugate_inv _ H ht
  rw [Matrix.transpose_transpose, hz, Matrix.nonsing_inv_nonsing_inv _ hu] at hi
  have hpos := hp.inv
  rw [Matrix.nonsing_inv_nonsing_inv _ hu] at hpos
  exact ⟨hpos, hi⟩

/-- Helper for lem:polar-dfp (Lemma 3(ii)). Under the radial equation
and positive polar curvature the physical pairing is positive. The physical
inverse DFP update holds exactly for the positive definite polar update
of eq:fixed-update. -/
theorem polarInverseUpdate_iff (Z : Matrix (Fin 2) (Fin 2) ℝ)
    (θ δ r u ζ η : ℝ) (hZ : Z.PosDef) (hu : 0 < u) (hδ : 0 < δ)
    (hδπ : δ < Real.pi) (hr : u * DFP.Polar.radiusRatioOf Z δ = r)
    (hσ : 0 < DFP.Polar.sigmaOf Z δ ζ η) :
    let R := DFP.Polar.rotationMatrix θ
    let T := DFP.Polar.rotationMatrix (θ + δ)
    let x := r • DFP.Polar.polarUnit θ
    let y := u • DFP.Polar.polarUnit (θ + δ)
    let s := (y - x).ofLp
    let v := (η • y - ζ • x).ofLp
    0 < s ⬝ᵥ v ∧ (DFP.Polar.matrixStep Z δ ζ η).PosDef ∧
      ∀ W : Matrix (Fin 2) (Fin 2) ℝ,
        T * W⁻¹ * T.transpose = Matrix.inverseDFPUpdate (R * Z⁻¹ * R.transpose) s v ↔
          W = DFP.Polar.matrixStep Z δ ζ η := by
  intro R T x y s v
  have hsin := Real.sin_pos_of_pos_of_lt_pi hδ hδπ
  have hp : 0 < s ⬝ᵥ v :=
    DFP.Polar.PhysicalRealization.secant_pairing_pos _ _ _ _ _ _ _ hr hu hsin hσ
  have hR := DFP.Polar.PhysicalRealization.rotation_orthogonal θ
  have hT := DFP.Polar.PhysicalRealization.rotation_orthogonal (θ + δ)
  have hnew := (DFP.Polar.PhysicalRealization.conjugate_posDef _ _ hR hZ.inv).inverseDFPUpdate hp
  have he := DFPWolfe.Support.FixedPolar.lemma3_polarInverseUpdate Z θ δ r u ζ η hZ hsin hr hu hσ
  obtain ⟨hpos, hpolar⟩ := recoverPolar hT hnew he
  refine ⟨hp, hpos, ?_⟩
  intro W
  constructor
  · intro hW
    exact (recoverPolar hT hnew hW).2.trans hpolar.symm
  · rintro rfl
    exact he

/-- Helper for eq:entry-estimates. The three independent entries of
a symmetric matrix are ordered as `(X₁₁,X₁₂,X₂₂)`. -/
abbrev State := ℝ × ℝ × ℝ

/-- Helper for eq:entry-first. In dimension two the secant correction
projects onto the line spanned by `![1, h]`. -/
private theorem secantFactor (h q η σ : ℝ) (he : σ = η - h * q) (hs : σ ≠ 0) :
    (1 : Matrix (Fin 2) (Fin 2) ℝ) - σ⁻¹ • Matrix.vecMulVec ![q, η] ![-h, 1] =
      Matrix.vecMulVec ![1, h] ![1 + h * (q * σ⁻¹), -(q * σ⁻¹)] := by
  subst σ
  ext i j
  fin_cases i
  all_goals fin_cases j
  all_goals simp
  all_goals field_simp
  all_goals ring

/-- Helper for eq:entry-first. Rotation of the two outer products in
the DFP bracket yields the two rotated vectors with unchanged weights. -/
private theorem rotatedBracket {ι : Type*} [Fintype ι] (X T : Matrix ι ι ℝ)
    (v w r : ι → ℝ) (d : ℝ) :
    T * (Matrix.vecMulVec v r * X * Matrix.vecMulVec r v + d • Matrix.vecMulVec w w) *
        T.transpose =
      ((r ᵥ* X) ⬝ᵥ r) • Matrix.vecMulVec (T *ᵥ v) (T *ᵥ v) +
      d • Matrix.vecMulVec (T *ᵥ w) (T *ᵥ w) := by
  rw [Matrix.vecMulVec_mul, Matrix.vecMulVec_mul_vecMulVec, Matrix.vecMulVec_smul,
    Matrix.mul_add, Matrix.add_mul]
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul,
    Matrix.vecMul_transpose]

/-- Helper for eq:entry-first. For any normalized turn and nonzero pairing,
the full matrix is the sum of two rank-one forms, with the weights given
by the old quadratic form and the reciprocal pairing. -/
theorem scaledUpdate (x : State) (a s ζ η : ℝ)
    (hs : Normalized.stageSigma a s x ζ η ≠ 0) :
    let X := RealSymmetric2.matrix x.1 x.2.1 x.2.2
    let h := Normalized.slope x
    let w := Normalized.stepW a s x ζ η
    let σ := Normalized.stageSigma a s x ζ η
    let T := Normalized.rotation a s
    let r := w 0 * σ⁻¹
    let v := ![1 + h * r, -r]
    let u := T *ᵥ ![1, h]
    Normalized.stageMatrix a s x ζ η = ((v ᵥ* X) ⬝ᵥ v) • Matrix.vecMulVec u u +
      σ⁻¹ • Matrix.vecMulVec (T *ᵥ w) (T *ᵥ w) := by
  intro X h w σ T r v u
  have hw : w = ![w 0, η] := by
    simp only [w, Normalized.stepW_def, Matrix.cons_val_zero]
  have he : σ = η - h * w 0 := by
    simp [σ, h, w, Normalized.stageSigma_def, Normalized.stepV_def, Normalized.stepW_def,
      dotProduct, Fin.sum_univ_two]
    ring
  have hleft : (1 : Matrix (Fin 2) (Fin 2) ℝ) -
      σ⁻¹ • Matrix.vecMulVec w (Normalized.stepV x) = Matrix.vecMulVec ![1, h] v := by
    rw [Normalized.stepV_def, hw]
    exact secantFactor h (w 0) η σ he hs
  have hright := congrArg Matrix.transpose hleft
  rw [Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_smul,
    Matrix.transpose_vecMulVec, Matrix.transpose_vecMulVec] at hright
  rw [Normalized.stageMatrix_def]
  dsimp only
  rw [hleft, hright, rotatedBracket]

/-- Helper for eq:entry-estimates. The first-order change of the
leading diagonal due to the change in radial gradient factors. -/
def diagonalDrift (x : State) (a : ℝ) : ℝ :=
  2 * (x.1 * Normalized.slope x - x.2.1) / a

/-- Helper for eq:entry-estimates. The radius ratio at a scaled turn. -/
def ratio (x : State) (a τ : ℝ) : ℝ :=
  Real.cos (a * τ) + τ * Normalized.slope x * Real.sin (a * τ)

/-- Helper for eq:entry-estimates. A common two-parameter Taylor bound for
a compact family of even-in-scale matrix maps, including the first diagonal. -/
theorem compactTaylor {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} (hK : IsCompact K) (f : E → ℝ × ℝ → State) (d : E → ℝ)
    (hj : ∀ x ∈ K, AnalyticAt ℝ (Function.uncurry f) (x, 0))
    (he : ∀ x ∈ K, ∀ τ : ℝ, f x (-τ, 0) = f x (τ, 0))
    (hd : ∀ x ∈ K, HasDerivAt (fun t : ℝ ↦ (f x (0, t)).1) (d x) 0) :
    ∃ C > 0, ∃ ε > 0, ∀ x ∈ K, ∀ τ t : ℝ, ‖(τ, t)‖ < ε →
      ‖f x (τ, t) - f x 0‖ ≤ C * (|t| + τ ^ 2) ∧
      |(f x (τ, t)).1 - (f x 0).1 - t * d x| ≤ C * (τ ^ 2 + t ^ 2) := by
  let g : E → ℝ × ℝ → ℝ := fun x h ↦ (f x h).1
  have hf (x) (hx : x ∈ K) : DifferentiableAt ℝ (f x) 0 :=
    ((hj x hx).comp_of_eq (analyticAt_const.prod analyticAt_id) rfl).differentiableAt
  have hs (x) (hx : x ∈ K) : fderiv ℝ (f x) 0 (1, 0) = 0 :=
    Estimates.fderiv_scale_eq_zero_of_even (hf x hx) (he x hx)
  have hg (x) (hx : x ∈ K) : AnalyticAt ℝ (Function.uncurry g) (x, 0) :=
    analyticAt_fst.comp (hj x hx)
  have hgs (x) (hx : x ∈ K) : fderiv ℝ (g x) 0 (1, 0) = 0 :=
    Estimates.fderiv_scale_eq_zero_of_even (hf x hx).fst
      (fun τ ↦ congrArg Prod.fst (he x hx τ))
  have hgt (x) (hx : x ∈ K) : fderiv ℝ (g x) 0 (0, 1) = d x := by
    have path := (hasDerivAt_const 0 (0 : ℝ)).prodMk (hasDerivAt_id (0 : ℝ))
    have deriv := (hf x hx).fst.hasFDerivAt.comp_hasDerivAt
      (f := fun t : ℝ ↦ ((0, t) : ℝ × ℝ)) 0 path
    exact deriv.unique (hd x hx)
  obtain ⟨C, hC, ε, hε, hmat⟩ := Estimates.uniformParameterPerturbation hK
    (fun x hx ↦ (hj x hx).contDiffAt) hs
  obtain ⟨D, _, δ, hδ, hdiag⟩ := Estimates.uniformScalarTaylorBound hK
    (fun x hx ↦ (hg x hx).contDiffAt) hgs hgt
  refine ⟨max C D, lt_max_of_lt_left hC, min ε δ, lt_min hε hδ, ?_⟩
  intro x hx τ t h
  obtain ⟨h₁, h₂⟩ := lt_min_iff.mp h
  exact ⟨(hmat x hx τ t h₁).trans (mul_le_mul_of_nonneg_right (le_max_left C D)
    (add_nonneg (abs_nonneg _) (sq_nonneg _))),
    (hdiag x hx τ t h₂).trans (mul_le_mul_of_nonneg_right (le_max_right C D)
      (add_nonneg (sq_nonneg _) (sq_nonneg _)))⟩

/-- Helper for eq:entry-estimates. Along a perturbation of size `t`,
both gradient factors vary independently with bounded coefficients. -/
private abbrev StageData := (State × ℝ) × (ℝ × ℝ)

/-- Helper for eq:entry-estimates. The scaled matrix map with linear
radial perturbations and independent scale and amplitude. -/
private def perturbedStage (p : StageData) (h : ℝ × ℝ) : State :=
  Normalized.stage p.1.2 h.1 p.1.1 (1 + p.2.1 * h.2) (1 + p.2.2 * h.2)

/-- Helper for eq:entry-estimates. The scaled map is jointly analytic at
zero scale and zero perturbation when the slope and turn are regular. -/
private theorem perturbedStage_analytic (p : StageData)
    (ha : p.1.2 ≠ 0) (hc : p.1.1.2.1 ≠ 0) :
    AnalyticAt ℝ (Function.uncurry perturbedStage) (p, 0) := by
  have hσ : Normalized.stageSigma p.1.2 0 p.1.1
      (1 + p.2.1 * 0) (1 + p.2.2 * 0) ≠ 0 := by
    simp only [mul_zero, add_zero, stageSigma_zero, one_ne_zero, ne_eq, not_false_eq_true]
  unfold Function.uncurry perturbedStage
  refine Normalized.stageAlong_analyticAt ?_ ?_ ?_ ?_ ?_ ?_ rfl ?_ ?_
  · exact analyticAt_snd.comp (analyticAt_fst.comp analyticAt_fst)
  · exact analyticAt_fst.comp analyticAt_snd
  · exact analyticAt_fst.comp (analyticAt_fst.comp analyticAt_fst)
  · exact analyticAt_const.add ((analyticAt_fst.comp (analyticAt_snd.comp analyticAt_fst)).mul
      (analyticAt_snd.comp analyticAt_snd))
  · exact analyticAt_const.add ((analyticAt_snd.comp (analyticAt_snd.comp analyticAt_fst)).mul
      (analyticAt_snd.comp analyticAt_snd))
  · exact ha
  · exact hc
  · exact hσ

/-- Helper for eq:entry-estimates. The diagonal differential at zero
scale depends only on the difference of the two perturbation coefficients. -/
private theorem perturbedStage_deriv (p : StageData)
    (ha : p.1.2 ≠ 0) (hc : p.1.1.2.1 ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ (perturbedStage p (0, t)).1)
      (diagonalDrift p.1.1 p.1.2 * (p.2.2 - p.2.1)) 0 := by
  have hlin (b : ℝ) : HasDerivAt (fun t : ℝ ↦ 1 + b * t) b 0 := by
    simpa only [id_eq, mul_one] using ((hasDerivAt_id (0 : ℝ)).const_mul b).const_add 1
  have hz (b : ℝ) : 1 + b * 0 = 1 := by rw [mul_zero, add_zero]
  have h := Estimates.hasDerivAt_stage_zero_first (differentiableAt_const p.1.2)
    (differentiableAt_const p.1.1) (hasDerivAt_const 0 p.1.1.1)
    (hlin p.2.1) (hlin p.2.2) ha hc (hz _) (hz _)
  apply h.congr_deriv
  unfold diagonalDrift
  ring

/-- Helper for eq:entry-estimates. Positivity of the radius and secant
ratios holds in a joint neighborhood of each regular zero-scale stage. -/
private theorem stagePositive (p : StageData) (ha : p.1.2 ≠ 0) (hc : p.1.1.2.1 ≠ 0) :
    ∀ᶠ z : StageData × (ℝ × ℝ) in 𝓝 (p, 0),
      0 < ratio z.1.1.1 z.1.1.2 z.2.1 ∧
      0 < Normalized.stageSigma z.1.1.2 z.2.1 z.1.1.1
        (1 + z.1.2.1 * z.2.2) (1 + z.1.2.2 * z.2.2) := by
  have hcot : p.1.2 * Real.sinc (p.1.2 * 0) ≠ 0 := by
    simpa only [mul_zero, Real.sinc_zero, mul_one] using ha
  have hs : ContinuousAt (fun z : StageData × (ℝ × ℝ) ↦
      Real.sinc (z.1.1.2 * z.2.1)) (p, 0) := by
    apply Real.continuous_sinc.continuousAt.comp
    fun_prop
  have hr : ContinuousAt (fun z : StageData × (ℝ × ℝ) ↦
      ratio z.1.1.1 z.1.1.2 z.2.1) (p, 0) := by
    simp only [ratio, Normalized.slope_def]
    fun_prop (disch := assumption)
  have hσ : ContinuousAt (fun z : StageData × (ℝ × ℝ) ↦
      Normalized.stageSigma z.1.1.2 z.2.1 z.1.1.1
        (1 + z.1.2.1 * z.2.2) (1 + z.1.2.2 * z.2.2)) (p, 0) := by
    simp only [Normalized.stageSigma_def, Normalized.stepV_def, Normalized.stepW_def,
      dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Normalized.slope_def, Normalized.cotFactor_def,
      Normalized.sinFactor_def, Normalized.stageAngle_def]
    fun_prop (disch := assumption)
  apply Filter.Eventually.and
  · apply hr.tendsto.eventually (eventually_gt_nhds _)
    simp [ratio]
  · apply hσ.tendsto.eventually (eventually_gt_nhds _)
    simp [stageSigma_zero]

/-- Helper for eq:entry-estimates. A property holding near each point
of a compact zero section holds on one uniform parameter ball. -/
private theorem uniformNearZero {E : Type*} [TopologicalSpace E] {K : Set E}
    (hK : IsCompact K) {P : E × (ℝ × ℝ) → Prop}
    (h : ∀ p ∈ K, ∀ᶠ z in 𝓝 (p, (0 : ℝ × ℝ)), P z) :
    ∃ ε > 0, ∀ p ∈ K, ∀ u : ℝ × ℝ, ‖u‖ < ε → P (p, u) := by
  have hsub : K ×ˢ {(0 : ℝ × ℝ)} ⊆ interior {z | P z} := by
    rintro ⟨p, u⟩ ⟨hp, hu⟩
    simp only [Set.mem_singleton_iff] at hu
    subst u
    exact mem_interior_iff_mem_nhds.mpr (h p hp)
  obtain ⟨_, v, _, hv, hu, hzero, hprod⟩ :=
    generalized_tube_lemma hK isCompact_singleton isOpen_interior hsub
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (hv.mem_nhds (hzero (Set.mem_singleton _)))
  refine ⟨ε, hε, ?_⟩
  intro p hp u hsmall
  have hmem : u ∈ v := hball (Metric.mem_ball.mpr ((dist_zero_right u).trans_lt hsmall))
  exact interior_subset (hprod (Set.mk_mem_prod (hu hp) hmem))

/-- Helper for eq:entry-estimates. At small scale the perturbation
amplitude lies between the square of the scale and the scale itself. -/
theorem amplitudeBounds {τ β : ℝ} (hτ : 0 < τ) (hsmall : τ ≤ 1)
    (hβ : 0 < β) (hβ' : β < 1) :
    τ ^ 2 ≤ τ ^ (1 + β) ∧ τ ^ (1 + β) ≤ τ := by
  have h₁ : 1 + β ≤ (2 : ℝ) := by linarith
  have h₂ : 1 ≤ 1 + β := le_add_of_nonneg_right hβ.le
  simpa only [Real.rpow_two, Real.rpow_one] using
    And.intro (Real.rpow_le_rpow_of_exponent_ge hτ hsmall h₁)
      (Real.rpow_le_rpow_of_exponent_ge hτ hsmall h₂)

/-- Helper for eq:entry-estimates. Uniform bounds for the independent
scale and radial perturbation on compact sets of regular stages. -/
private theorem stageBounds {K : Set StageData} (hK : IsCompact K)
    (hreg : ∀ p ∈ K, p.1.2 ≠ 0 ∧ p.1.1.2.1 ≠ 0) :
    ∃ C > 0, ∃ ε > 0, ∀ p ∈ K, ∀ τ t : ℝ, ‖(τ, t)‖ < ε →
      0 < ratio p.1.1 p.1.2 τ ∧
      0 < Normalized.stageSigma p.1.2 τ p.1.1 (1 + p.2.1 * t) (1 + p.2.2 * t) ∧
      ‖perturbedStage p (τ, t) - Normalized.leadingStage p.1.2 p.1.1‖ ≤
        C * (|t| + τ ^ 2) ∧
      |(perturbedStage p (τ, t)).1 - p.1.1.1 -
        t * (diagonalDrift p.1.1 p.1.2 * (p.2.2 - p.2.1))| ≤ C * (τ ^ 2 + t ^ 2) := by
  obtain ⟨δ, hδ, hp⟩ := uniformNearZero hK
    (fun p h ↦ stagePositive p (hreg p h).1 (hreg p h).2)
  obtain ⟨C, hC, ε, hε, hbounds⟩ := compactTaylor hK perturbedStage
    (fun p ↦ diagonalDrift p.1.1 p.1.2 * (p.2.2 - p.2.1))
    (fun p h ↦ perturbedStage_analytic p (hreg p h).1 (hreg p h).2)
    (fun _ _ _ ↦ Normalized.stage_neg _ _ _ _ _)
    (fun p h ↦ perturbedStage_deriv p (hreg p h).1 (hreg p h).2)
  refine ⟨C, hC, min δ ε, lt_min hδ hε, ?_⟩
  intro p h τ t ht
  obtain ⟨h₁, h₂⟩ := lt_min_iff.mp ht
  have hz : perturbedStage p 0 = Normalized.leadingStage p.1.2 p.1.1 := by
    simp [perturbedStage, Normalized.stage_zero]
  have he := hbounds p h τ t h₂
  have hfirst : (Normalized.leadingStage p.1.2 p.1.1).1 = p.1.1.1 := by
    rw [Normalized.leadingStage_apply]
  rw [hz, hfirst] at he
  exact ⟨(hp p h _ h₁).1, (hp p h _ h₁).2, he⟩

/-- Helper for eq:entry-estimates. Every signed perturbation bounded by `t`
is a multiple of `t` with coefficient of magnitude at most one, also at zero. -/
private theorem boundedPerturbation {x t : ℝ} (h : |x| ≤ t) :
    ∃ b : ℝ, |b| ≤ 1 ∧ b * t = x := by
  rcases ((abs_nonneg x).trans h).eq_or_lt with ht | ht
  · subst t
    exact ⟨0, abs_zero.trans_le zero_le_one, (zero_mul _).trans (abs_nonpos_iff.mp h).symm⟩
  refine ⟨x / t, ?_, div_mul_cancel₀ _ ht.ne'⟩
  rwa [abs_div, abs_of_pos ht, div_le_iff₀ ht, one_mul]

/-- Helper for eq:entry-estimates. On compact sets of regular states and
turns, the matrix error is bounded by a constant times the actual perturbation
plus `τ²`. For total perturbations up to `τ`, the diagonal remainder is
quadratic and the radius ratio and secant pairing are strictly positive. -/
theorem uniformSingleStep {K : Set (State × ℝ)} (hK : IsCompact K)
    (hreg : ∀ p ∈ K, 0 < p.1.2.1 ∧ 0 < p.2) :
    ∃ C > 0, ∃ ε > 0, ∀ p ∈ K, ∀ τ ζ η : ℝ, 0 < τ → τ < ε →
      |ζ - 1| + |η - 1| ≤ τ →
      0 < ratio p.1 p.2 τ ∧ 0 < Normalized.stageSigma p.2 τ p.1 ζ η ∧
      ‖Normalized.stage p.2 τ p.1 ζ η - Normalized.leadingStage p.2 p.1‖ ≤
        C * (τ ^ 2 + |ζ - 1| + |η - 1|) ∧
      |(Normalized.stage p.2 τ p.1 ζ η).1 - p.1.1 -
        diagonalDrift p.1 p.2 * (η - ζ)| ≤ C * τ ^ 2 := by
  obtain ⟨C, hC, ε, hε, hbound⟩ :=
    stageBounds (hK.prod (isCompact_closedBall (0 : ℝ × ℝ) 1))
      (fun p hp ↦ ⟨(hreg p.1 hp.1).2.ne', (hreg p.1 hp.1).1.ne'⟩)
  refine ⟨2 * C, mul_pos zero_lt_two hC, ε, hε, ?_⟩
  intro p hp τ ζ η hτ hsmall hsum
  let t := |ζ - 1| + |η - 1|
  have ht : 0 ≤ t := add_nonneg (abs_nonneg _) (abs_nonneg _)
  obtain ⟨b, hb₁, hb⟩ := boundedPerturbation
    (le_add_of_nonneg_right (abs_nonneg (η - 1)) : |ζ - 1| ≤ t)
  obtain ⟨d, hd₁, hd⟩ := boundedPerturbation
    (le_add_of_nonneg_left (abs_nonneg (ζ - 1)) : |η - 1| ≤ t)
  have hbd : (b, d) ∈ Metric.closedBall (0 : ℝ × ℝ) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_mk, Real.norm_eq_abs,
      Real.norm_eq_abs]
    exact max_le hb₁ hd₁
  have hn : ‖(τ, t)‖ < ε := by
    rw [Prod.norm_mk, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg ht, abs_of_pos hτ]
    exact max_lt hsmall (hsum.trans_lt hsmall)
  have h := hbound (p, b, d) ⟨hp, hbd⟩ τ t hn
  have hcoef : t * (diagonalDrift p.1 p.2 * (d - b)) =
      diagonalDrift p.1 p.2 * (η - ζ) := by
    rw [← mul_assoc, mul_comm t, mul_assoc, mul_comm t, sub_mul, hd, hb]
    ring
  have hζ : 1 + b * t = ζ := by rw [hb, add_comm, sub_add_cancel]
  have hη : 1 + d * t = η := by rw [hd, add_comm, sub_add_cancel]
  simp only [perturbedStage, hζ, hη, hcoef, abs_of_nonneg ht] at h
  refine ⟨h.1, h.2.1, h.2.2.1.trans ?_, h.2.2.2.trans ?_⟩
  · rw [add_comm t, add_assoc (τ ^ 2), two_mul]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hC.le)
      (add_nonneg (sq_nonneg _) ht)
  · rw [mul_assoc, two_mul, ← mul_add]
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (pow_le_pow_left₀ ht hsum 2)) hC.le

open scoped Matrix.Norms.L2Operator

/-- Helper for eq:entry-estimates. Symmetric reconstruction sends
differences of entry triples to matrix differences bounded in spectral norm. -/
theorem stateMatrixBound :
    ∃ L ≥ (1 : ℝ), ∀ x y : State, ‖stateMatrix x - stateMatrix y‖ ≤ L * ‖x - y‖ := by
  have ha (x y : State) : stateMatrix (x + y) = stateMatrix x + stateMatrix y := by
    ext i j
    fin_cases i
    all_goals fin_cases j
    all_goals simp [stateMatrix, RealSymmetric2.matrix_eq]
  have hs (c : ℝ) (x : State) : stateMatrix (c • x) = c • stateMatrix x := by
    ext i j
    fin_cases i
    all_goals fin_cases j
    all_goals simp [stateMatrix, RealSymmetric2.matrix_eq]
  let F : State →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℝ :=
    { toFun := stateMatrix, map_add' := ha, map_smul' := hs }
  let T := F.toContinuousLinearMap
  refine ⟨max 1 ‖T‖, le_max_left _ _, ?_⟩
  intro x y
  have h := T.le_opNorm (x - y)
  rw [map_sub] at h
  exact h.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))

/-- Helper for eq:entry-estimates. Uniform estimates for the
full scaled update in spectral norm and its first diagonal entry. -/
theorem uniformMatrixStep {K : Set (State × ℝ)} (hK : IsCompact K)
    (hreg : ∀ p ∈ K, 0 < p.1.2.1 ∧ 0 < p.2) :
    ∃ C > 0, ∃ ε > 0, ∀ p ∈ K, ∀ τ ζ η : ℝ, 0 < τ → τ < ε →
      |ζ - 1| + |η - 1| ≤ τ →
      let X := Normalized.stageMatrix p.2 τ p.1 ζ η
      0 < ratio p.1 p.2 τ ∧ 0 < Normalized.stageSigma p.2 τ p.1 ζ η ∧
      ‖X - stateMatrix (Normalized.leadingStage p.2 p.1)‖ ≤
        C * (τ ^ 2 + |ζ - 1| + |η - 1|) ∧
      |X 0 0 - p.1.1 - diagonalDrift p.1 p.2 * (η - ζ)| ≤ C * τ ^ 2 := by
  obtain ⟨L, hL, hnorm⟩ := stateMatrixBound
  obtain ⟨C, hC, ε, hε, hstep⟩ := uniformSingleStep hK hreg
  have hle : C ≤ L * C := le_mul_of_one_le_left hC.le hL
  refine ⟨L * C, hC.trans_le hle, ε, hε, ?_⟩
  intro p hp τ ζ η hτ ht hpert X
  obtain ⟨hr, hσ, he, hd⟩ := hstep p hp τ ζ η hτ ht hpert
  refine ⟨hr, hσ, ?_, hd.trans (mul_le_mul_of_nonneg_right hle (sq_nonneg _))⟩
  dsimp only [X]
  rw [stageMatrix_eq_stateMatrix, mul_assoc]
  exact (hnorm _ _).trans (mul_le_mul_of_nonneg_left he (zero_le_one.trans hL))

end DFPWolfe.AdaptivePolar
