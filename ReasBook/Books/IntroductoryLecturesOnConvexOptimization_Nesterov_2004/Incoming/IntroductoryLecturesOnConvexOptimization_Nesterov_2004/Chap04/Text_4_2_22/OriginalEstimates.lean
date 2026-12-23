/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap04.Algorithm_4_2_2
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap02.Definition_2_23
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap04.Definition_4_2_17
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap04.Lemma_4_2_5
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap04.Lemma_4_1_5
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap04.Proposition_4_1_3
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap04.Theorem_4_2_1
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap04.Text_4_2_24
import ReasLib.Analysis.Convex.UniformConvexity.Growth
import ReasLib.Optimization.BestValue.GradientNorm
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap04.Text_4_2_22.Growth

/-! # Estimates from the original Text 4.2.22 interface

The historical region denotes the displayed distance test. Its name alone
does not imply a quadratic tail of the same accelerated trajectory.
-/

noncomputable section

open scoped ConstrainedArgmin Gradient DegreeConditioning FunctionClasses

universe u

variable {E : Type u}

section AcceleratedCubicNewtonQuadraticConvergenceRegion

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The historical distance test, written without division by `L₃(f)`. -/
def acceleratedCubicNewtonQuadraticConvergenceRegion
    (f : E → ℝ) [HasIteratedFDerivLipschitzConstantOfDegree 3 f]
    [HasUniformConvexityParameterOfDegree 3 f]
    (xStar : E) : Set E :=
  {x | L[3](f) * ‖x - xStar‖ ≤ σ[3](f)}

/-- Membership in `acceleratedCubicNewtonQuadraticConvergenceRegion f xStar` is exactly the
displayed threshold inequality `L₃(f) ‖x - xStar‖ ≤ σ₃(f)`. -/
theorem mem_acceleratedCubicNewtonQuadraticConvergenceRegion_iff
    {f : E → ℝ} [HasIteratedFDerivLipschitzConstantOfDegree 3 f]
    [HasUniformConvexityParameterOfDegree 3 f]
    {xStar x : E} :
    x ∈ acceleratedCubicNewtonQuadraticConvergenceRegion f xStar ↔
      L[3](f) * ‖x - xStar‖ ≤ σ[3](f) :=
  Iff.rfl

theorem gap_ge_sigmaThird_mul_norm_sub_pow_three_of_isMinOn
    {f : E → ℝ} [HasUniformConvexityParameterOfDegree 3 f]
    {xStar x : E}
    (hxStar : IsMinOn f Set.univ xStar) :
    (σ[3](f) / 3 : ℝ) * ‖x - xStar‖ ^ (3 : ℕ) ≤ f x - f xStar := by
  have h := HasUniformConvexityParameterOfDegree.growth_of_isMinOn
    (p := 3) (x := x) hxStar
  unfold uniformConvexPowerModulus at h
  change (1 / ((3 : ℕ) : ℝ)) * uniformConvexityParameterOfDegree f 3 *
    ‖x - xStar‖ ^ ((3 : ℕ) : ℝ) ≤ _ at h
  rw [Real.rpow_natCast] at h
  norm_num at h
  convert h using 1
  ring

end AcceleratedCubicNewtonQuadraticConvergenceRegion

section AcceleratedCubicNewtonQuadraticConvergenceEntryPredicate

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

variable {f : E → ℝ}
  [HasIteratedFDerivLipschitzConstantOfDegree 3 f]
  [HasUniformConvexityParameterOfDegree 3 f]
  {x0 : E}

private theorem legacyGap (xStar x : E) :
    f x - f xStar ≤ ‖∇ f x‖ * ‖x - xStar‖ := by
  have hc := HasUniformConvexityParameterOfDegree.convexOn_univ (p := 3) (f := f)
  have h₂ : ContDiff ℝ 2 f :=
    HasIteratedFDerivLipschitzConstantOfDegree.contDiff (p := 3)
  have hd : DifferentiableWithinAt ℝ f Set.univ x :=
    ((h₂.contDiffAt (x := x)).differentiableAt (by norm_num)).differentiableWithinAt
  have hp : f x + inner ℝ (∇ f x) (xStar - x) ≤ f xStar := by
    simpa [gradientWithin, gradient, fderivWithin_univ] using
      hc.lower_tangent_plane x (by simp) hd xStar (by simp)
  have hcs := neg_le_of_abs_le (abs_real_inner_le_norm (∇ f x) (xStar - x))
  rw [norm_sub_rev xStar] at hcs
  linarith only [hp, hcs]

theorem sigmaThird_mul_sqDist_le_three_mul_gradientNorm_of_isMinOn
    {xStar x : E}
    (hxStar : IsMinOn f Set.univ xStar) :
    σ[3](f) * ‖x - xStar‖ ^ (2 : ℕ) ≤ 3 * ‖∇ f x‖ := by
  rcases (norm_nonneg (x - xStar)).eq_or_lt with h | h
  · rw [← h]
    norm_num
  apply le_of_mul_le_mul_right _ h
  linarith only [legacyGap (f := f) xStar x, gap_ge_sigmaThird_mul_norm_sub_pow_three_of_isMinOn
    (x := x) hxStar]

theorem mem_acceleratedCubicNewtonQuadraticConvergenceRegion_of_smallGradient
    {xStar x : E}
    (hxStar : IsMinOn f Set.univ xStar)
    (hgrad :
      (3 : ℝ) * L[3](f) ^ (2 : ℕ) * ‖∇ f x‖ ≤ σ[3](f) ^ (3 : ℕ)) :
    x ∈ acceleratedCubicNewtonQuadraticConvergenceRegion f xStar := by
  have hp := HasUniformConvexityParameterOfDegree.uniformConvexityParameterOfDegree_pos
    (f := f) (p := 3)
  apply (mem_acceleratedCubicNewtonQuadraticConvergenceRegion_iff).2
  apply (sq_le_sq₀ (by positivity) hp.le).mp
  apply le_of_mul_le_mul_left _ hp
  linarith only [hgrad, mul_le_mul_of_nonneg_left
    (sigmaThird_mul_sqDist_le_three_mul_gradientNorm_of_isMinOn (x := x) hxStar)
    (sq_nonneg (L[3](f) : ℝ))]

def InAcceleratedCubicNewtonQuadraticConvergenceRegion
    (method : AcceleratedCubicNewtonMethod f L[3](f) x0)
    (xStar : E) (k : ℕ) : Prop :=
  method k ∈ acceleratedCubicNewtonQuadraticConvergenceRegion f xStar

/-- Expanding `InAcceleratedCubicNewtonQuadraticConvergenceRegion method xStar k` says exactly
that the `k`th iterate satisfies the local threshold inequality
`L₃(f) ‖x_k - xStar‖ ≤ σ₃(f)`. -/
theorem inAcceleratedCubicNewtonQuadraticConvergenceRegion_iff
    (method : AcceleratedCubicNewtonMethod f L[3](f) x0)
    (xStar : E) (k : ℕ) :
    InAcceleratedCubicNewtonQuadraticConvergenceRegion method xStar k ↔
      L[3](f) * ‖method k - xStar‖ ≤ σ[3](f) :=
  Iff.rfl

theorem convexOn_univ_of_uniformConvexityDegreeThree :
    ConvexOn ℝ Set.univ f := by
  exact HasUniformConvexityParameterOfDegree.convexOn_univ (p := 3)

theorem gap_le_gradientNorm_rpow_threeHalves_of_isMinOn
    {xStar x : E}
    (hxStar : IsMinOn f Set.univ xStar) :
    f x - f xStar ≤
      Real.sqrt (3 / σ[3](f)) * Real.rpow ‖∇ f x‖ (3 / 2 : ℝ) := by
  have hp := HasUniformConvexityParameterOfDegree.uniformConvexityParameterOfDegree_pos
    (f := f) (p := 3)
  have he : ‖x - xStar‖ ≤ Real.sqrt (3 / σ[3](f) * ‖∇ f x‖) := by
    apply (Real.le_sqrt (norm_nonneg _) (by positivity)).mpr
    rw [div_mul_eq_mul_div, le_div_iff₀ hp, mul_comm]
    exact sigmaThird_mul_sqDist_le_three_mul_gradientNorm_of_isMinOn hxStar
  refine (legacyGap (f := f) xStar x).trans ((mul_le_mul_of_nonneg_left he (norm_nonneg _)).trans_eq ?_)
  rw [Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow ‖∇ f x‖, mul_left_comm]
  change _ = _ * ‖∇ f x‖ ^ (3 / 2 : ℝ)
  rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
    Real.rpow_add_of_nonneg (norm_nonneg (∇ f x)) (by norm_num) (by norm_num), Real.rpow_one]

theorem acceleratedCubicNewtonWeightSum_closedForm
    (method : AcceleratedCubicNewtonMethod f L[3](f) x0)
    (k : ℕ) (hk : 1 ≤ k) :
    method.A k = (k : ℝ) * ((k : ℝ) + 1) * ((k : ℝ) + 2) / 6 := by
  refine Nat.le_induction ?_ ?_ k hk
  · norm_num [method.A_one]
  · intro n hn ih
    rw [method.A_succ n hn, ih, acceleratedCubicNewtonWeight_def]
    push_cast
    ring

theorem acceleratedCubicNewtonInterpolationPoint_weightIdentity
    (method : AcceleratedCubicNewtonMethod f L[3](f) x0)
    (k : ℕ) (hk : 1 ≤ k) :
    (method.A (k + 1)) • acceleratedCubicNewtonInterpolationPoint method method.v k =
      (method.A k) • method k + acceleratedCubicNewtonWeight k • method.v k := by
  rw [acceleratedCubicNewtonWeightSum_closedForm method k hk,
    acceleratedCubicNewtonWeightSum_closedForm method (k + 1) (by omega),
    acceleratedCubicNewtonInterpolationPoint_def, smul_add, smul_smul, smul_smul,
    acceleratedCubicNewtonWeight_def, Nat.cast_succ]
  congr 2 <;> field_simp <;> ring

theorem acceleratedCubicNewtonInterpolationPoint_weightedConvexity
    (method : AcceleratedCubicNewtonMethod f L[3](f) x0)
    (hf_conv : ConvexOn ℝ Set.univ f)
    (k : ℕ) (hk : 1 ≤ k) :
    method.A (k + 1) * f (acceleratedCubicNewtonInterpolationPoint method method.v k) ≤
      method.A k * f (method k) +
        acceleratedCubicNewtonWeight k * f (method.v k) := by
  let a := (k : ℝ) / (k + 3)
  let b := 3 / ((k : ℝ) + 3)
  have h : a + b = 1 := by
    unfold a b
    rw [← add_div, div_self (by positivity)]
  have hv := hf_conv.2 (Set.mem_univ (method k)) (Set.mem_univ (method.v k))
    (show 0 ≤ a by unfold a; positivity) (show 0 ≤ b by unfold b; positivity) h
  rw [smul_eq_mul, smul_eq_mul] at hv
  have ha := acceleratedCubicNewtonWeightSum_closedForm method (k+1) (by omega)
  have hn : 0 ≤ method.A (k+1) := by rw [ha]; positivity
  refine (mul_le_mul_of_nonneg_left hv hn).trans_eq ?_
  rw [ha, acceleratedCubicNewtonWeightSum_closedForm method k hk,
    acceleratedCubicNewtonWeight_def, Nat.cast_succ]
  unfold a b
  field_simp
  ring

theorem acceleratedCubicNewtonInterpolationPoint_pairing_ge_gradientNorm_rpow_threeHalves
    (method : AcceleratedCubicNewtonMethod f L[3](f) x0)
    {k : ℕ} (hk : 1 ≤ k) :
    inner ℝ (∇ f (method (k + 1)))
        (acceleratedCubicNewtonInterpolationPoint method method.v k - method (k + 1)) ≥
      Real.sqrt (2 / ((L[3](f) : ℝ) + 2 * (L[3](f) : ℝ))) *
        Real.rpow ‖∇ f (method (k + 1))‖ (3 / 2 : ℝ) := by
  apply cubicRegularization_gradientPairing_ge_sqrt_mul_gradientNorm_rpow_threeHalves
    method.objective_mem (le_refl _)
  exact ⟨Set.mem_univ _, method.x_succ_isMinOn hk⟩

theorem acceleratedCubicNewtonInterpolationPoint_sub_succ_ge_gradientNorm_rpow_threeHalves
    (method : AcceleratedCubicNewtonMethod f L[3](f) x0)
    (hf_conv : ConvexOn ℝ Set.univ f)
    {k : ℕ} (hk : 1 ≤ k) :
    f (acceleratedCubicNewtonInterpolationPoint method method.v k) - f (method (k + 1)) ≥
      Real.sqrt (2 / ((L[3](f) : ℝ) + 2 * (L[3](f) : ℝ))) *
        Real.rpow ‖∇ f (method (k + 1))‖ (3 / 2 : ℝ) := by
  let y := acceleratedCubicNewtonInterpolationPoint method method.v k
  have hd : DifferentiableWithinAt ℝ f Set.univ (method (k + 1)) :=
    ((method.contDiff.contDiffAt).differentiableAt (by norm_num)).differentiableWithinAt
  have hp : f (method (k + 1)) +
      inner ℝ (∇ f (method (k + 1))) (y - method (k + 1)) ≤ f y := by
    simpa [gradientWithin, gradient, fderivWithin_univ] using
      hf_conv.lower_tangent_plane (method (k + 1)) (by simp) hd y (by simp)
  exact (acceleratedCubicNewtonInterpolationPoint_pairing_ge_gradientNorm_rpow_threeHalves
    method hk).trans (by unfold y at hp; linarith only [hp])

theorem acceleratedCubicNewton_nextErrorSq_le_gradientNorm
    (method : AcceleratedCubicNewtonMethod f L[3](f) x0)
    {xStar : E}
    (hxStar : IsMinOn f Set.univ xStar)
    {k : ℕ} :
    (σ[3](f) / 3 : ℝ) * ‖method (k + 1) - xStar‖ ^ (2 : ℕ) ≤
      ‖∇ f (method (k + 1))‖ := by
  linarith only [sigmaThird_mul_sqDist_le_three_mul_gradientNorm_of_isMinOn
    (x := method (k+1)) hxStar]

theorem acceleratedCubicNewtonInterpolationDrop_ge_nextErrorCube
    (method : AcceleratedCubicNewtonMethod f L[3](f) x0)
    {xStar : E}
    (hxStar : IsMinOn f Set.univ xStar)
    {k : ℕ} (hk : 1 ≤ k) :
    f (acceleratedCubicNewtonInterpolationPoint method method.v k) - f (method (k + 1)) ≥
      Real.sqrt (2 / ((L[3](f) : ℝ) + 2 * (L[3](f) : ℝ))) *
        Real.rpow (σ[3](f) / 3 : ℝ) (3 / 2 : ℝ) *
          ‖method (k + 1) - xStar‖ ^ (3 : ℕ) := by
  have hs := HasUniformConvexityParameterOfDegree.uniformConvexityParameterOfDegree_pos
    (f := f) (p := 3)
  have h := acceleratedCubicNewtonInterpolationPoint_sub_succ_ge_gradientNorm_rpow_threeHalves
    method (convexOn_univ_of_uniformConvexityDegreeThree (f := f)) hk
  apply le_trans _ h
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  have hb := acceleratedCubicNewton_nextErrorSq_le_gradientNorm method hxStar (k := k)
  have he := Real.rpow_le_rpow (by positivity) hb (show 0 ≤ (3 / 2 : ℝ) by norm_num)
  rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast_mul (norm_nonneg _),
    show ((2 : ℕ) : ℝ) * (3 / 2) = 3 by norm_num, Real.rpow_ofNat] at he
  exact he

theorem acceleratedCubicNewtonDoubleStep_gap_le_interpolationDistCube
    (method : AcceleratedCubicNewtonMethod f L[3](f) x0)
    {xStar : E}
    {k : ℕ} (hk : 1 ≤ k) :
    f (method (k + 1)) - f xStar ≤
      (((2 : ℝ) * (L[3](f) : ℝ)) / 3) *
        ‖acceleratedCubicNewtonInterpolationPoint method method.v k - xStar‖ ^ (3 : ℕ) := by
  let y := acceleratedCubicNewtonInterpolationPoint method method.v k
  have ht := HasLipschitzContinuousHessian.secondOrderTaylorModel_error_le
    method.objective_mem y
  have hm : secondOrderTaylorModelAt f y (method (k+1)) +
      (2 * (L[3](f) : ℝ)) / 6 * ‖method (k+1) - y‖ ^ 3 ≤
      secondOrderTaylorModelAt f y xStar +
      (2 * (L[3](f) : ℝ)) / 6 * ‖xStar - y‖ ^ 3 :=
    method.x_succ_isMinOn hk (Set.mem_univ xStar)
  change _ ≤ _ * ‖y - xStar‖ ^ 3
  rw [norm_sub_rev y]
  linarith only [hm, (abs_le.mp (ht xStar)).1, (abs_le.mp (ht (method (k+1)))).2,
    show 0 ≤ (L[3](f) : ℝ) * ‖xStar - y‖ ^ 3 by positivity,
    show 0 ≤ (L[3](f) : ℝ) * ‖method (k+1) - y‖ ^ 3 by positivity]

theorem acceleratedCubicNewton_nextErrorCube_le_interpolationDistCube
    (method : AcceleratedCubicNewtonMethod f L[3](f) x0)
    {xStar : E}
    (hxStar : IsMinOn f Set.univ xStar)
    {k : ℕ} (hk : 1 ≤ k) :
    (σ[3](f) / 3 : ℝ) * ‖method (k + 1) - xStar‖ ^ (3 : ℕ) ≤
      (((2 : ℝ) * (L[3](f) : ℝ)) / 3) *
        ‖acceleratedCubicNewtonInterpolationPoint method method.v k - xStar‖ ^ (3 : ℕ) := by
  exact (gap_ge_sigmaThird_mul_norm_sub_pow_three_of_isMinOn hxStar).trans
    (acceleratedCubicNewtonDoubleStep_gap_le_interpolationDistCube method hk)

omit [InnerProductSpace ℝ E] [CompleteSpace E] in
theorem hasQuadraticConvergenceFrom_of_tailSeq
    {x : ℕ → E} {xStar : E} {k : ℕ}
    (h : HasQuadraticConvergenceFrom (fun j ↦ x (k + j)) xStar 0) :
    HasQuadraticConvergenceFrom x xStar k := by
  obtain ⟨c, hc, ht, hb⟩ := h
  refine ⟨c, hc, ?_, Nat.zero_le k, ?_⟩
  · apply (Filter.tendsto_add_atTop_iff_nat k).mp
    simpa only [Nat.add_comm k] using ht
  · intro j hj
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hj
    simpa only [Nat.add_assoc, Nat.sub_zero] using hb.bound (Nat.zero_le n)

theorem quadraticTailTendstoZero_of_scaled_lt_one
    {r : ℕ → ℝ} {c : ℝ}
    (hc : 0 < c)
    (hr_nonneg : ∀ j : ℕ, 0 ≤ r j)
    (hquad : ∀ j : ℕ, r (j + 1) ≤ c * (r j) ^ (2 : ℕ))
    (hscaled0 : c * r 0 < 1) :
    Filter.Tendsto r Filter.atTop (nhds 0) := by
  have h₀ := mul_nonneg hc.le (hr_nonneg 0)
  have hu (j : ℕ) : r j ≤ (c * r 0) ^ j * r 0 := by
    induction j with
    | zero => simp
    | succ j ih =>
      have hh := ih.trans (mul_le_of_le_one_left (hr_nonneg 0)
        (pow_le_one₀ h₀ hscaled0.le))
      calc
        r (j + 1) ≤ c * r j ^ 2 := hquad j
        _ = c * r j * r j := by ring
        _ ≤ c * r 0 * ((c * r 0) ^ j * r 0) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hh hc.le) ih (hr_nonneg _) h₀
        _ = _ := by ring
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one h₀ hscaled0).mul_const (r 0)
  rw [zero_mul] at ht
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht hr_nonneg hu

theorem inAcceleratedCubicNewtonQuadraticConvergenceRegion_of_threshold
    (method : AcceleratedCubicNewtonMethod f L[3](f) x0)
    {xStar : E} {k : ℕ}
    (hk : L[3](f) * ‖method k - xStar‖ ≤ σ[3](f)) :
    InAcceleratedCubicNewtonQuadraticConvergenceRegion method xStar k := by
  exact hk

end AcceleratedCubicNewtonQuadraticConvergenceEntryPredicate

section AcceleratedCubicNewtonQuadraticConvergenceEntry

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

variable {f : E → ℝ}
  [HasIteratedFDerivLipschitzConstantOfDegree 3 f]
  [HasUniformConvexityParameterOfDegree 2 f]
  [HasUniformConvexityParameterOfDegree 3 f]
  {x0 : E}

def acceleratedCubicNewtonQuadraticConvergenceRegionEntryBound
    (method : AcceleratedCubicNewtonMethod f L[3](f) x0)
    (xStar : E) (C : ℝ) : ℝ :=
  1 +
    max 0
      (C *
        (Real.rpow (L[3](f) / σ[3](f)) (1 / 3 : ℝ) *
          Real.log ((L[3](f) / σ[2](f)) * ‖method 0 - xStar‖)))

/-- The proposed entry-time expression is nonnegative by construction. -/
theorem acceleratedCubicNewtonQuadraticConvergenceRegionEntryBound_nonneg
    (method : AcceleratedCubicNewtonMethod f L[3](f) x0)
    (xStar : E) (C : ℝ) :
    0 ≤ acceleratedCubicNewtonQuadraticConvergenceRegionEntryBound method xStar C := by
  dsimp [acceleratedCubicNewtonQuadraticConvergenceRegionEntryBound]
  positivity

theorem smallGradientWitness_of_minGradientBound
    {x : ℕ → E} {T : ℕ} (hT : 1 ≤ T) {ε : ℝ}
    (hmin : minGradientNormAlongIterates f x 1 T hT ≤ ε) :
    ∃ i, 1 ≤ i ∧ i ≤ T ∧ ‖∇ f (x i)‖ ≤ ε := by
  obtain ⟨i, hi, hiT, heq⟩ := minGradientNormAlongIterates.exists_eq f x hT
  exact ⟨i, hi, hiT, heq.symm.le.trans hmin⟩

end AcceleratedCubicNewtonQuadraticConvergenceEntry
