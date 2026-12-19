/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap01.Theorem_1_4_13
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Definition_5_0_23
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Definition_5_0_24
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Definition_5_1_1
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Lemma_5_1_4
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Lemma_5_1_5
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Theorem_5_1_5
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Theorem_5_1_12
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Theorem_5_1_13
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Theorem_5_1_9
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Theorem_5_2_2.Common
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Theorem_5_1_8
-- Declarations for this item will be appended below by the statement pipeline.

open scoped DikinEllipsoidNotation Gradient HessianLocalNorm NewtonDecrement
  SelfConcordantAuxiliaryFunction

noncomputable section

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

variable {dom : Set E} {Mf : NNReal} {f : E → ℝ}
variable [IsSelfConcordantOnWith dom Mf f]

section NewtonDecrementBounds

variable [FiniteDimensional ℝ E]
variable [HasPositiveDefiniteHessianOn dom f]

omit [FiniteDimensional ℝ E] [HasPositiveDefiniteHessianOn dom f] in
/-- Helper for Theorem 5.2.1: a minimizer on an open domain is stationary. -/
lemma gradient_eq_zero_at_selfconcordant_minimizer (hopen : IsOpen dom) (xStar : dom)
    (hmin : IsMinOn f dom (xStar : E)) :
    ∇ f (xStar : E) = 0 := by
  -- Convert the constrained minimizer into an ambient local minimizer on the open domain.
  have hlocal : IsLocalMin f (xStar : E) :=
    hmin.isLocalMin (hopen.mem_nhds xStar.2)
  exact isLocalMin_gradient_eq_zero hlocal

omit [FiniteDimensional ℝ E] [HasPositiveDefiniteHessianOn dom f] in
/-- Helper for Theorem 5.2.1: the minimizer-distance hypothesis also forces `M_f` to be
strictly positive. -/
lemma mf_pos_of_minimizerDistance_lt_inv {x : E} (xStar : dom)
    (hr : ‖x - xStar‖[f; x] < 1 / (Mf : ℝ)) :
    0 < (Mf : ℝ) := by
  -- The local norm is nonnegative, so `Mf = 0` would make the strict bound impossible.
  by_contra hMf
  have hMf_nonneg : 0 ≤ (Mf : ℝ) := by
    exact_mod_cast Mf.2
  have hMf_eq_zero : (Mf : ℝ) = 0 := le_antisymm (le_of_not_gt hMf) hMf_nonneg
  have hr_nonneg : 0 ≤ ‖x - xStar‖[f; x] := hessianLocalNorm_nonneg f x (x - xStar)
  have hlt0 : ‖x - xStar‖[f; x] < 0 := by
    simpa [hMf_eq_zero] using hr
  linarith

omit [FiniteDimensional ℝ E] [HasPositiveDefiniteHessianOn dom f] in
/-- Helper for Theorem 5.2.1: convexity at the base point `x` makes the linear Taylor term toward
the minimizer nonpositive. -/
lemma minimizer_linear_term_nonpos
    (hself : IsSelfConcordantOnWith dom Mf f)
    {x : E} (xStar : dom) (hx : x ∈ dom) (hmin : IsMinOn f dom (xStar : E)) :
    inner ℝ (∇ f x) (xStar - x) ≤ 0 := by
  have hdiff : DifferentiableAt ℝ f x := by
    -- The Chapter 5 `C³` owner gives an ambient derivative at each interior point.
    exact
      (hself.contDiffOn.contDiffAt (hself.isOpen_domain.mem_nhds hx)).differentiableAt
        (by norm_num : (3 : WithTop ℕ∞) ≠ 0)
  have hgrad :
      gradientWithin f dom x = ∇ f x := by
    -- On the open domain, the within-gradient agrees with the ambient gradient.
    rw [gradientWithin, gradient]
    congr
    exact fderivWithin_eq_fderiv (hself.isOpen_domain.uniqueDiffWithinAt hx) hdiff
  have hsupport :
      f xStar ≥ f x + inner ℝ (∇ f x) (xStar - x) := by
    simpa [hgrad] using
      hself.convexOn.lower_tangent_plane x hx hdiff.differentiableWithinAt (xStar : E) xStar.2
  have hmin_value : f xStar ≤ f x := (isMinOn_iff.mp hmin) x hx
  linarith

/-- Helper for Theorem 5.2.1: the gradient pairing is controlled by the Newton decrement times
the local Hessian norm at `x`. -/
lemma gradient_inner_le_newton_decrement_mul_local_norm
    {x : E} (xStar : dom) (hx : x ∈ dom) :
    inner ℝ (∇ f x) (x - xStar) ≤ λ[f; x | hx] * ‖x - xStar‖[f; x] := by
  have he := selfConcordant_gradientPairing_le_dualLocalNorm_mul_baseDistance
    (g := f) (z := (xStar : E)) hx
  simpa only [← neg_sub (xStar : E) x, hessianLocalNorm_neg] using he

/-- Helper for Theorem 5.2.1: the source lower-pairing estimate toward the minimizer reduces the
upper half of `(5.2.4)` to explicit scalar algebra. -/
lemma gradient_pairing_lower_bound_to_minimizer
    {x : E} (xStar : dom) (hx : x ∈ dom) (hmin : IsMinOn f dom (xStar : E))
    (hlambda : λ[f; x | hx] < 1 / (Mf : ℝ)) :
    let r := ‖x - xStar‖[f; x]
    r ^ (2 : ℕ) / (1 + (Mf : ℝ) * r) ≤ inner ℝ (∇ f x) (x - xStar) := by
  let r := ‖x - xStar‖[f; x]
  -- Route correction: specialize the source segment-FTC lower bound at `α = 1` and use
  -- stationarity of the minimizer to rewrite the resulting gradient increment.
  have _ := hlambda
  have hgrad0 : ∇ f (xStar : E) = 0 :=
    gradient_eq_zero_at_selfconcordant_minimizer
      (dom := dom) (f := f) (inferInstance : IsSelfConcordantOnWith dom Mf f).isOpen_domain
      xStar hmin
  have hdist_symm : ‖(xStar : E) - x‖[f; x] = r := by
    -- Rewrite the reversed displacement as the negation of `x - xStar`.
    have hz : (xStar : E) - x = -(x - xStar) := by
      abel
    rw [hz, hessianLocalNorm_neg]
  have hpoint : x + (1 : ℝ) • ((xStar : E) - x) = (xStar : E) := by
    simp [sub_eq_add_neg]
  have hseg :
      inner ℝ (∇ f (x + (1 : ℝ) • ((xStar : E) - x)) - ∇ f x) ((xStar : E) - x) ≥
        (1 : ℝ) * ‖(xStar : E) - x‖[f; x] ^ (2 : ℕ) /
          (1 + (1 : ℝ) * (Mf : ℝ) * ‖(xStar : E) - x‖[f; x]) := by
    have hp : Mf ≠ 0 := (mf_pos_of_newtonDecrement_lt_inv (Mf := Mf) hx hlambda).ne'
    simpa only [one_mul, mul_assoc] using
      selfConcordant_segmentGradientIncrementLowerBoundAtBase
        (g := f) hp hx xStar.2 (u := 1) zero_le_one le_rfl
  have hseg' :
      r ^ (2 : ℕ) / (1 + (Mf : ℝ) * r) ≤
        inner ℝ (∇ f (xStar : E) - ∇ f x) ((xStar : E) - x) := by
    simpa [hpoint, hdist_symm, r, one_mul, mul_assoc, mul_left_comm, mul_comm] using hseg
  calc
    r ^ (2 : ℕ) / (1 + (Mf : ℝ) * r) ≤
        inner ℝ (∇ f (xStar : E) - ∇ f x) ((xStar : E) - x) := hseg'
    _ = inner ℝ (∇ f x) (x - xStar) := by
      rw [hgrad0, zero_sub]
      have hz : (xStar : E) - x = -((x : E) - xStar) := by
        abel
      rw [hz, inner_neg_left, inner_neg_right]
      simp

variable [hc : Fact (ClosedConvexFunction (fenchelPrimalExtension dom f))]

omit [FiniteDimensional ℝ E] [HasPositiveDefiniteHessianOn dom f] in
/-- Helper for Theorem 5.2.1: under the local minimizer-distance hypothesis `r_*(x) < 1 / M_f`,
the lower side of `(5.2.5)` is the direct Dikin-local Taylor lower bound at the minimizer.
-/
lemma suboptimality_lower_bound_of_minimizerDistance_lt_inv
    {x : E} (xStar : dom) (hx : x ∈ dom) (hmin : IsMinOn f dom (xStar : E))
    (hr : ‖x - xStar‖[f; (xStar : E)] < 1 / (Mf : ℝ)) :
    let r := ‖x - xStar‖[f; (xStar : E)]
    let tω := selfConcordantOmegaArg Mf r
      (neg_one_lt_mf_mul_of_nonneg (hessianLocalNorm_nonneg f (xStar : E) (x - xStar)))
    ω tω ≤ (Mf : ℝ) ^ (2 : ℕ) * (f x - f xStar) := by
  have hself := (inferInstance : IsSelfConcordantOnWith dom Mf f)
  have hgrad := gradient_eq_zero_at_selfconcordant_minimizer hself.isOpen_domain xStar hmin
  have hm : 0 < (Mf : ℝ) := by
    by_contra! h
    have he : (Mf : ℝ) = 0 := le_antisymm h (by positivity)
    rw [he, div_zero] at hr
    exact (hessianLocalNorm_nonneg _ _ _).not_gt hr
  have hmem := (mem_openDikinEllipsoid_iff f (xStar : E) x _).mpr hr
  have hv := hself.taylor_lower_bound_with_selfConcordantOmega_of_mem_openDikinEllipsoid xStar.2 hmem
  have hne : Mf ≠ 0 := (NNReal.coe_pos.mp hm).ne'
  dsimp only at hv ⊢
  rw [hgrad, inner_zero_left, add_zero, dif_neg hne] at hv
  have h := mul_le_mul_of_nonneg_left hv (sq_nonneg (Mf : ℝ))
  rw [mul_add, ← mul_assoc _ (1 / _), mul_one_div_cancel (by positivity), one_mul] at h
  linarith only [h]

omit [FiniteDimensional ℝ E] [HasPositiveDefiniteHessianOn dom f] in
/-- Helper for Theorem 5.2.1: under the local minimizer-distance hypothesis `r_*(x) < 1 / M_f`,
the upper bound follows by Taylor expansion at the stationary minimizer. -/
lemma suboptimality_upper_bound_of_minimizerDistance_lt_inv
    {x : E} (xStar : dom) (hx : x ∈ dom) (hmin : IsMinOn f dom (xStar : E))
    (hr : ‖x - xStar‖[f; (xStar : E)] < 1 / (Mf : ℝ)) :
    let r := ‖x - xStar‖[f; (xStar : E)]
    let τω := selfConcordantOmegaStarArg Mf r (mf_mul_lt_one_of_lt_inv hr)
    (Mf : ℝ) ^ (2 : ℕ) * (f x - f xStar) ≤ ω_* τω := by
  have hself := (inferInstance : IsSelfConcordantOnWith dom Mf f)
  have hgrad := gradient_eq_zero_at_selfconcordant_minimizer hself.isOpen_domain xStar hmin
  have hm : 0 < (Mf : ℝ) := by
    by_contra! h
    have he : (Mf : ℝ) = 0 := le_antisymm h (by positivity)
    rw [he, div_zero] at hr
    exact (hessianLocalNorm_nonneg _ _ _).not_gt hr
  have hmem := (mem_openDikinEllipsoid_iff f (xStar : E) x _).mpr hr
  have hv := hself.localNorm_taylor_upper_bound_with_selfConcordantOmegaStar xStar.2 hmem
  dsimp only at hv ⊢
  rw [hgrad, inner_zero_left, add_zero] at hv
  have h := mul_le_mul_of_nonneg_left hv (sq_nonneg (Mf : ℝ))
  rw [mul_add, ← mul_assoc _ (1 / _), mul_one_div_cancel (by positivity), one_mul] at h
  linarith only [h]

/-- Helper for Theorem 5.2.1: once the minimizer pairing lower bound is available, the upper
distance bound in `(5.2.4)` is a scalar consequence of the Cauchy adapter. -/
lemma omega_prime_star_upper_from_pairing_lower
    {x : E} (xStar : dom) (hx : x ∈ dom) (hmin : IsMinOn f dom (xStar : E))
    (hlambda : λ[f; x | hx] < 1 / (Mf : ℝ)) :
    let τω := NewtonDecrement.omegaStarArgOfPosDefMem Mf f x hx hlambda
    (Mf : ℝ) * ‖x - xStar‖[f; x] ≤ ω'_* τω := by
  let r := ‖x - xStar‖[f; x]
  let τω := NewtonDecrement.omegaStarArgOfPosDefMem Mf f x hx hlambda
  let τ : ℝ := (Mf : ℝ) * λ[f; x | hx]
  let s : ℝ := (Mf : ℝ) * r
  have hMf_pos : 0 < (Mf : ℝ) :=
    mf_pos_of_newtonDecrement_lt_inv (Mf := Mf) (f := f) hx hlambda
  have hMf_nonneg : 0 ≤ (Mf : ℝ) := hMf_pos.le
  have hr_nonneg : 0 ≤ r := by
    simpa [r] using hessianLocalNorm_nonneg f x (x - xStar)
  by_cases hr_zero : r = 0
  · -- The zero-distance case is immediate because `ω'_*` is nonnegative on `[0, 1)`.
    have hτ_lt_one : τ < 1 := by
      simpa [τω, τ] using τω.property
    have hτ_nonneg : 0 ≤ τ := by
      have hnd_nonneg : 0 ≤ λ[f; x | hx] := NewtonDecrement.ofPosDefMem_nonneg f x hx
      dsimp [τ]
      exact mul_nonneg hMf_nonneg hnd_nonneg
    have hτ_arg_nonneg : 0 ≤ (τω : ℝ) := by
      simpa [τω, τ] using hτ_nonneg
    have hnonneg : 0 ≤ ω'_* τω := by
      exact selfConcordantOmegaPrimeStar_nonneg hτ_arg_nonneg hτ_lt_one
    simpa [r, s, hr_zero, τω, τ, selfConcordantOmegaPrimeStar_apply] using hnonneg
  · have hr_pos : 0 < r := lt_of_le_of_ne hr_nonneg (by simpa [eq_comm] using hr_zero)
    have hpair_lower :
        r ^ (2 : ℕ) / (1 + (Mf : ℝ) * r) ≤ inner ℝ (∇ f x) (x - xStar) := by
      simpa [r] using
        gradient_pairing_lower_bound_to_minimizer
          (Mf := Mf) (f := f) xStar hx hmin hlambda
    have hpair_upper :
        inner ℝ (∇ f x) (x - xStar) ≤ λ[f; x | hx] * r := by
      simpa [r] using
        gradient_inner_le_newton_decrement_mul_local_norm
          (f := f) xStar hx
    have hpair :
        r ^ (2 : ℕ) / (1 + (Mf : ℝ) * r) ≤ λ[f; x | hx] * r :=
      le_trans hpair_lower hpair_upper
    have hden_pos : 0 < 1 + (Mf : ℝ) * r := by positivity
    have hscaled_frac : s / (1 + s) ≤ τ := by
      -- Divide the pairing inequality by the positive local distance, then rescale by `M_f`.
      have hdiv : r / (1 + (Mf : ℝ) * r) ≤ λ[f; x | hx] := by
        have htmp : r ≤ λ[f; x | hx] * (1 + (Mf : ℝ) * r) := by
          have hpair' : r ^ (2 : ℕ) ≤ λ[f; x | hx] * r * (1 + (Mf : ℝ) * r) := by
            exact (div_le_iff₀ hden_pos).1 hpair
          exact (mul_le_mul_iff_of_pos_left hr_pos).1 <| by
            simpa [pow_two, mul_assoc, mul_left_comm, mul_comm] using hpair'
        exact (div_le_iff₀ hden_pos).2 htmp
      have hmul :=
        mul_le_mul_of_nonneg_left hdiv hMf_nonneg
      simpa [s, τ, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hmul
    have hτ_lt_one : τ < 1 := by
      simpa [τω, τ] using τω.property
    have hτ_denom_pos : 0 < 1 - τ := by
      linarith
    have hs_nonneg : 0 ≤ s := by
      exact mul_nonneg hMf_nonneg hr_nonneg
    have hωprime :
        ω'_* τω = τ / (1 - τ) := by
      rw [selfConcordantOmegaPrimeStar_apply]
      simp [τω, τ]
    have hs_mul : s * (1 - τ) ≤ τ := by
      have htmp : s ≤ τ * (1 + s) := by
        exact (div_le_iff₀ (by positivity)).1 hscaled_frac
      nlinarith
    have hs_le : s ≤ τ / (1 - τ) := by
      exact (le_div_iff₀ hτ_denom_pos).2 <| by
        simpa [s, τ, mul_assoc, mul_left_comm, mul_comm] using hs_mul
    calc
      (Mf : ℝ) * ‖x - xStar‖[f; x] = s := by rfl
      _ ≤ τ / (1 - τ) := hs_le
      _ = ω'_* τω := hωprime.symm

-- Proof sketch: apply the lower and upper self-concordant value bounds at the minimizer `xStar`.
-- The lower bound comes from Theorem 5.1.12, while the upper bound is the minimizer estimate from
-- Theorem 5.1.13 specialized to the Newton decrement at `x`.
/-- Theorem 5.2.1: if `xStar` minimizes a self-concordant function `f` on `dom` and the Newton
decrement at `x` is smaller than `1 / M_f`, then the scaled suboptimality
`M_f^2 (f x - f xStar)` lies between `ω(M_f λ_f(x))` and `ω_*(M_f λ_f(x))`. This is the textbook
inequality `(5.2.3)`. -/
theorem selfConcordant_suboptimality_bounds_of_newtonDecrement_lt_inv
    {x : E} (xStar : dom) (hx : x ∈ dom) (hmin : IsMinOn f dom (xStar : E))
    (hlambda : λ[f; x | hx] < 1 / (Mf : ℝ)) :
    let tω := NewtonDecrement.omegaArgOfPosDefMem Mf f x hx
    let τω := NewtonDecrement.omegaStarArgOfPosDefMem Mf f x hx hlambda
    ω tω ≤ (Mf : ℝ) ^ (2 : ℕ) * (f x - f xStar) ∧
      (Mf : ℝ) ^ (2 : ℕ) * (f x - f xStar) ≤ ω_* τω := by
  dsimp
  have hMf_pos : 0 < (Mf : ℝ) :=
    mf_pos_of_newtonDecrement_lt_inv (Mf := Mf) (f := f) hx hlambda
  have hMf_ne : (Mf : ℝ) ≠ 0 := ne_of_gt hMf_pos
  have hMf_eq_zero : ¬ Mf = 0 := by
    intro hMf0
    exact hMf_ne (by exact_mod_cast hMf0)
  have hgrad0 : ∇ f (xStar : E) = 0 :=
    gradient_eq_zero_at_selfconcordant_minimizer
      (dom := dom) (f := f) (inferInstance : IsSelfConcordantOnWith dom Mf f).isOpen_domain
      xStar hmin
  constructor
  · -- Collapse the Taylor model at the minimizer and identify the dual local norm with `λ_f(x)`.
    have hlower_raw :=
      (selfConcordant_value_bounds_of_dualLocalNorm_gradient_sub
        (Mf := Mf) (f := f) (x := (xStar : E)) (y := x) xStar.2 hx).1
    have hlower :
        f x ≥
          f xStar +
            (1 / (Mf : ℝ) ^ (2 : ℕ)) *
              ω (NewtonDecrement.omegaArgOfPosDefMem Mf f x hx) := by
      simpa [firstOrderTaylorModelAt_apply, hgrad0, hMf_eq_zero,
        NewtonDecrement.omegaArgOfPosDefMem] using hlower_raw
    have hgap :
        (1 / (Mf : ℝ) ^ (2 : ℕ)) * ω (NewtonDecrement.omegaArgOfPosDefMem Mf f x hx) ≤
          f x - f xStar := by
      linarith
    have hmul :=
      mul_le_mul_of_nonneg_left hgap (show 0 ≤ (Mf : ℝ) ^ (2 : ℕ) by positivity)
    simpa [div_eq_mul_inv, mul_assoc, hMf_ne, inv_mul_cancel₀, mul_comm, mul_left_comm] using hmul
  · -- Transfer the theorem-5.1.13 `ω_*` bound from its chosen minimizer to `xStar`.
    have hupper :=
      suboptimality_upper_bound_at_minimizer_of_newtonDecrement_lt_inv
        (Mf := Mf) (f := f) xStar hx hmin hlambda
    have hmul :=
      mul_le_mul_of_nonneg_left hupper (show 0 ≤ (Mf : ℝ) ^ (2 : ℕ) by positivity)
    simpa [div_eq_mul_inv, mul_assoc, hMf_ne, inv_mul_cancel₀, mul_comm, mul_left_comm] using hmul

/-- Helper for Theorem 5.2.1: if a nonnegative scalar lies strictly below `ω'(t)`, then its
`ω_*` value is strictly below `ω(t)`. -/
lemma omegaStar_lt_omega_of_lt_omegaDeriv
    {tω : Set.Ioi (-1 : ℝ)} {τω : Set.Iio (1 : ℝ)}
    (htω_nonneg : 0 ≤ (tω : ℝ)) (hτω_nonneg : 0 ≤ (τω : ℝ))
    (hτω_lt : (τω : ℝ) < ω' tω) :
    ω_* τω < ω tω := by
  let x := (tω : ℝ)
  let y := (τω : ℝ)
  have hx : 0 ≤ x := htω_nonneg
  have hy : 0 ≤ y := hτω_nonneg
  have hlt : y < x / (1 + x) := hτω_lt
  have h₁ : x / (1 + x) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  calc
    _ ≤ y ^ 2 / (2 * (1 - y)) := omegaStarUpperBoundRaw hy (hlt.trans h₁)
    _ < (x / (1 + x)) ^ 2 / (2 * (1 - x / (1 + x))) := by
      refine lt_of_lt_of_le ((div_lt_div_iff_of_pos_right (by linarith : 0 < 2 * (1 - y))).mpr
        (pow_lt_pow_left₀ hlt hy (by decide : (2 : ℕ) ≠ 0))) ?_
      · exact div_le_div_of_nonneg_left (by positivity) (by linarith) (by linarith)
    _ = x ^ 2 / (2 * (1 + x)) := by
      rw [show 1 - x / (1 + x) = 1 / (1 + x) by field_simp; ring]
      field_simp
    _ ≤ x ^ 2 / (2 * (1 + (2 / 3 : ℝ) * x)) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
    _ ≤ _ := omegaIntermediateLowerBoundRaw hx

/-- Bound the gradient by integrating the Hessian along the segment to the minimizer. -/
lemma omega_prime_lower_from_minimizer_transport
    {x : E} (xStar : dom) (hx : x ∈ dom) (hmin : IsMinOn f dom (xStar : E))
    (hlambda : λ[f; x | hx] < 1 / (Mf : ℝ)) :
    let tω := NewtonDecrement.omegaArgOfPosDefMem Mf f x hx
    ω' tω ≤ (Mf : ℝ) * ‖x - xStar‖[f; x] := by
  let d := (xStar : E) - x
  let r := ‖d‖[f; x]
  let z := λ[f; x | hx]
  let a := (Mf : ℝ) * r
  have hm := mf_pos_of_newtonDecrement_lt_inv (Mf := Mf) hx hlambda
  let M := Units.mk0 Mf hm.ne'
  letI : IsSelfConcordantOnWith dom (M : NNReal) f := (inferInstance : IsSelfConcordantOnWith dom Mf f)
  have hm' : 0 < (Mf : ℝ) := NNReal.coe_pos.mpr hm
  have hz : 0 ≤ z := NewtonDecrement.ofPosDefMem_nonneg f x hx
  have hr : 0 ≤ r := hessianLocalNorm_nonneg _ _ _
  have ha : 0 ≤ a := mul_nonneg hm'.le hr
  have hs : ‖x - xStar‖[f; x] = r := by
    unfold r d
    rw [← neg_sub x (xStar : E), hessianLocalNorm_neg]
  rw [hs]
  change (Mf : ℝ) * z / (1 + (Mf : ℝ) * z) ≤ a
  rw [div_le_iff₀ (by positivity)]
  by_cases hu : 1 ≤ a
  · nlinarith [mul_nonneg hm'.le hz]
  have ha' := lt_of_not_ge hu
  rcases hz.eq_or_lt with hzero | hp
  · rw [← hzero]; simpa using ha
  have hself := (inferInstance : IsSelfConcordantOnWith dom Mf f)
  have hgrad := gradient_eq_zero_at_selfconcordant_minimizer hself.isOpen_domain xStar hmin
  have hmem : (xStar : E) ∈ W⁰[f; x](1 / (Mf : ℝ)) := by
    rw [mem_openDikinEllipsoid_iff, lt_div_iff₀ hm', mul_comm]
    exact ha'
  let H := hessian f x
  let G := ∫ t in (0 : ℝ)..1, hessian f (x + t • d)
  let v := H.inverse (∇ f x)
  have hdet : H.det ≠ 0 := HasPositiveDefiniteHessianOn.hessian_det_ne_zero_of_mem hx
  have hHv : H v = ∇ f x :=
    (hessian_isInvertible_of_det_ne_zero hdet).self_apply_inverse _
  have hv : ‖v‖[f; x] = z ∧ inner ℝ (∇ f x) v = z ^ 2 :=
    endpoint_inverse_residual_witness_localNorm_eq_dual_and_pairing_ofDetNeZero
      (Mf := M) (f := f) hx hdet _
  have hG : inner ℝ v (G d) = -(z ^ 2) := by
    rw [real_inner_comm]
    have h := gradient_difference_pairing_eq_average_hessian_step
      (Mf := M) (u := v) hself hx xStar.2
    rw [hgrad, zero_sub, inner_neg_left, hv.2] at h
    exact h.symm
  have hH : - (z * r) ≤ inner ℝ v (H d) := by
    have he : inner ℝ v (H d) = inner ℝ (H v) d := by
      simpa [real_inner_comm] using (hself.hessian_isPositive hx).isSymmetric d v
    rw [he, hHv]
    have hl : |inner ℝ (∇ f x) d| ≤ z * r :=
      abs_toDual_apply_le_dualLocalNorm_mul_hessianLocalNorm
        (Mf := M) (f := f) hx hdet
    exact (abs_le.mp hl).1
  have he : |inner ℝ v ((H - G) d)| ≤ a / (1 - a) * ‖v‖[f; x] * r :=
    average_hessian_residual_pairing_bound (Mf := M) (f := f) hx hmem
  rw [hv.1, ContinuousLinearMap.sub_apply, inner_sub_right, hG] at he
  have hb : z * (1 - a) ≤ r := by
    have hineq : z ^ 2 - z * r ≤ a / (1 - a) * z * r := by
      linarith only [hH, (abs_le.mp he).2]
    have hpos : 0 < 1 - a := by linarith
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hpos] at hineq
    apply le_of_mul_le_mul_left _ hp
    linarith only [hineq]
  have hma : (Mf : ℝ) * r = a := rfl
  linarith only [hma, mul_le_mul_of_nonneg_left hb hm'.le]

-- Proof sketch: combine the gradient-pairing comparison from Theorem 5.1.8 with the Hessian
-- transport estimate from Corollary 5.1.5 to compare the minimizer distance
-- `‖x - xStar‖_x` to the Newton decrement `λ_f(x)`, then rewrite the resulting scalar bounds in
-- terms of `ω'` and `ω'_*`.
/-- The local minimizer distance `‖x - xStar‖_x` satisfies the textbook two-sided estimate
`(5.2.4)` in terms of the Newton decrement `λ_f(x)`. -/
theorem selfConcordant_minimizerDistance_bounds_of_newtonDecrement_lt_inv
    {x : E} (xStar : dom) (hx : x ∈ dom) (hmin : IsMinOn f dom (xStar : E))
    (hlambda : λ[f; x | hx] < 1 / (Mf : ℝ)) :
    let tω := NewtonDecrement.omegaArgOfPosDefMem Mf f x hx
    let τω := NewtonDecrement.omegaStarArgOfPosDefMem Mf f x hx hlambda
    ω' tω ≤ (Mf : ℝ) * ‖x - xStar‖[f; x] ∧
      (Mf : ℝ) * ‖x - xStar‖[f; x] ≤ ω'_* τω := by
  dsimp
  constructor
  · -- Project the Newton-decrement transport estimate from the dedicated minimizer-side helper.
    simpa using
      omega_prime_lower_from_minimizer_transport
        (Mf := Mf) (f := f) xStar hx hmin hlambda
  · -- The upper endpoint follows from the pairing lower bound plus the local Cauchy adapter.
    simpa using
      omega_prime_star_upper_from_pairing_lower
        (Mf := Mf) (f := f) xStar hx hmin hlambda

end NewtonDecrementBounds

-- Both Taylor estimates use the fixed metric at the minimizer.

variable [Fact (ClosedConvexFunction (fenchelPrimalExtension dom f))]

/-- If the local distance from `x` to a minimizer `xStar` is smaller than `1 / M_f`, then the
scaled suboptimality is bounded between `ω(M_f r_*(x))` and `ω_*(M_f r_*(x))`, which is the
textbook inequality `(5.2.5)`. -/
theorem selfConcordant_suboptimality_bounds_of_minimizerDistance_lt_inv
    {x : E} (xStar : dom) (hx : x ∈ dom) (hmin : IsMinOn f dom (xStar : E))
    (hr : ‖x - xStar‖[f; (xStar : E)] < 1 / (Mf : ℝ)) :
    let r := ‖x - xStar‖[f; (xStar : E)]
    let tω := selfConcordantOmegaArg Mf r (by
      exact neg_one_lt_mf_mul_of_nonneg (by
        simpa [r] using hessianLocalNorm_nonneg f (xStar : E) (x - xStar)))
    let τω := selfConcordantOmegaStarArg Mf r (mf_mul_lt_one_of_lt_inv hr)
    ω tω ≤ (Mf : ℝ) ^ (2 : ℕ) * (f x - f xStar) ∧
      (Mf : ℝ) ^ (2 : ℕ) * (f x - f xStar) ≤ ω_* τω := by
  dsimp
  constructor
  · -- The lower endpoint is the direct Dikin-local Taylor lower bound under `hr`.
    simpa using
      suboptimality_lower_bound_of_minimizerDistance_lt_inv
        (Mf := Mf) (f := f) xStar hx hmin hr
  · -- The upper endpoint is the direct Taylor upper bound with the nonpositive linear term
    -- equal to zero at the minimizer.
    simpa using
      suboptimality_upper_bound_of_minimizerDistance_lt_inv
        (Mf := Mf) (f := f) xStar hx hmin hr

end
