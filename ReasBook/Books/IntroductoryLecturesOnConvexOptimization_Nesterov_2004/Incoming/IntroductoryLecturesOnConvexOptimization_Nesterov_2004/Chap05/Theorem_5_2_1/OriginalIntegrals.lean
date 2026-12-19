/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Theorem_5_2_1

/-! # The scalar and segment estimates in the archived proof of Theorem 5.2.1 -/

open scoped Gradient HessianLocalNorm NewtonDecrement SelfConcordantAuxiliaryFunction Topology
open Set Filter

noncomputable section
namespace NewtonDecrement.Original

universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {dom : Set E} {Mf : NNReal} {f : E → ℝ}
variable [IsSelfConcordantOnWith dom Mf f]
variable [FiniteDimensional ℝ E] [HasPositiveDefiniteHessianOn dom f]

theorem sq_le_mul_of_quadratic_family
    {a b c : ℝ} (hb : 0 ≤ b)
    (hline : ∀ t : ℝ, 2 * t * a - t ^ (2 : ℕ) * b ≤ c) :
    a ^ (2 : ℕ) ≤ b * c := by
  exact _root_.sq_le_mul_of_quadratic_family hb hline

theorem integral_sq_div_eq_scaled_sq_div
    {r α : ℝ} (hα0 : 0 ≤ α) (hr0 : 0 ≤ r) :
    ∫ t in 0..α, r ^ (2 : ℕ) / (1 + t * (Mf : ℝ) * r) ^ (2 : ℕ) =
      α * r ^ (2 : ℕ) / (1 + α * (Mf : ℝ) * r) := by
  let F (t : ℝ) := t * r ^ 2 / (1 + t * (Mf : ℝ) * r)
  have ha (t : ℝ) (ht : t ∈ uIcc (0 : ℝ) α) : 0 < 1 + t * (Mf : ℝ) * r := by
    rw [uIcc_of_le hα0] at ht
    have h := ht.1
    positivity
  have hd (t : ℝ) (ht : t ∈ uIcc (0 : ℝ) α) :
      HasDerivAt F (r^2 / (1 + t * (Mf : ℝ) * r)^2) t := by
    have h := ha t ht
    have hu := ((hasDerivAt_id' t).mul_const (r^2)).div
      ((((hasDerivAt_id' t).mul_const (Mf : ℝ)).mul_const r).const_add 1) h.ne'
    convert hu using 1 <;> try rfl
    ring
  simpa [F] using intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (ContinuousOn.intervalIntegrable (by
      exact continuousOn_const.div (by fun_prop) (fun t ht => pow_ne_zero 2 (ha t ht).ne')))

theorem segment_gradient_increment_lower_bound_at_base
    {x y : E} (hx : x ∈ dom) (hy : y ∈ dom)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    let d := y - x
    let r := ‖d‖[f; x]
    inner ℝ (∇ f (x + α • d) - ∇ f x) d ≥
      α * r ^ (2 : ℕ) / (1 + α * (Mf : ℝ) * r) := by
  let d := y - x
  let r := ‖d‖[f; x]
  have h0 := (inferInstance : IsSelfConcordantOnWith dom Mf f)
  have h (b : ℝ) (hb : (Mf : ℝ) < b) :
      α * r^2 / (1 + α * b * r) ≤ inner ℝ (∇ f (x + α • d) - ∇ f x) d := by
    have hp : 0 < b := (NNReal.coe_nonneg _).trans_lt hb
    let c : NNReal := ⟨b,hp.le⟩
    haveI : IsSelfConcordantOnWith dom c f := h0.of_le hb.le
    have hc : c ≠ 0 := ne_of_gt (show 0 < c from hp)
    simpa only [d, r, c, NNReal.coe_mk, mul_assoc, ge_iff_le] using!
      selfConcordant_segmentGradientIncrementLowerBoundAtBase (g := f) hc hx hy hα0 hα1
  have hr : 0 ≤ r := hessianLocalNorm_nonneg _ _ _
  have hcont : ContinuousAt (fun b : ℝ => α * r^2 / (1 + α * b * r)) (Mf : ℝ) :=
    continuousAt_const.div (by fun_prop) (by positivity)
  exact le_of_tendsto (hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi _)))
    (eventually_mem_nhdsWithin.mono h)

omit [FiniteDimensional ℝ E] [HasPositiveDefiniteHessianOn dom f] in
theorem segment_scalar_integral_eq
    (hself : IsSelfConcordantOnWith dom Mf f)
    {x d : E} (hsegment : ∀ t ∈ Set.Icc (0 : ℝ) 1, x + t • d ∈ dom) :
    f (x + d) - f x = ∫ t in 0..1, inner ℝ (∇ f (x + t • d)) d := by
  let g (t : ℝ) := x + t • d
  have hs (t : ℝ) (ht : t ∈ uIcc (0:ℝ) 1) : ContDiffAt ℝ 3 f (g t) :=
    hself.contDiffOn.contDiffAt (hself.isOpen_domain.mem_nhds
      (hsegment t (by simpa [uIcc_of_le zero_le_one] using ht)))
  have hd (t : ℝ) (ht : t ∈ uIcc (0:ℝ) 1) :
      HasDerivAt (f ∘ g) (inner ℝ (∇ f (g t)) d) t := by
    have hg : HasDerivAt g d t := by
      simpa [g] using (((hasDerivAt_id' t).smul_const d).const_add x)
    have hu := (hs t ht).differentiableAt (by norm_num)
    rw [← hu.hasGradientAt.fderiv_apply]
    exact hu.hasFDerivAt.comp_hasDerivAt t hg
  have hc : ContinuousOn (fun t => inner ℝ (∇ f (g t)) d) (uIcc (0:ℝ) 1) := by
    intro t ht
    have hu := (hs t ht).continuousAt_fderiv (by norm_num)
    have h := hu.comp (show ContinuousAt g t by unfold g; fun_prop)
    have h' : ContinuousAt (fun s => (fderiv ℝ f (g s)) d) t :=
      h.clm_apply continuousAt_const
    have he (s : ℝ) (hs' : s ∈ uIcc (0:ℝ) 1) :
        inner ℝ (∇ f (g s)) d = (fderiv ℝ f (g s)) d :=
      ((hs s hs').differentiableAt (by norm_num)).hasGradientAt.fderiv_apply.symm
    exact h'.continuousWithinAt.congr he (he t ht)
  simpa [Function.comp_def, g] using
    (intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable).symm

omit [FiniteDimensional ℝ E] [HasPositiveDefiniteHessianOn dom f] in
theorem integral_mul_sq_div_eq_omega
    {r : ℝ} (hr0 : 0 ≤ r) (hMf_pos : 0 < (Mf : ℝ)) :
    let tω := selfConcordantOmegaArg Mf r (neg_one_lt_mf_mul_of_nonneg hr0)
    ∫ t in 0..1, t * r ^ (2 : ℕ) / (1 + t * (Mf : ℝ) * r) =
      (1 / ((Mf : ℝ) ^ (2 : ℕ))) * ω tω := by
  let F (t : ℝ) := ((Mf : ℝ) * r * t - Real.log (1 + t * (Mf : ℝ) * r)) / (Mf : ℝ)^2
  have ha (t : ℝ) (ht : t ∈ uIcc (0 : ℝ) 1) : 0 < 1 + t * (Mf : ℝ) * r := by
    rw [uIcc_of_le zero_le_one] at ht
    have h := ht.1
    positivity
  have hd (t : ℝ) (ht : t ∈ uIcc (0 : ℝ) 1) :
      HasDerivAt F (t * r^2 / (1 + t * (Mf : ℝ) * r)) t := by
    have h := ha t ht
    have hu := (((hasDerivAt_id' t).const_mul ((Mf : ℝ) * r)).sub
      (((((hasDerivAt_id' t).mul_const (Mf : ℝ)).mul_const r).const_add 1).log h.ne')).div_const
      ((Mf : ℝ)^2)
    convert hu using 1 <;> try rfl
    rw [eq_div_iff (pow_ne_zero 2 hMf_pos.ne'), div_mul_eq_mul_div,
      eq_sub_iff_add_eq, ← add_div, div_eq_iff h.ne']
    ring
  have hi : IntervalIntegrable (fun t => t * r^2 / (1 + t * (Mf : ℝ) * r))
      MeasureTheory.volume 0 1 :=
    ContinuousOn.intervalIntegrable <| ContinuousOn.div (by fun_prop) (by fun_prop)
      (fun t ht => (ha t ht).ne')
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi]
  simp [F, selfConcordantOmegaArg, selfConcordantOmega, div_eq_mul_inv, mul_comm]

omit [FiniteDimensional ℝ E] [HasPositiveDefiniteHessianOn dom f] in
theorem taylor_lower_bound_with_selfConcordantOmega_of_minimizerDistance_lt_inv
    (hself : IsSelfConcordantOnWith dom Mf f)
    {x : E} (xStar : dom) (hx : x ∈ dom)
    (hr : ‖x - xStar‖[f; x] < 1 / (Mf : ℝ)) :
    let r := ‖x - xStar‖[f; x]
    let tω := selfConcordantOmegaArg Mf r
      (neg_one_lt_mf_mul_of_nonneg (hessianLocalNorm_nonneg f x (x - xStar)))
    f xStar ≥
      f x + inner ℝ (∇ f x) (xStar - x) + (1 / (Mf : ℝ) ^ (2 : ℕ)) * ω tω := by
  have hm : Mf ≠ 0 := by
    intro he
    rw [he,NNReal.coe_zero,div_zero] at hr
    exact (hessianLocalNorm_nonneg _ _ _).not_gt hr
  have h := (hself.gradient_and_taylor_lower_bounds_of_mem hm hx xStar.2).2
  dsimp only at h ⊢
  rw [dif_neg hm] at h
  have he : ‖(xStar : E) - x‖[f; x] = ‖x - xStar‖[f; x] := by
    rw [← neg_sub x, hessianLocalNorm_neg]
  simpa only [he] using h

end NewtonDecrement.Original
