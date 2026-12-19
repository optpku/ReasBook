/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Lemma_5_2_2
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Example_5_3_1_3
/-! # The weighted tail estimate in the original proof of Lemma 5.2.2 -/

noncomputable section
open Set Filter
open scoped DikinEllipsoidNotation HessianLocalNorm Topology

namespace PathTail

def F (x : ℝ) := -Real.log x

theorem curvature {x : ℝ} (hx : x ∈ Ioi (0:ℝ)) :
    hessian F x = (1 / x^2 : ℝ) • (1 : ℝ →L[ℝ] ℝ) := by
  unfold F
  ext
  simpa [Real.inner_apply] using negLog_hessian_quadratic_form_eq (u := 1) hx

theorem pos : HasPositiveDefiniteHessianOn (Ioi 0) F := by
  refine ⟨?_, ?_⟩
  · intro x hx
    rw [curvature hx]
    exact ContinuousLinearMap.isPositive_one.smul_of_nonneg (by positivity)
  · intro x hx u hu
    change 0 < inner ℝ u (hessian (fun y : ℝ => -Real.log y) x u)
    rw [negLog_hessian_quadratic_form_eq hx]
    exact div_pos (sq_pos_of_ne_zero hu) (sq_pos_of_pos hx)

private theorem third :
    fderiv ℝ (hessian F) (1/2) (1/2-1) 1 = 8 := by
  have hd : HasDerivAt (fun x : ℝ => 1 / x^2) (-16) (1/2) := by
    have h := ((hasDerivAt_id' (1/2:ℝ)).pow 2).inv (by norm_num)
    norm_num at h
    simpa [one_div] using! h
  have he : hessian F =ᶠ[𝓝 (1/2)] (fun x : ℝ => (1 / x^2) • (1 : ℝ →L[ℝ] ℝ)) := by
    filter_upwards [lt_mem_nhds (by norm_num : (0:ℝ) < 1/2)] with x hx
    exact curvature hx
  rw [he.fderiv_eq, (hd.smul_const (1 : ℝ →L[ℝ] ℝ)).hasFDerivAt.fderiv]
  norm_num

/-- The old expression retains two inverse powers of the moving slack.
The scalar Hessian 1/x² makes the proposed comparison fail at t = τ = 1. -/
theorem not_weightedTailGapPrimitiveScaledCombinedPairingBoundAtZ :
    ¬ (∀ {dom : Set ℝ} {Mf : NNRealˣ} {F : ℝ → ℝ} [IsSelfConcordantOnWith dom (Mf : NNReal) F]
    [HasPositiveDefiniteHessianOn dom F] {x y u wz : ℝ}, x ∈ dom → y ∈ dom →
    y ∈ W⁰[F; x](1 / (Mf : ℝ)) → ∀ {τ t : ℝ},
    τ ∈ Icc (0:ℝ) 1 → t ∈ Icc (0:ℝ) τ →
    let r := ‖y - x‖[F; x]
    let a := (Mf : ℝ) * r
    let d := y - x
    let z := x + τ • d
    let p := x + t • d
    let K : ℝ →L[ℝ] ℝ :=
      a • (hessian F p - hessian F z) + (1 - t * a) • fderiv ℝ (hessian F) p d
    |(((1 - τ * a) * ((1 - t * a) ^ (2 : ℕ))⁻¹) * inner ℝ wz (K u))| ≤
      ((((1 - τ * a) * (2 * a)) * ((1 - t * a) ^ (2 : ℕ))⁻¹) * ‖wz‖[F; z]) *
        ‖u‖[F; x]) := by
  intro h
  letI := pos
  letI : IsSelfConcordantOnWith (Ioi 0) 1 F :=
    negLog_isSelfConcordantBarrierOnWith_nonnegativeRay.toIsStandardSelfConcordantOn
  have hn (x u : ℝ) (hx : 0 < x) : ‖u‖[F; x] = |u| / x :=
    ConvexAnalysis.negLog_hessianLocalNorm_eq_abs_div hx
  have hm : (1/2:ℝ) ∈ W⁰[F; 1](1 / ((1:NNRealˣ):ℝ)) := by
    rw [mem_openDikinEllipsoid_iff, hn _ _ (by norm_num : (0:ℝ) < 1)]
    norm_num
  have hc := h (Mf := 1) (u := 1) (wz := 1) (dom := Ioi 0) (F := F) (x := 1) (y := 1/2)
    (by norm_num) (by norm_num) hm (τ := 1) (t := 1) (by norm_num) (by norm_num)
  dsimp only at hc
  rw [show (1:ℝ) + (1:ℝ) • (1/2-1:ℝ) = 1/2 by norm_num,
    hn _ _ (by norm_num : (0:ℝ) < 1), hn _ _ (by norm_num : (0:ℝ) < 1/2), hn _ _ (by norm_num : (0:ℝ) < 1)] at hc
  simp only [sub_self, smul_zero, zero_add, smul_apply, third, Real.inner_apply] at hc
  norm_num at hc

end PathTail
