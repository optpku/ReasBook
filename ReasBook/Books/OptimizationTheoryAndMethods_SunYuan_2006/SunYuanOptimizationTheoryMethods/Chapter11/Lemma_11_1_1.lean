/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Convex.Segment
import SunYuanOptimizationTheoryMethods.Chapter01.Theorem_1_3_19
import SunYuanOptimizationTheoryMethods.Chapter02.Lemma_2_2_6
import SunYuanOptimizationTheoryMethods.Chapter02.Theorem_2_5_8
import SunYuanOptimizationTheoryMethods.Chapter03.Definition_3_5_1
import SunYuanOptimizationTheoryMethods.Chapter05.Lemma_5_7_6
import SunYuanOptimizationTheoryMethods.Chapter11.Definition_11_1_extra_2

noncomputable section

open scoped Gradient

section Chapter11Lemma111

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

-- Domain sampling for this item:
-- * primary domain: feasible-point Armijo decrease estimates in real-Hilbert-space smooth
--   constrained optimization
-- * owner abstractions inspected: `Metric.infDist`, `IsFeasiblePointArmijoStep`,
--   `HasHessianUpperBoundOn`, `lineTaylorFormula_withIntegralHessianRemainder`, and the
--   Chapter 3 Hessian owner `hessianAt`
-- * layer triage:
--   - `Metric.infDist x Xᶜ`: canonical distance owner for the source quantity `Γ(x)`
--   - `feasiblePointArmijoHessianBound`: source-facing scalar quantity for Lemma 11.1.1,
--     built from the canonical Hessian owner `hessianAt`
--   - `feasiblePointArmijoHessianBound_hasHessianUpperBoundOn`: bridge/view from the source
--     maximum to the canonical Chapter 1 setwise Hessian-bound owner
--   - the two decrease theorems: source-facing statements built on the Chapter 11 Armijo owner
-- * primitive data vs. derived API:
--   - primitive/source data: the Armijo step, the doubled-step feasibility branch, an open
--     set containing the traced segment from `xk` to `xk + (2 * α) • d`, and `ContDiffOn ℝ 2 f`
--     there
--   - derived API: the scalar source maximum `feasiblePointArmijoHessianBound f xk d α`,
--     expressed through the canonical owner `hessianAt`, together with the induced Chapter 1
--     setwise Hessian upper bound on the traced segment

/-- The source scalar bound obtained by taking the supremum of
`‖hessianAt f (xk + (t * α) • d)‖` for `t ∈ [0, 2]`, equivalently of
`‖hessianAt f (xk + s • d)‖` for `s ∈ [0, 2 * α]`. Under the regularity hypotheses in the
theorems below, this agrees with the textbook Hessian maximum along the traced segment from `xk`
to `xk + (2 * α) • d`. -/
def feasiblePointArmijoHessianBound
    (f : E → ℝ) (xk d : E) (α : ℝ) : ℝ :=
  sSup ((fun t : ℝ ↦ ‖hessianAt f (xk + (t * α) • d)‖) '' Set.Icc (0 : ℝ) 2)

/-- Helper for Chapter11 Lemma 11.1.1: every traced point `xk + (t * α) • d` with `t ∈ [0, 2]`
lies on the doubled-step segment, hence belongs to the ambient `C²` domain. -/
lemma tracePoint_mem_domain
    (xk d : E) (α : ℝ) {D : Set E}
    (h_segment : segment ℝ xk (xk + (2 * α) • d) ⊆ D)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 2) :
    xk + (t * α) • d ∈ D := by
  have ht_half : t / 2 ∈ Set.Icc (0 : ℝ) 1 := by
    constructor
    · nlinarith [ht.1]
    · nlinarith [ht.2]
  -- Reparameterize the traced point as a point on the segment to the doubled trial point.
  have hline :
      AffineMap.lineMap xk (xk + (2 * α) • d) (t / 2) ∈
        segment ℝ xk (xk + (2 * α) • d) :=
    lineMap_mem_segment ℝ xk (xk + (2 * α) • d) ht_half
  have hrewrite :
      AffineMap.lineMap xk (xk + (2 * α) • d) (t / 2) = xk + (t * α) • d := by
    simp [AffineMap.lineMap_apply_module', smul_smul, mul_assoc, mul_left_comm, mul_comm,
      sub_eq_add_neg, add_assoc, add_left_comm, add_comm]
    ring
  apply h_segment
  rw [hrewrite] at hline
  exact hline

/-- Helper for Chapter11 Lemma 11.1.1: a `C²` point of `f` has a continuous derivative field
`x ↦ fderiv ℝ (gradient f) x` at that point. -/
private lemma continuousAt_gradientFDeriv_of_contDiffAt
    {f : E → ℝ} {x : E}
    (hC2 : ContDiffAt ℝ 2 f x) :
    ContinuousAt (fderiv ℝ (gradient f)) x := by
  have hfderivContDiffAt : ContDiffAt ℝ 1 (fderiv ℝ f) x :=
    hC2.fderiv_right_succ
  have hgradContDiffAt :
      ContDiffAt ℝ 1 (((InnerProductSpace.toDual ℝ E).symm) ∘ (fderiv ℝ f)) x := by
    exact
      (LinearIsometryEquiv.contDiff ((InnerProductSpace.toDual ℝ E).symm)).contDiffAt.comp x
        hfderivContDiffAt
  have hgradC1 : ContDiffAt ℝ 1 (gradient f) x := by
    change ContDiffAt ℝ 1 (((InnerProductSpace.toDual ℝ E).symm) ∘ (fderiv ℝ f)) x
    exact hgradContDiffAt
  exact hgradC1.continuousAt_fderiv one_ne_zero

/-- `feasiblePointArmijoHessianBound f xk d α` is the source maximum
`max_(0 ≤ t ≤ 2) ‖∇² f(xk + t α d)‖₂`, expressed through the canonical owner `hessianAt`. -/
theorem feasiblePointArmijoHessianBound_isGreatest
    (f : E → ℝ) (xk d : E) (α : ℝ) {D : Set E}
    (hD : IsOpen D)
    (h_segment : segment ℝ xk (xk + (2 * α) • d) ⊆ D)
    (hC2 : ContDiffOn ℝ 2 f D) :
    IsGreatest ((fun t : ℝ ↦ ‖hessianAt f (xk + (t * α) • d)‖) '' Set.Icc (0 : ℝ) 2)
      (feasiblePointArmijoHessianBound f xk d α) := by
  let g : ℝ → ℝ := fun t ↦ ‖hessianAt f (xk + (t * α) • d)‖
  let S : Set ℝ := g '' Set.Icc (0 : ℝ) 2
  have hpath : Continuous fun t : ℝ ↦ xk + (t * α) • d := by
    continuity
  have hcont : ContinuousOn g (Set.Icc (0 : ℝ) 2) := by
    intro t ht
    let φ : ℝ → E := fun s ↦ xk + (s * α) • d
    have hz : xk + (t * α) • d ∈ D :=
      tracePoint_mem_domain xk d α h_segment ht
    -- Compose the traced path with the continuity of the Hessian operator norm on `D`.
    have hnorm_cont :
        ContinuousAt (fun z : E ↦ ‖hessianAt f z‖) (φ t) := by
      have hC2t : ContDiffAt ℝ 2 f (xk + (t * α) • d) :=
        hC2.contDiffAt (hD.mem_nhds hz)
      simpa [hessianAt] using (continuousAt_gradientFDeriv_of_contDiffAt hC2t).norm
    have hφAt : ContinuousAt φ t := by
      simpa [φ] using hpath.continuousAt
    change ContinuousWithinAt (((fun z : E ↦ ‖hessianAt f z‖) ∘ φ)) (Set.Icc (0 : ℝ) 2) t
    exact (ContinuousAt.comp hnorm_cont hφAt).continuousWithinAt
  have hImageCompact : IsCompact S := by
    simpa [S] using isCompact_Icc.image_of_continuousOn hcont
  have hImageNonempty : S.Nonempty := by
    refine ⟨g 0, ?_⟩
    refine ⟨0, ?_, rfl⟩
    simp
  obtain ⟨M, hMGreatest⟩ := hImageCompact.exists_isGreatest hImageNonempty
  have hBound_eq : feasiblePointArmijoHessianBound f xk d α = M := by
    apply le_antisymm
    · simpa [feasiblePointArmijoHessianBound, S, g] using csSup_le hImageNonempty hMGreatest.2
    · simpa [feasiblePointArmijoHessianBound, S, g] using
        le_csSup hImageCompact.bddAbove hMGreatest.1
  simpa [hBound_eq] using hMGreatest

/-- If the doubled-step segment from `xk` to `xk + (2 * α) • d` lies in an open `C²` domain for
`f`, then the source maximum `feasiblePointArmijoHessianBound f xk d α` induces the canonical
Chapter 1 setwise Hessian upper bound on the traced set `xk + (t * α) • d`, `t ∈ [0, 2]`. -/
theorem feasiblePointArmijoHessianBound_hasHessianUpperBoundOn
    (f : E → ℝ) (xk d : E) (α : ℝ) {D : Set E}
    (hD : IsOpen D)
    (h_segment : segment ℝ xk (xk + (2 * α) • d) ⊆ D)
    (hC2 : ContDiffOn ℝ 2 f D) :
    HasHessianUpperBoundOn ((fun t : ℝ ↦ xk + (t * α) • d) '' Set.Icc (0 : ℝ) 2) f
      (feasiblePointArmijoHessianBound f xk d α) := by
  intro x hx u
  rcases hx with ⟨t, ht, rfl⟩
  let M := feasiblePointArmijoHessianBound f xk d α
  have hGreatest :=
    feasiblePointArmijoHessianBound_isGreatest f xk d α hD h_segment hC2
  have hNormBound : ‖hessianAt f (xk + (t * α) • d)‖ ≤ M :=
    hGreatest.2 ⟨t, ht, rfl⟩
  have hz : xk + (t * α) • d ∈ D :=
    tracePoint_mem_domain xk d α h_segment ht
  have hC2t : ContDiffAt ℝ 2 f (xk + (t * α) • d) :=
    hC2.contDiffAt (hD.mem_nhds hz)
  let T : E →L[ℝ] E := hessianAt f (xk + (t * α) • d)
  have hTu : ‖T u‖ ≤ ‖T‖ * ‖u‖ := T.le_opNorm u
  -- Convert the operator-norm maximum into the quadratic Hessian upper bound used downstream.
  have hquad :
      inner ℝ u (T u) ≤ M * ‖u‖ ^ (2 : ℕ) := by
    calc
      inner ℝ u (T u) ≤ ‖u‖ * ‖T u‖ := real_inner_le_norm _ _
      _ ≤ ‖u‖ * (‖T‖ * ‖u‖) := by
            exact mul_le_mul_of_nonneg_left hTu (norm_nonneg _)
      _ = ‖T‖ * ‖u‖ ^ (2 : ℕ) := by
            rw [pow_two]
            ring
      _ ≤ M * ‖u‖ ^ (2 : ℕ) := by
            exact mul_le_mul_of_nonneg_right hNormBound (sq_nonneg ‖u‖)
  have hdiag :
      (iteratedFDeriv ℝ 2 f (xk + (t * α) • d)) ![u, u] = inner ℝ u (T u) := by
    simpa [T] using
      (inner_hessianAt_apply_eq_iteratedFDeriv_of_contDiffAt_local
        (f := f) (y := xk + (t * α) • d) (u := u) (v := u) hC2t).symm
  rw [hdiag]
  exact hquad

/-- Helper for Chapter11 Lemma 11.1.1: the localized Taylor expansion at the doubled trial point
is controlled by the traced Hessian maximum `feasiblePointArmijoHessianBound f xk d α`. -/
lemma doubleStep_taylor_upper
    (f : E → ℝ) (xk d : E) (α : ℝ) {D : Set E}
    (hD : IsOpen D)
    (h_segment : segment ℝ xk (xk + (2 * α) • d) ⊆ D)
    (hC2 : ContDiffOn ℝ 2 f D) :
    f (xk + (2 * α) • d) ≤
      f xk + (2 * α) * inner ℝ d (gradient f xk) +
        2 * feasiblePointArmijoHessianBound f xk d α * α ^ (2 : ℕ) * ‖d‖ ^ (2 : ℕ) := by
  let M := feasiblePointArmijoHessianBound f xk d α
  have hUpper :=
    feasiblePointArmijoHessianBound_hasHessianUpperBoundOn f xk d α hD h_segment hC2
  have hTaylor :=
    lineTaylorFormula_withIntegralHessianRemainder
      (D := D) f xk d (2 * α) hD h_segment hC2
  have hcore :
      ContinuousOn
        (fun t : ℝ ↦ inner ℝ d ((fderiv ℝ (gradient f) (xk + (t * (2 * α)) • d)) d))
        (Set.Icc (0 : ℝ) 1) := by
    intro t ht
    let φ : ℝ → E := fun s ↦ xk + (s * (2 * α)) • d
    have hz' : xk + ((2 * t) * α) • d ∈ D := by
      apply tracePoint_mem_domain xk d α h_segment
      constructor
      · nlinarith [ht.1]
      · nlinarith [ht.2]
    have hz : xk + (t * (2 * α)) • d ∈ D := by
      simpa [mul_assoc, mul_left_comm, mul_comm] using hz'
    -- The `C²` regularity on `D` gives continuity of the derivative of `gradient f` on the trace.
    have hcore_cont :
        ContinuousAt
          (fun z : E ↦ inner ℝ d ((fderiv ℝ (gradient f) z) d)) (φ t) := by
      have happly :
          ContinuousAt (fun z : E ↦ (fderiv ℝ (gradient f) z) d) (φ t) :=
        (continuousAt_gradientFDeriv_of_contDiffAt (hC2.contDiffAt (hD.mem_nhds hz))).clm_apply
          continuousAt_const
      exact
        continuousAt_const.inner happly
    have hpath : Continuous φ := by
      continuity
    have hφAt : ContinuousAt φ t := hpath.continuousAt
    change
      ContinuousWithinAt
        (((fun z : E ↦ inner ℝ d ((fderiv ℝ (gradient f) z) d)) ∘ φ))
        (Set.Icc (0 : ℝ) 1) t
    exact (ContinuousAt.comp hcore_cont hφAt).continuousWithinAt
  have hweighted_int :
      IntervalIntegrable
        (fun t : ℝ ↦
          (1 - t) * inner ℝ d ((fderiv ℝ (gradient f) (xk + (t * (2 * α)) • d)) d))
        MeasureTheory.volume 0 1 := by
    have hweight : ContinuousOn (fun t : ℝ ↦ 1 - t) (Set.Icc (0 : ℝ) 1) := by
      intro t ht
      exact (continuous_const.sub continuous_id).continuousAt.continuousWithinAt
    exact (hweight.mul hcore).intervalIntegrable_of_Icc zero_le_one
  have hupper_int :
      IntervalIntegrable (fun t : ℝ ↦ (1 - t) * (M * ‖d‖ ^ (2 : ℕ))) MeasureTheory.volume 0 1 := by
    exact
      (by
        continuity :
          Continuous fun t : ℝ ↦ (1 - t) * (M * ‖d‖ ^ (2 : ℕ))).intervalIntegrable 0 1
  have hpointwise :
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        (1 - t) * inner ℝ d ((fderiv ℝ (gradient f) (xk + (t * (2 * α)) • d)) d) ≤
          (1 - t) * (M * ‖d‖ ^ (2 : ℕ)) := by
    intro t ht
    have ht_nonneg : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
    have htrace_mem :
        xk + (t * (2 * α)) • d ∈ ((fun s : ℝ ↦ xk + (s * α) • d) '' Set.Icc (0 : ℝ) 2) := by
      refine ⟨2 * t, ?_, ?_⟩
      · constructor
        · nlinarith [ht.1]
        · nlinarith [ht.2]
      · simp [mul_assoc, mul_left_comm, mul_comm]
    have hz' : xk + ((2 * t) * α) • d ∈ D := by
      apply tracePoint_mem_domain xk d α h_segment
      constructor
      · nlinarith [ht.1]
      · nlinarith [ht.2]
    have hz : xk + (t * (2 * α)) • d ∈ D := by
      simpa [mul_assoc, mul_left_comm, mul_comm] using hz'
    have hC2t : ContDiffAt ℝ 2 f (xk + (t * (2 * α)) • d) :=
      hC2.contDiffAt (hD.mem_nhds hz)
    have hbound :
        (iteratedFDeriv ℝ 2 f (xk + (t * (2 * α)) • d)) ![d, d] ≤ M * ‖d‖ ^ (2 : ℕ) :=
      hUpper _ htrace_mem d
    have hdiag :
        inner ℝ d ((fderiv ℝ (gradient f) (xk + (t * (2 * α)) • d)) d) =
          (iteratedFDeriv ℝ 2 f (xk + (t * (2 * α)) • d)) ![d, d] := by
      simpa [hessianAt] using
        (inner_hessianAt_apply_eq_iteratedFDeriv_of_contDiffAt_local
          (f := f) (y := xk + (t * (2 * α)) • d) (u := d) (v := d) hC2t)
    have hbound' :
        inner ℝ d ((fderiv ℝ (gradient f) (xk + (t * (2 * α)) • d)) d) ≤
          M * ‖d‖ ^ (2 : ℕ) := by
      rw [hdiag]
      exact hbound
    exact mul_le_mul_of_nonneg_left hbound' ht_nonneg
  have hmono :
      ∫ t in (0 : ℝ)..1,
        (1 - t) * inner ℝ d ((fderiv ℝ (gradient f) (xk + (t * (2 * α)) • d)) d) ≤
      ∫ t in (0 : ℝ)..1, (1 - t) * (M * ‖d‖ ^ (2 : ℕ)) :=
    intervalIntegral.integral_mono_on zero_le_one hweighted_int hupper_int hpointwise
  have hweight_eval :
      ∫ t in (0 : ℝ)..1, (1 - t) * (M * ‖d‖ ^ (2 : ℕ)) =
        (M / 2) * ‖d‖ ^ (2 : ℕ) := by
    rw [intervalIntegral.integral_mul_const, unitIntervalIntegral_one_sub_eq_half]
    ring
  -- Compare the doubled-step remainder integral against the constant Hessian bound.
  calc
    f (xk + (2 * α) • d)
        =
          f xk + (2 * α) * inner ℝ (gradient f xk) d +
            (2 * α) ^ (2 : ℕ) *
              ∫ t in (0 : ℝ)..1,
                (1 - t) * inner ℝ d ((fderiv ℝ (gradient f) (xk + (t * (2 * α)) • d)) d) := by
          simpa [LineSearch.profile_apply] using hTaylor
    _ ≤
          f xk + (2 * α) * inner ℝ (gradient f xk) d +
            (2 * α) ^ (2 : ℕ) * ∫ t in (0 : ℝ)..1, (1 - t) * (M * ‖d‖ ^ (2 : ℕ)) := by
          have hscaled_mono :
              (2 * α) ^ (2 : ℕ) *
                  ∫ t in (0 : ℝ)..1,
                    (1 - t) * inner ℝ d ((fderiv ℝ (gradient f) (xk + (t * (2 * α)) • d)) d) ≤
                (2 * α) ^ (2 : ℕ) *
                  ∫ t in (0 : ℝ)..1, (1 - t) * (M * ‖d‖ ^ (2 : ℕ)) :=
            mul_le_mul_of_nonneg_left hmono (sq_nonneg (2 * α))
          linarith
    _ = f xk + (2 * α) * inner ℝ (gradient f xk) d +
          2 * M * α ^ (2 : ℕ) * ‖d‖ ^ (2 : ℕ) := by
          rw [hweight_eval]
          ring
    _ = f xk + (2 * α) * inner ℝ d (gradient f xk) +
          2 * feasiblePointArmijoHessianBound f xk d α * α ^ (2 : ℕ) * ‖d‖ ^ (2 : ℕ) := by
          simp [M, real_inner_comm]

/-- Chapter11 Lemma 11.1.1 (1): if `xk ∈ X`, `d` satisfies `(11.1.1)` and `(11.1.2)`, `α` is a
feasible point Armijo step along `d` at `xk`, the doubled-step segment
`xk + (t * α) • d`, `t ∈ [0, 2]`, lies in an open set `D` on which `f` is `C²`, the source
maximum `feasiblePointArmijoHessianBound f xk d α` then induces the canonical Chapter 1 Hessian
upper bound on that trace, and `xk + (2 * α) • d ∈ X`, then `f (xk + α • d)` satisfies the
decrease estimate `(11.1.5)` with that source maximum. -/
theorem feasiblePointArmijoStep_decrease_of_double_mem
    (f : E → ℝ) (X : Set E) (c1 : ℝ) (xk d : E) (α : ℝ) {D : Set E}
    (hD : IsOpen D)
    (h_segment : segment ℝ xk (xk + (2 * α) • d) ⊆ D)
    (hC2 : ContDiffOn ℝ 2 f D)
    (hα : IsFeasiblePointArmijoStep f X xk d c1 α)
    (h_double_mem : xk + (2 * α) • d ∈ X) :
    f (xk + α • d) ≤
      f xk -
        (c1 * (1 - c1) / feasiblePointArmijoHessianBound f xk d α) *
          (inner ℝ d (gradient f xk) / ‖d‖) ^ (2 : ℕ) := by
  let M := feasiblePointArmijoHessianBound f xk d α
  let g := inner ℝ d (gradient f xk)
  have hc1_pos : 0 < c1 := hα.c1_mem.1
  have hg_neg : g < 0 := by
    simpa [g] using hα.toIsFeasibleDescentDirection.descent
  have hd_ne : d ≠ 0 := hα.toIsFeasibleDescentDirection.1.ne
  have hnorm_pos : 0 < ‖d‖ := norm_pos_iff.mpr hd_ne
  have hArmijo : f (xk + α • d) ≤ f xk + c1 * α * g := by
    simpa [g] using hα.armijo
  by_cases hM0 : M = 0
  · -- When the traced Hessian bound vanishes, the Armijo inequality already gives strict decrease.
    have hstep_neg : c1 * α * g < 0 := by
      have hca_pos : 0 < c1 * α := mul_pos hc1_pos hα.alpha_pos
      exact mul_neg_of_pos_of_neg hca_pos hg_neg
    have hdecrease : f (xk + α • d) ≤ f xk := by
      linarith
    simpa [M, hM0] using hdecrease
  · have hM_nonneg : 0 ≤ M := by
      have hGreatest :=
        feasiblePointArmijoHessianBound_isGreatest f xk d α hD h_segment hC2
      have hzero_mem :
          ‖hessianAt f (xk + (0 * α) • d)‖ ∈
            ((fun t : ℝ ↦ ‖hessianAt f (xk + (t * α) • d)‖) '' Set.Icc (0 : ℝ) 2) := by
        refine ⟨0, ?_, rfl⟩
        simp
      exact le_trans (norm_nonneg _) (hGreatest.2 hzero_mem)
    have h0_ne_M : 0 ≠ M := by
      intro h0
      exact hM0 h0.symm
    have hM_pos : 0 < M := lt_of_le_of_ne hM_nonneg h0_ne_M
    have hTaylor :
        f (xk + (2 * α) • d) ≤ f xk + 2 * α * g + 2 * M * α ^ (2 : ℕ) * ‖d‖ ^ (2 : ℕ) := by
      simpa [M, g, mul_assoc, mul_left_comm, mul_comm] using
        doubleStep_taylor_upper f xk d α hD h_segment hC2
    have hMaximal : f xk + c1 * (2 * α) * g < f (xk + (2 * α) • d) := by
      simpa [g, real_inner_comm] using hα.maximal h_double_mem
    -- Compare the doubled-step maximality violation against the Taylor upper model.
    have hlower :
        -((1 - c1) * g) < M * α * ‖d‖ ^ (2 : ℕ) := by
      nlinarith [hMaximal, hTaylor, hα.alpha_pos]
    have hα_lower :
        -((1 - c1) * g) / (M * ‖d‖ ^ (2 : ℕ)) < α := by
      have hden_pos : 0 < M * ‖d‖ ^ (2 : ℕ) := by
        refine mul_pos hM_pos ?_
        positivity
      exact (div_lt_iff₀ hden_pos).2 (by simpa [mul_assoc, mul_left_comm, mul_comm] using hlower)
    -- Feed the lower bound on `α` back into the accepted Armijo decrease at step `α`.
    have hgoal :
        f (xk + α • d) ≤
          f xk - (c1 * (1 - c1) / M) * (g / ‖d‖) ^ (2 : ℕ) := by
      have hnorm_sq_pos : 0 < ‖d‖ ^ (2 : ℕ) := by
        positivity
      have hden_pos : 0 < M * ‖d‖ ^ (2 : ℕ) := mul_pos hM_pos hnorm_sq_pos
      have hArmijo_diff : f (xk + α • d) - f xk ≤ c1 * α * g := by
        linarith
      have hscaled_diff :
          M * ‖d‖ ^ (2 : ℕ) * (f (xk + α • d) - f xk) ≤
            -(c1 * (1 - c1)) * g ^ (2 : ℕ) := by
        have h1 :
            M * ‖d‖ ^ (2 : ℕ) * (f (xk + α • d) - f xk) ≤
              M * ‖d‖ ^ (2 : ℕ) * (c1 * α * g) :=
          mul_le_mul_of_nonneg_left hArmijo_diff hden_pos.le
        have h2 :
            M * ‖d‖ ^ (2 : ℕ) * (c1 * α * g) ≤
              -(c1 * (1 - c1)) * g ^ (2 : ℕ) := by
          have hcg_nonpos : c1 * g ≤ 0 := by
            nlinarith
          have hmul :
              (M * α * ‖d‖ ^ (2 : ℕ)) * (c1 * g) ≤
                (-((1 - c1) * g)) * (c1 * g) :=
            mul_le_mul_of_nonpos_right hlower.le hcg_nonpos
          simpa [pow_two, mul_assoc, mul_left_comm, mul_comm] using hmul
        exact le_trans h1 h2
      have hdiff :
          f (xk + α • d) - f xk ≤
            -((c1 * (1 - c1)) * g ^ (2 : ℕ)) / (M * ‖d‖ ^ (2 : ℕ)) := by
        exact (le_div_iff₀ hden_pos).2 <|
          by simpa [sub_eq_add_neg, mul_assoc, mul_left_comm, mul_comm] using hscaled_diff
      have hrewrite :
          -((c1 * (1 - c1)) * g ^ (2 : ℕ)) / (M * ‖d‖ ^ (2 : ℕ)) =
            -((c1 * (1 - c1) / M) * (g / ‖d‖) ^ (2 : ℕ)) := by
        field_simp [hM_pos.ne', hnorm_pos.ne']
      rw [hrewrite] at hdiff
      linarith
    simpa [M, g, real_inner_comm] using hgoal

/-- Chapter11 Lemma 11.1.1 (2): if `xk ∈ X`, `d` satisfies `(11.1.1)` and `(11.1.2)`, `α` is a
feasible point Armijo step along `d` at `xk`, the doubled-step segment
`xk + (t * α) • d`, `t ∈ [0, 2]`, lies in an open set `D` on which `f` is `C²`, the source
maximum `feasiblePointArmijoHessianBound f xk d α` then induces the canonical Chapter 1 Hessian
upper bound on that trace, and `xk + (2 * α) • d ∉ X`, then `f (xk + α • d)` satisfies the
boundary estimate `(11.1.6)` with `Γ(xk) = Metric.infDist xk Xᶜ`. -/
theorem feasiblePointArmijoStep_decrease_of_double_not_mem
    (f : E → ℝ) (X : Set E) (c1 : ℝ) (xk d : E) (α : ℝ) {D : Set E}
    (hD : IsOpen D)
    (h_segment : segment ℝ xk (xk + (2 * α) • d) ⊆ D)
    (hC2 : ContDiffOn ℝ 2 f D)
    (hα : IsFeasiblePointArmijoStep f X xk d c1 α)
    (h_double_not_mem : xk + (2 * α) • d ∉ X) :
    f (xk + α • d) ≤
      f xk +
        c1 * (Metric.infDist xk Xᶜ / (2 * ‖d‖)) *
          inner ℝ d (gradient f xk) := by
  let g := inner ℝ d (gradient f xk)
  have hc1_nonneg : 0 ≤ c1 := le_of_lt hα.c1_mem.1
  have hg_neg : g < 0 := by
    simpa [g] using hα.toIsFeasibleDescentDirection.descent
  have hd_ne : d ≠ 0 := hα.toIsFeasibleDescentDirection.1.ne
  have hnorm_pos : 0 < ‖d‖ := norm_pos_iff.mpr hd_ne
  have hArmijo := hα.armijo
  have hdist :
      dist xk (xk + (2 * α) • d) = 2 * α * ‖d‖ := by
    calc
      dist xk (xk + (2 * α) • d) = ‖xk - (xk + (2 * α) • d)‖ := by
        rw [dist_eq_norm]
      _ = ‖(xk + (2 * α) • d) - xk‖ := by
        rw [norm_sub_rev]
      _ = ‖(2 * α) • d‖ := by
        simp
      _ = 2 * α * ‖d‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos]
        nlinarith [hα.alpha_pos]
  have hGamma_le :
      Metric.infDist xk Xᶜ ≤ 2 * α * ‖d‖ := by
    -- The doubled infeasible trial point is a concrete witness for the distance to `Xᶜ`.
    have hmem_compl : xk + (2 * α) • d ∈ Xᶜ := h_double_not_mem
    exact le_trans (Metric.infDist_le_dist_of_mem hmem_compl) (by simpa [hdist])
  have hGamma_div :
      Metric.infDist xk Xᶜ / (2 * ‖d‖) ≤ α := by
    have hden_pos : 0 < 2 * ‖d‖ := by
      nlinarith
    refine (div_le_iff₀ hden_pos).2 ?_
    · simpa [mul_assoc, mul_left_comm, mul_comm] using hGamma_le
  have hstep_bound :
      c1 * α * g ≤ c1 * (Metric.infDist xk Xᶜ / (2 * ‖d‖)) * g := by
    have hmul :
        α * g ≤ (Metric.infDist xk Xᶜ / (2 * ‖d‖)) * g :=
      mul_le_mul_of_nonpos_right hGamma_div (le_of_lt hg_neg)
    simpa [mul_assoc] using mul_le_mul_of_nonneg_left hmul hc1_nonneg
  -- The boundary-distance lower bound on `α` weakens the accepted Armijo decrease.
  calc
    f (xk + α • d) ≤ f xk + c1 * α * g := by
      simpa [g] using hArmijo
    _ ≤ f xk + c1 * (Metric.infDist xk Xᶜ / (2 * ‖d‖)) * g := by
      simpa [add_assoc, add_left_comm, add_comm] using add_le_add_left hstep_bound (f xk)
    _ = f xk + c1 * (Metric.infDist xk Xᶜ / (2 * ‖d‖)) * inner ℝ d (gradient f xk) := by
      simp [g]

#print axioms feasiblePointArmijoHessianBound

end Chapter11Lemma111
