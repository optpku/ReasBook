/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter02.Definition_2_5_extra_3
import SunYuanOptimizationTheoryMethods.Chapter02.Lemma_2_5_6
import SunYuanOptimizationTheoryMethods.Chapter01.Definition_1_2_28
import SunYuanOptimizationTheoryMethods.Chapter01.Theorem_1_3_14
import SunYuanOptimizationTheoryMethods.Chapter01.Theorem_1_3_19.HessianBounds
import SunYuanOptimizationTheoryMethods.Chapter01.Theorem_1_3_17
import SunYuanOptimizationTheoryMethods.Chapter03.Algorithm_3_6_extra_2
import SunYuanOptimizationTheoryMethods.Chapter03.Definition_3_5_1
import SunYuanOptimizationTheoryMethods.Chapter03.Lemma_3_6_3
import SunYuanOptimizationTheoryMethods.Chapter03.Theorem_3_2_2.ConvergenceRates
import SunYuanOptimizationTheoryMethods.Chapter03.Theorem_3_4_1
import SunYuanOptimizationTheoryMethods.Chapter03.Theorem_3_6_2
import SunYuanOptimizationTheoryMethods.Chapter03.Theorem_3_6_6
import SunYuanOptimizationTheoryMethods.Chapter05.Algorithm_5_1_1
import SunYuanOptimizationTheoryMethods.Chapter05.Definition_5_1_extra_3
import SunYuanOptimizationTheoryMethods.Chapter05.Definition_5_2_extra_1
import SunYuanOptimizationTheoryMethods.Chapter05.Theorem_5_2_2
import SunYuanOptimizationTheoryMethods.Chapter05.Theorem_5_4_23.Ambient
import SunYuanOptimizationTheoryMethods.Chapter05.Theorem_5_4_23.Assumptions
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Convex.Extrema
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.ToLin

noncomputable section

open Filter
open Asymptotics
open scoped Matrix.Norms.L2Operator
open RestrictedBroydenAmbient

section Chapter05Theorem5423

variable {n : ℕ}

/-- Helper for Chapter05 Theorem 5.4.23: at a `C²` point, the diagonal second derivative agrees
with the gradient-derivative pairing. -/
lemma iteratedFDerivDiag_eq_inner_fderivGradient_local
    {f : Point n → ℝ} {x u : Point n}
    (hC2 : ContDiffAt ℝ 2 f x) :
    (iteratedFDeriv ℝ 2 f x) ![u, u] = inner ℝ u ((fderiv ℝ (gradient f) x) u) := by
  let e : StrongDual ℝ (Point n) ≃L[ℝ] Point n :=
    (InnerProductSpace.toDual ℝ (Point n)).symm.toContinuousLinearEquiv
  have hC1fderiv : ContDiffAt ℝ 1 (fderiv ℝ f) x := by
    simpa using hC2.fderiv_right_succ
  have hfd : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) x) x :=
    hC1fderiv.differentiableAt (by norm_num) |>.hasFDerivAt
  have hgrad := by
    simpa [gradient, Function.comp, e] using ((e.hasFDerivAt).comp x hfd)
  have hgrad' :
      fderiv ℝ (gradient f) x = e.toContinuousLinearMap ∘SL fderiv ℝ (fderiv ℝ f) x :=
    (show HasFDerivAt (gradient f) _ x from hgrad).fderiv
  have huEq :
      hessianAt f x u = e ((fderiv ℝ (fderiv ℝ f) x) u) := by
    simpa [hessianAt, e] using congrArg (fun T : Point n →L[ℝ] Point n ↦ T u) hgrad'
  -- Rewrite the Hessian value through the Riesz map, then identify the second derivative.
  calc
    (iteratedFDeriv ℝ 2 f x) ![u, u] = inner ℝ u (hessianAt f x u) := by
      symm
      calc
        inner ℝ u (hessianAt f x u)
            = inner ℝ u (e ((fderiv ℝ (fderiv ℝ f) x) u)) := by
                rw [huEq]
        _ = ((fderiv ℝ (fderiv ℝ f) x) u) u := by
              rw [real_inner_comm]
              change
                inner ℝ (((InnerProductSpace.toDual ℝ (Point n)).symm)
                  ((fderiv ℝ (fderiv ℝ f) x) u)) u =
                  ((fderiv ℝ (fderiv ℝ f) x) u) u
              simp
        _ = (iteratedFDeriv ℝ 2 f x) ![u, u] := by
              symm
              exact iteratedFDeriv_two_apply f x ![u, u]
    _ = inner ℝ u ((fderiv ℝ (gradient f) x) u) := by
      rfl

/-- Helper for Chapter05 Theorem 5.4.23: the source Hessian lower bound on the local ball is the
canonical strong-convexity owner on that same ball. -/
theorem restrictedBroyden_strongConvexOn_ball
    (f : Point n → ℝ) (D : Set (Point n))
    (h : HasRestrictedBroydenLocalSuperlinearAssumptions D f) :
    StrongConvexOn (Metric.ball h.xStar h.ε) h.m f := by
  let U : Set (Point n) := Metric.ball h.xStar h.ε
  have hU_open : IsOpen U := by
    simp [U]
  have hU_convex : Convex ℝ U := by
    simpa [U] using convex_ball h.xStar h.ε
  have hC2 : ContDiffOn ℝ 2 f U := h.contDiffOn.mono h.ball_subset_domain
  refine
    (strongConvexOn_iff_iteratedFDeriv_lower_bound
      hU_open hU_convex hC2 h.m).2 ?_
  intro x hx u
  have hC2x : ContDiffAt ℝ 2 f x := hC2.contDiffAt (hU_open.mem_nhds hx)
  -- Rewrite the iterated derivative through the packaged Hessian field on the source ball.
  calc
      h.m * ‖u‖ ^ (2 : ℕ)
          ≤ dotProduct u (Matrix.toEuclideanLin (h.hessian x) u) :=
          h.uniform_convex x (h.ball_subset_domain hx) u
    _ = (iteratedFDeriv ℝ 2 f x) ![u, u] := by
          rw [iteratedFDerivDiag_eq_inner_fderivGradient_local hC2x]
          rw [(h.hessian_hasFDerivAt x (h.ball_subset_domain hx)).fderiv]
          simpa using (Matrix.inner_toEuclideanCLM (h.hessian x) u u).symm

/-- Helper for Chapter05 Theorem 5.4.23: the strong-convexity package on the source ball makes
`h.xStar` a genuine minimizer on that ball. -/
theorem restrictedBroyden_isMinOn_ball
    (f : Point n → ℝ) (D : Set (Point n))
    (h : HasRestrictedBroydenLocalSuperlinearAssumptions D f) :
    IsMinOn f (Metric.ball h.xStar h.ε) h.xStar := by
  let U : Set (Point n) := Metric.ball h.xStar h.ε
  have hU_open : IsOpen U := by
    simp [U]
  have hU_convex : Convex ℝ U := by
    simpa [U] using convex_ball h.xStar h.ε
  have hxStar_mem : h.xStar ∈ U := by
    simpa [U, Metric.mem_ball] using h.ε_pos
  have hStrong : StrongConvexOn U h.m f :=
    restrictedBroyden_strongConvexOn_ball f D h
  have hDiff : DifferentiableOn ℝ f U :=
    (h.contDiffOn.mono h.ball_subset_domain).differentiableOn (by norm_num)
  obtain ⟨c, hc, hSupport⟩ :=
    (exists_strongConvexOn_iff_ge_gradient_inner_sub_add_sq
      hU_open hU_convex hDiff).1 ⟨h.m, h.m_pos, hStrong⟩
  have hGradStarZero : gradient f h.xStar = 0 := by
    -- The distinguished local minimizer from the source package is stationary.
    rw [gradient, IsLocalMin.fderiv_eq_zero h.isLocalMin, map_zero]
  intro x hx
  have hSupportAt :
      f h.xStar + inner ℝ (gradient f h.xStar) (x - h.xStar) +
          (c / 2) * ‖x - h.xStar‖ ^ (2 : ℕ) ≤
        f x := by
    -- Specialize the strong-convexity support inequality at the source point `h.xStar`.
    simpa [U, add_assoc, add_left_comm, add_comm] using hSupport h.xStar hxStar_mem x hx
  rw [hGradStarZero] at hSupportAt
  simp at hSupportAt
  have hQuad_nonneg : 0 ≤ (c / 2) * ‖x - h.xStar‖ ^ (2 : ℕ) := by
    positivity
  have hBase : f h.xStar ≤ f h.xStar + (c / 2) * ‖x - h.xStar‖ ^ (2 : ℕ) := by
    linarith
  exact le_trans hBase hSupportAt

/-- Helper for Chapter05 Theorem 5.4.23: every point of the local source ball has objective
value at least `f h.xStar`, so the local suboptimality gap is nonnegative. -/
theorem restrictedBroyden_subMinOn_ball_nonneg
    (f : Point n → ℝ) (D : Set (Point n))
    (h : HasRestrictedBroydenLocalSuperlinearAssumptions D f) :
    ∀ x ∈ Metric.ball h.xStar h.ε, 0 ≤ f x - f h.xStar := by
  intro x hx
  -- The source-ball minimizer owner already says `f h.xStar ≤ f x`.
  exact sub_nonneg.mpr <|
    restrictedBroyden_isMinOn_ball f D h hx

/-- Helper for Chapter05 Theorem 5.4.23: the domain-wide uniform-convexity package yields a
global quadratic support inequality above the distinguished minimizer `h.xStar`. -/
theorem restrictedBroyden_suboptimality_support_onDomain
    (f : Point n → ℝ) (D : Set (Point n))
    (h : HasRestrictedBroydenLocalSuperlinearAssumptions D f) :
    ∃ c > 0, ∀ x ∈ D, f h.xStar + c * ‖x - h.xStar‖ ^ (2 : ℕ) ≤ f x := by
  let S : Set (Point n) := interior D
  have hxStar_memS : h.xStar ∈ S := by
    -- The packaged source ball sits inside `D`, so the distinguished minimizer is an interior
    -- point of the domain.
    rw [mem_interior_iff_mem_nhds]
    exact Filter.mem_of_superset (Metric.ball_mem_nhds h.xStar h.ε_pos) h.ball_subset_domain
  have hS_open : IsOpen S := isOpen_interior
  have hS_convex : Convex ℝ S := h.convex_domain.interior
  have hC2S : ContDiffOn ℝ 2 f S := h.contDiffOn.mono interior_subset
  have hStrongS : StrongConvexOn S h.m f := by
    -- Restrict the Hessian lower bound from the convex domain to its open interior.
    refine
      (strongConvexOn_iff_iteratedFDeriv_lower_bound hS_open hS_convex hC2S h.m).2 ?_
    intro y hy u
    have hC2y : ContDiffAt ℝ 2 f y := hC2S.contDiffAt (hS_open.mem_nhds hy)
    calc
      h.m * ‖u‖ ^ (2 : ℕ) ≤ dotProduct u (Matrix.toEuclideanLin (h.hessian y) u) :=
        h.uniform_convex y (interior_subset hy) u
      _ = (iteratedFDeriv ℝ 2 f y) ![u, u] := by
          rw [iteratedFDerivDiag_eq_inner_fderivGradient_local hC2y]
          rw [(h.hessian_hasFDerivAt y (interior_subset hy)).fderiv]
          simpa using (Matrix.inner_toEuclideanCLM (h.hessian y) u u).symm
  have hDiffS : DifferentiableOn ℝ f S := hC2S.differentiableOn (by norm_num)
  obtain ⟨c, hc, hSupport⟩ :=
    (exists_strongConvexOn_iff_ge_gradient_inner_sub_add_sq
      hS_open hS_convex hDiffS).1 ⟨h.m, h.m_pos, hStrongS⟩
  have hGradStarZero : gradient f h.xStar = 0 := by
    -- The distinguished local minimizer is stationary.
    rw [gradient, IsLocalMin.fderiv_eq_zero h.isLocalMin, map_zero]
  refine ⟨c / 2, by positivity, ?_⟩
  intro x hx
  let u : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  let g : ℝ → ℝ := fun t ↦ f (AffineMap.lineMap x h.xStar t)
  have hLineCont : Continuous (fun t : ℝ ↦ AffineMap.lineMap x h.xStar t) := by
    simpa using
      ((AffineMap.contDiff_lineMap x h.xStar :
        ContDiff ℝ 1 (fun t : ℝ ↦ AffineMap.lineMap x h.xStar t)).continuous)
  have hLineMaps :
      Set.MapsTo (fun t : ℝ ↦ AffineMap.lineMap x h.xStar t) (Set.Icc (0 : ℝ) 1) D := by
    intro t ht
    simpa [S] using h.convex_domain.lineMap_mem hx h.xStar_mem ht
  have hContG : ContinuousOn g (Set.Icc (0 : ℝ) 1) := by
    intro t ht
    -- Continuity of `f` on `D` transports to the scalar restriction along the realized chord.
    exact
      (h.contDiffOn.continuousOn (AffineMap.lineMap x h.xStar t) (hLineMaps ht)).comp
        hLineCont.continuousWithinAt
        hLineMaps
  have hu_mem : ∀ n : ℕ, u n ∈ Set.Icc (0 : ℝ) 1 := by
    intro n
    constructor
    · positivity
    · dsimp [u]
      have hden : (1 : ℝ) ≤ (n : ℝ) + 1 := by
        have hn_nonneg : (0 : ℝ) ≤ n := by
          exact_mod_cast Nat.zero_le n
        nlinarith
      simpa using one_div_le_one_div_of_le (show (0 : ℝ) < 1 by norm_num) hden
  have hu_tendsto : Tendsto u atTop (nhdsWithin (0 : ℝ) (Set.Icc (0 : ℝ) 1)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall hu_mem⟩
    simpa [u] using (tendsto_one_div_add_atTop_nhds_zero_nat : Tendsto u atTop (nhds 0))
  have hu0 : Tendsto u atTop (nhds 0) := by
    simpa [u] using (tendsto_one_div_add_atTop_nhds_zero_nat : Tendsto u atTop (nhds 0))
  have hgu_tendsto : Tendsto (fun n ↦ g (u n)) atTop (nhds (g 0)) := by
    have hG0 : Tendsto g (nhdsWithin (0 : ℝ) (Set.Icc (0 : ℝ) 1)) (nhds (g 0)) :=
      hContG 0 (by simp)
    exact hG0.comp hu_tendsto
  have hz_memS : ∀ n : ℕ, AffineMap.lineMap x h.xStar (u n) ∈ S := by
    intro n
    -- Strictly interior chord points stay in `interior D` once one endpoint already lies there.
    have hu_ioc : u n ∈ Set.Ioc (0 : ℝ) 1 := by
      refine ⟨?_, ?_⟩
      · positivity
      · dsimp [u]
        have hden : (1 : ℝ) ≤ (n : ℝ) + 1 := by
          have hn_nonneg : (0 : ℝ) ≤ n := by
            exact_mod_cast Nat.zero_le n
          nlinarith
        simpa using one_div_le_one_div_of_le (show (0 : ℝ) < 1 by norm_num) hden
    simpa [u, S, AffineMap.lineMap_apply_module', add_comm, add_left_comm, add_assoc] using
      h.convex_domain.add_smul_sub_mem_interior hx hxStar_memS hu_ioc
  have hGapAlong :
      ∀ n : ℕ,
        f h.xStar + (c / 2) *
            ‖AffineMap.lineMap x h.xStar (u n) - h.xStar‖ ^ (2 : ℕ) ≤
          f (AffineMap.lineMap x h.xStar (u n)) := by
    intro n
    have hSupportAt :
        f (AffineMap.lineMap x h.xStar (u n)) ≥
          f h.xStar + inner ℝ (gradient f h.xStar)
            (AffineMap.lineMap x h.xStar (u n) - h.xStar) +
              (c / 2) * ‖AffineMap.lineMap x h.xStar (u n) - h.xStar‖ ^ (2 : ℕ) := by
      -- Apply the interior strong-convexity support inequality at the minimizing point.
      simpa [S, add_assoc, add_left_comm, add_comm] using
        hSupport h.xStar hxStar_memS (AffineMap.lineMap x h.xStar (u n)) (hz_memS n)
    simpa [hGradStarZero] using hSupportAt
  have hLineTendsto :
      Tendsto ((AffineMap.lineMap x h.xStar) ∘ u) atTop (nhds x) := by
    -- Let the segment parameter tend to `0` so the interior support inequality approaches the
    -- boundary point `x`.
    have hLineAt : ContinuousAt (fun t : ℝ ↦ AffineMap.lineMap x h.xStar t) 0 :=
      hLineCont.continuousAt
    simpa [Function.comp, u, AffineMap.lineMap_apply_zero] using
      (hLineAt.tendsto.comp hu0)
  have hNormSqTendsto :
      Tendsto
        (fun n ↦ ‖AffineMap.lineMap x h.xStar (u n) - h.xStar‖ ^ (2 : ℕ))
        atTop
        (nhds (‖x - h.xStar‖ ^ (2 : ℕ))) := by
    -- The squared distance along the interior chord converges to the boundary distance.
    simpa [Function.comp] using (hLineTendsto.sub tendsto_const_nhds).norm.pow 2
  have hLeftTendsto :
      Tendsto
        (fun n ↦
          f h.xStar + (c / 2) *
            ‖AffineMap.lineMap x h.xStar (u n) - h.xStar‖ ^ (2 : ℕ))
        atTop
        (nhds (f h.xStar + (c / 2) * ‖x - h.xStar‖ ^ (2 : ℕ))) := by
    -- Push the limit through the affine support expression.
    exact tendsto_const_nhds.add ((tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ c / 2) atTop
      (nhds (c / 2))).mul hNormSqTendsto)
  -- Pass the interior support inequality to the domain boundary by continuity along the chord.
  simpa [g, AffineMap.lineMap_apply_zero] using
    le_of_tendsto_of_tendsto' hLeftTendsto hgu_tendsto hGapAlong

/-- Helper for Chapter05 Theorem 5.4.23: the distinguished local minimizer `h.xStar` is already
globally minimizing on the whole convex domain `D`, so every domain point has nonnegative
suboptimality gap above `f h.xStar`. -/
theorem restrictedBroyden_suboptimality_nonneg_onDomain
    (f : Point n → ℝ) (D : Set (Point n))
    (h : HasRestrictedBroydenLocalSuperlinearAssumptions D f) :
    ∀ x ∈ D, 0 ≤ f x - f h.xStar := by
  obtain ⟨c, hc, hSupport⟩ := restrictedBroyden_suboptimality_support_onDomain f D h
  intro x hx
  have hQuad_nonneg : 0 ≤ c * ‖x - h.xStar‖ ^ (2 : ℕ) := by
    positivity
  -- The domain support inequality dominates the objective gap by a nonnegative quadratic term.
  linarith [hSupport x hx]

/-- Helper for Chapter05 Theorem 5.4.23: the domain-wide uniform-convexity package yields a
global quadratic lower bound on the suboptimality gap above `f h.xStar`. -/
theorem exists_pos_mul_distSq_le_suboptimality_onDomain
    (f : Point n → ℝ) (D : Set (Point n))
    (h : HasRestrictedBroydenLocalSuperlinearAssumptions D f) :
    ∃ c > 0, ∀ x ∈ D, c * ‖x - h.xStar‖ ^ (2 : ℕ) ≤ f x - f h.xStar := by
  obtain ⟨c, hc, hSupport⟩ := restrictedBroyden_suboptimality_support_onDomain f D h
  refine ⟨c, hc, ?_⟩
  intro x hx
  -- Recenter the support inequality around `f h.xStar` to recover the suboptimality gap form.
  linarith [hSupport x hx]

end Chapter05Theorem5423
