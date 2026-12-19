/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter05.Theorem_5_7_4.ExactRun
import SunYuanOptimizationTheoryMethods.Chapter05.Theorem_5_7_4.HistoryFold
import SunYuanOptimizationTheoryMethods.Chapter05.Exercise_5_3
import SunYuanOptimizationTheoryMethods.Chapter05.Lemma_5_4_17
import SunYuanOptimizationTheoryMethods.Chapter01.Theorem_1_3_14
import SunYuanOptimizationTheoryMethods.Chapter01.Theorem_1_3_19.Bridges
import SunYuanOptimizationTheoryMethods.Chapter01.Theorem_1_4_4
import SunYuanOptimizationTheoryMethods.Chapter02.Theorem_2_2_9
import SunYuanOptimizationTheoryMethods.Chapter02.Theorem_2_5_5
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Convex.Extrema
import Mathlib.Analysis.Convex.Strong
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Topology.MetricSpace.Bounded

noncomputable section

open Filter
open scoped Matrix.Norms.Frobenius

section

variable {n : ℕ}

local notation "Point" => EuclideanSpace ℝ (Fin n)
local notation "MatrixN" => Matrix (Fin n) (Fin n) ℝ

/-- Helper for Chapter05 Theorem 5.7.4: global `C²` strong convexity forces the anchored lower
level set `lowerLevelSetOn Set.univ f x0` to be bounded. -/
lemma boundedSublevelSet_of_strongConvex
    (f : Point → ℝ) (x0 : Point) (m : ℝ)
    (hC2 : ContDiff ℝ 2 f)
    (hm : 0 < m)
    (hStrong : StrongConvexOn Set.univ m f) :
    Bornology.IsBounded (lowerLevelSetOn Set.univ f x0) := by
  -- Convert the ambient strong-convexity hypothesis into the Chapter 1 lower-Hessian package.
  have hLower : ∃ m' > 0, HasHessianLowerBoundOn Set.univ f m' := by
    have hLowerUniv : HasHessianLowerBoundOn Set.univ f m := by
      exact
        (strongConvexOn_iff_iteratedFDeriv_lower_bound
          isOpen_univ convex_univ hC2.contDiffOn m).1 hStrong
    exact ⟨m, hm, hLowerUniv⟩
  -- The bounded-sublevel-set theorem now applies on the ambient space.
  exact
    lowerLevelSetOn.bounded_lowerLevelSetOn_of_hasHessianLowerBoundOn
      (S := Set.univ) (f := f) (x0 := x0) (hx0 := by simp) (hS_open := isOpen_univ)
      convex_univ hC2.contDiffOn hLower

/-- Helper for Chapter05 Theorem 5.7.4: a `C²` strongly convex objective on `ℝ^n` has a unique
global minimizer. -/
lemma existsUniqueGlobalMinimizer_of_strongConvex
    (f : Point → ℝ) (x0 : Point) (m : ℝ)
    (hC2 : ContDiff ℝ 2 f)
    (hm : 0 < m)
    (hStrong : StrongConvexOn Set.univ m f) :
    ∃! xStar : Point, IsMinOn f Set.univ xStar := by
  have hBounded :
      Bornology.IsBounded (lowerLevelSetOn Set.univ f x0) :=
    boundedSublevelSet_of_strongConvex f x0 m hC2 hm hStrong
  have hCont : Continuous f := hC2.continuous
  -- A continuous coercive objective on Euclidean space attains its global minimum.
  obtain ⟨xStar, hxStar⟩ :=
    Continuous.exists_forall_le_of_isBounded
      hCont x0 (by simpa [lowerLevelSetOn] using hBounded)
  refine ⟨xStar, ?_, ?_⟩
  · -- Repackage the pointwise minimum property as `IsMinOn` on the ambient space.
    exact (isMinOn_univ_iff).2 hxStar
  · intro y hy
    have hMinStar : IsMinOn f Set.univ xStar := by
      exact (isMinOn_univ_iff).2 hxStar
    have hStrict : StrictConvexOn ℝ Set.univ f := hStrong.strictConvexOn hm
    -- Strong convexity forces two ambient minimizers to coincide.
    exact (hStrict.eq_of_isMinOn (x := xStar) (y := y) hMinStar hy (by simp) (by simp)).symm

/-- Helper for Chapter05 Theorem 5.7.4: a global minimizer of a `C²` objective on `ℝ^n` is a
stationary point. -/
lemma gradient_eq_zero_of_isMinOn_univ
    (f : Point → ℝ) (xStar : Point)
    (hC2 : ContDiff ℝ 2 f)
    (hxMin : IsMinOn f Set.univ xStar) :
    gradient f xStar = 0 := by
  have hC1At : ContDiffAt ℝ 1 f xStar :=
    ((hC2.of_le (by norm_num) : ContDiff ℝ 1 f).contDiffAt : ContDiffAt ℝ 1 f xStar)
  have hDiff : DifferentiableAt ℝ f xStar := by
    -- A global `C²` objective is differentiable at the minimizing point.
    exact hC1At.differentiableAt_one
  -- Promote the global minimum to an ambient local minimum and apply the first-order condition.
  exact
    gradient_eq_zero_of_isLocalMinOn Set.univ f xStar
      isOpen_univ
      (by simp)
      hDiff
      hxMin.localize

/-- Helper for Chapter05 Theorem 5.7.4: strong convexity bounds the distance to the global
minimizer by the gradient norm. -/
lemma norm_sub_minimizer_le_invMul_gradientNorm_of_strongConvex
    (f : Point → ℝ) (xStar : Point) (m : ℝ)
    (hC2 : ContDiff ℝ 2 f)
    (hm : 0 < m)
    (hStrong : StrongConvexOn Set.univ m f)
    (hxMin : IsMinOn f Set.univ xStar) :
    ∀ x : Point, ‖x - xStar‖ ≤ (1 / m) * ‖gradient f x‖ := by
  have hHasGradient : ∀ x : Point, HasGradientAt f (gradient f x) x := by
    intro x
    -- The global `C²` hypothesis gives the exact gradient witness needed by strong monotonicity.
    have hC1At : ContDiffAt ℝ 1 f x :=
      ((hC2.of_le (by norm_num) : ContDiff ℝ 1 f).contDiffAt : ContDiffAt ℝ 1 f x)
    have hDiffAt : DifferentiableAt ℝ f x := hC1At.differentiableAt_one
    simpa using hDiffAt.hasGradientAt
  have hGradStarZero : gradient f xStar = 0 :=
    gradient_eq_zero_of_isMinOn_univ f xStar hC2 hxMin
  intro x
  have hmono :
      m * ‖x - xStar‖ ^ (2 : ℕ) ≤
        inner ℝ (x - xStar) (gradient f x - gradient f xStar) := by
    -- Strong convexity turns the gradient into a globally strongly monotone operator.
    simpa using hStrong.gradientStrongMonotone_univ hHasGradient x xStar
  have hquad :
      m * ‖x - xStar‖ ^ (2 : ℕ) ≤ ‖x - xStar‖ * ‖gradient f x‖ := by
    have hinner_le :
        inner ℝ (x - xStar) (gradient f x - gradient f xStar) ≤
          ‖x - xStar‖ * ‖gradient f x - gradient f xStar‖ :=
      real_inner_le_norm _ _
    exact le_trans hmono <| by
      simpa [hGradStarZero, mul_comm, mul_left_comm, mul_assoc] using hinner_le
  by_cases hdist_zero : ‖x - xStar‖ = 0
  · -- If the iterate already equals the minimizer, the distance estimate is trivial.
    simpa [hdist_zero] using (show 0 ≤ (1 / m) * ‖gradient f x‖ from by positivity)
  · have hdist_pos : 0 < ‖x - xStar‖ :=
      lt_of_le_of_ne (norm_nonneg _) (by simpa [eq_comm] using hdist_zero)
    have hlinear : m * ‖x - xStar‖ ≤ ‖gradient f x‖ := by
      -- Cancel one positive distance factor from the quadratic strong-monotonicity bound.
      nlinarith [hquad, hm, norm_nonneg (gradient f x), norm_nonneg (x - xStar)]
    have hdiv : ‖x - xStar‖ ≤ ‖gradient f x‖ / m := by
      exact (le_div_iff₀ hm).2 (by simpa [mul_comm] using hlinear)
    simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hdiv

/-- Helper for Chapter05 Theorem 5.7.4: the ambient gradient of a global `C²` objective is
`C¹` on `Set.univ`. -/
lemma gradient_contDiffOnUniv
    (f : Point → ℝ) (hC2 : ContDiff ℝ 2 f) :
    ContDiffOn ℝ 1 (gradient f) Set.univ := by
  -- Rewrite `gradient f` through the Riesz map so the `C²` regularity of `f` differentiates
  -- once on the ambient space.
  have hC1fderiv : ContDiffOn ℝ 1 (fderiv ℝ f) Set.univ := by
    simpa using hC2.contDiffOn.fderiv_of_isOpen isOpen_univ (by norm_num)
  change ContDiffOn ℝ 1 (fun z ↦ (InnerProductSpace.toDual ℝ Point).symm (fderiv ℝ f z))
    Set.univ
  exact (InnerProductSpace.toDual ℝ Point).symm.contDiff.comp_contDiffOn hC1fderiv

/-- Helper for Chapter05 Theorem 5.7.4: on `Set.univ`, the derivative field
`z ↦ fderiv ℝ (gradient f) z` is continuous. -/
lemma fderivGradient_continuousOnUniv
    (f : Point → ℝ) (hC2 : ContDiff ℝ 2 f) :
    ContinuousOn (fun z ↦ fderiv ℝ (gradient f) z) Set.univ := by
  -- Once `gradient f` is `C¹`, its Fréchet derivative is continuous on the ambient space.
  exact
    (gradient_contDiffOnUniv f hC2).continuousOn_fderiv_of_isOpen
      isOpen_univ le_rfl

/-- Helper for Chapter05 Theorem 5.7.4: the initial lower level set of a globally `C²`
strongly convex objective is compact. -/
lemma initialSublevelSet_isCompact
    (f : Point → ℝ) (x0 : Point) (m : ℝ)
    (hC2 : ContDiff ℝ 2 f)
    (hm : 0 < m)
    (hStrong : StrongConvexOn Set.univ m f) :
    IsCompact (initialSublevelSet f x0) := by
  have hBounded : Bornology.IsBounded (initialSublevelSet f x0) := by
    -- Strong convexity makes the anchored initial lower level set bounded.
    simpa [initialSublevelSet, lowerLevelSetOn] using
      boundedSublevelSet_of_strongConvex f x0 m hC2 hm hStrong
  have hClosed : IsClosed (initialSublevelSet f x0) := by
    -- The initial lower level set is a closed sublevel set of the continuous objective.
    simpa [initialSublevelSet] using isClosed_le hC2.continuous continuous_const
  exact (Metric.isCompact_iff_isClosed_bounded).2 ⟨hClosed, hBounded⟩

/-- Helper for Chapter05 Theorem 5.7.4: the derivative of `gradient f` has a uniform operator
norm bound on the compact initial lower level set. -/
lemma initialSublevelSet_fderivGradientNormBound
    (f : Point → ℝ) (x0 : Point) (m : ℝ)
    (hC2 : ContDiff ℝ 2 f)
    (hm : 0 < m)
    (hStrong : StrongConvexOn Set.univ m f) :
    ∃ M > 0, ∀ z ∈ initialSublevelSet f x0, ‖fderiv ℝ (gradient f) z‖ ≤ M := by
  have hCompact : IsCompact (initialSublevelSet f x0) :=
    initialSublevelSet_isCompact f x0 m hC2 hm hStrong
  have hDerivNormCont :
      ContinuousOn (fun z : Point ↦ ‖fderiv ℝ (gradient f) z‖) (initialSublevelSet f x0) := by
    -- The derivative norm is continuous because the derivative field of `gradient f` is
    -- continuous on `Set.univ`.
    exact ((fderivGradient_continuousOnUniv f hC2).norm).mono (by intro z hz; simp)
  have hDerivImageCompact :
      IsCompact ((fun z : Point ↦ ‖fderiv ℝ (gradient f) z‖) '' initialSublevelSet f x0) := by
    exact hCompact.image_of_continuousOn hDerivNormCont
  have hDerivImageNonempty :
      ((fun z : Point ↦ ‖fderiv ℝ (gradient f) z‖) '' initialSublevelSet f x0).Nonempty := by
    refine ⟨‖fderiv ℝ (gradient f) x0‖, ?_⟩
    refine ⟨x0, ?_, rfl⟩
    simp [initialSublevelSet]
  obtain ⟨M0, hM0Greatest⟩ := hDerivImageCompact.exists_isGreatest hDerivImageNonempty
  let M : ℝ := max 1 M0
  have hM_pos : 0 < M := by
    dsimp [M]
    exact lt_of_lt_of_le zero_lt_one (le_max_left 1 M0)
  have hM0_bound :
      ∀ z ∈ initialSublevelSet f x0, ‖fderiv ℝ (gradient f) z‖ ≤ M0 := by
    intro z hz
    exact hM0Greatest.2 ⟨z, hz, rfl⟩
  refine ⟨M, hM_pos, ?_⟩
  intro z hz
  exact le_trans (hM0_bound z hz) (le_max_right 1 M0)

/-- Helper for Chapter05 Theorem 5.7.4: the anchored initial sublevel set of a strongly convex
objective is convex. -/
lemma initialSublevelSet_convex_of_strongConvex
    (f : Point → ℝ) (x0 : Point) (m : ℝ)
    (hm : 0 < m)
    (hStrong : StrongConvexOn Set.univ m f) :
    Convex ℝ (initialSublevelSet f x0) := by
  -- Strong convexity specializes to ordinary convexity, and convex sublevel sets are convex.
  have hConvexOn : ConvexOn ℝ Set.univ f := by
    have hStrongZero : StrongConvexOn Set.univ 0 f :=
      hStrong.mono hm.le
    simpa using (strongConvexOn_zero (s := Set.univ) (f := f)).1 hStrongZero
  simpa [initialSublevelSet] using hConvexOn.convex_le (f x0)

/-- Helper for Chapter05 Theorem 5.7.4: every stored L-BFGS history entry comes from a genuine
earlier stage `j < k` of the exact run. -/
lemma lbfgsHistoryWindow_entrySpec
    (s y : ℕ → Point) (m k : ℕ) {entry : LBFGS.CorrectionPair Point}
    (hentry : entry ∈ LBFGS.historyWindow s y m k) :
    ∃ j < k, entry.s = s j ∧ entry.y = y j := by
  -- Unfold the history window once so membership becomes a concrete `List.range` witness.
  have hentry' :
      ∃ a, (a < k ∧ a < m) ∧
        { s := s (k - Nat.min k m + a), y := y (k - Nat.min k m + a) } = entry := by
    simpa [LBFGS.historyWindow] using hentry
  rcases hentry' with ⟨a, ha, rfl⟩
  refine ⟨k - Nat.min k m + a, ?_, rfl, rfl⟩
  -- The recorded offset `a` lies below the truncated memory length `min k m`.
  have ha_min : a < Nat.min k m := lt_min ha.1 ha.2
  have hlt :
      k - Nat.min k m + a < k - Nat.min k m + Nat.min k m := by
    exact Nat.add_lt_add_left ha_min (k - Nat.min k m)
  simpa [Nat.sub_add_cancel (Nat.min_le_left k m)] using hlt

/-- Helper for Chapter05 Theorem 5.7.4: the stored L-BFGS history window never exceeds the
memory parameter `m`. -/
lemma lbfgsHistoryWindow_length_le
    (s y : ℕ → Point) (m k : ℕ) :
    (LBFGS.historyWindow s y m k).length ≤ m := by
  -- Unfold the history owner and reduce its length to `Nat.min k m`.
  simp [LBFGS.historyWindow]

/-- Helper for Chapter05 Theorem 5.7.4: every stored history entry inherits the positive secant
curvature condition from the exact L-BFGS run. -/
lemma lbfgsHistoryWindow_entry_curvaturePos
    (f : Point → ℝ) (A : ExactLBFGSMethod f) {k : ℕ}
    {entry : LBFGS.CorrectionPair Point}
    (hentry : entry ∈ LBFGS.historyWindow A.s A.y A.m k) :
    0 < dotProduct entry.s entry.y := by
  -- Transport the list entry back to its realized stage and reuse the recorded curvature pair.
  rcases lbfgsHistoryWindow_entrySpec (s := A.s) (y := A.y) (m := A.m) (k := k) hentry with
    ⟨j, _hjk, hs, hy⟩
  simpa [hs, hy] using
    satisfiesCurvatureCondition_iff_dotProduct_pos.mp (A.curvatureCondition j)

/-- Helper for Chapter05 Theorem 5.7.4: on a singleton L-BFGS history window, the two-loop
recursion is exactly the realized one-step inverse-BFGS matrix action. -/
lemma lbfgsTwoLoopRecursion_singleton_eq_historyInverseMatrix_apply
    (H0 : MatrixN) (g : Point) (entry : LBFGS.CorrectionPair Point) :
    LBFGS.twoLoop H0.toEuclideanLin g [entry] =
      Matrix.toEuclideanLin (lbfgsHistoryInverseMatrix H0 [entry]) g := by
  let α : ℝ := entry.rho * dotProduct entry.s g
  let q : Point := g - α • entry.y
  let r : Point := Matrix.toEuclideanLin H0 q
  let β : ℝ := entry.rho * dotProduct entry.y r
  rw [lbfgsHistoryInverseMatrix_singleton]
  have hq :
      Matrix.toEuclideanLin (1 - entry.rho • Matrix.vecMulVec entry.y entry.s) g = q := by
    -- The right projector is exactly the backward-loop update for one stored pair.
    simpa only [q, α] using rankOneProjector_apply entry.y entry.s g entry.rho
  have hr :
      Matrix.toEuclideanLin H0
        (Matrix.toEuclideanLin (1 - entry.rho • Matrix.vecMulVec entry.y entry.s) g) = r := by
    -- Applying the seed matrix after the backward step produces the singleton intermediate `r`.
    simpa only [q, r] using congrArg (Matrix.toEuclideanLin H0) hq
  have hleft :
      Matrix.toEuclideanLin (1 - entry.rho • Matrix.vecMulVec entry.s entry.y) r =
        r - β • entry.s := by
    -- The left projector contributes the forward-loop correction coefficient `β`.
    simpa only [β] using rankOneProjector_apply entry.s entry.y r entry.rho
  have hright :
      Matrix.toEuclideanLin (entry.rho • Matrix.vecMulVec entry.s entry.s) g = α • entry.s := by
    -- The rank-one secant term is the remaining `α s` contribution.
    simpa only [α] using scaledVecMulVecSelf_apply entry.s g entry.rho
  calc
    LBFGS.twoLoop H0.toEuclideanLin g [entry]
        = r + (α - β) • entry.s := by
            -- Expand the singleton two-loop recursion and rewrite its scalar data into dot products.
            simp only [LBFGS.twoLoop_singleton, α, q, r, β, LBFGS.rho_eq_dotProduct,
              PiLp.inner_apply, Real.inner_apply, dotProduct]
    _ = Matrix.toEuclideanLin (bfgsInverseUpdate H0 entry.s entry.y) g := by
          -- Expand the one-step BFGS update into projector pieces and match them with `q`, `r`,
          -- and the scalar coefficients from the singleton recursion.
          symm
          calc
            Matrix.toEuclideanLin (bfgsInverseUpdate H0 entry.s entry.y) g
                = Matrix.toEuclideanLin
                    ((1 - entry.rho • Matrix.vecMulVec entry.s entry.y) * H0 *
                      (1 - entry.rho • Matrix.vecMulVec entry.y entry.s)) g +
                    Matrix.toEuclideanLin (entry.rho • Matrix.vecMulVec entry.s entry.s) g := by
                      simp only [bfgsInverseUpdate, LBFGS.rho_eq_dotProduct, Matrix.toEuclideanLin,
                        Matrix.toLpLin_apply, Matrix.add_mulVec, Matrix.smul_mulVec,
                        WithLp.toLp_add]
            _ = Matrix.toEuclideanLin (1 - entry.rho • Matrix.vecMulVec entry.s entry.y)
                    (Matrix.toEuclideanLin H0
                      (Matrix.toEuclideanLin
                        (1 - entry.rho • Matrix.vecMulVec entry.y entry.s) g)) +
                    α • entry.s := by
                      rw [hright]
                      simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec,
                        Matrix.mul_assoc]
            _ = (r - β • entry.s) + α • entry.s := by rw [hr, hleft]
            _ = r + (α - β) • entry.s := by
                  calc
                    (r - β • entry.s) + α • entry.s
                        = α • entry.s + (r + -(β • entry.s)) := by
                            simp [sub_eq_add_neg, add_assoc, add_left_comm, add_comm]
                    _ = r + (α • entry.s + -(β • entry.s)) := by
                          simp [add_assoc, add_left_comm, add_comm]
                    _ = r + (α • entry.s + -β • entry.s) := by simp
                    _ = r + (α + -β) • entry.s := by rw [add_smul]
                    _ = r + (α - β) • entry.s := by simp [sub_eq_add_neg]

/-- Helper for Chapter05 Theorem 5.7.4: a realized inverse-history fold stays positive definite
when the seed matrix is positive definite and every stored secant pair has positive curvature. -/
lemma lbfgsHistoryInverseMatrix_posDef
    (H0 : MatrixN) (history : List (LBFGS.CorrectionPair Point))
    (hH0 : H0.PosDef)
    (hcurv : ∀ entry ∈ history, 0 < dotProduct entry.s entry.y) :
    (lbfgsHistoryInverseMatrix H0 history).PosDef := by
  induction history generalizing H0 with
  | nil =>
      -- The empty fold is exactly the positive-definite seed matrix.
      simpa [lbfgsHistoryInverseMatrix] using hH0
  | cons entry history ih =>
      have hentry : 0 < dotProduct entry.s entry.y := hcurv entry (by simp)
      have hnext :
          (bfgsInverseUpdate H0 entry.s entry.y).PosDef :=
        bfgsInverseUpdate_posDef_of_posDef_of_curvature H0 hH0 entry.s entry.y hentry
      have htail :
          ∀ tailEntry ∈ history, 0 < dotProduct tailEntry.s tailEntry.y := by
        intro tailEntry htailEntry
        exact hcurv tailEntry (by simp [htailEntry])
      -- Push the head update into the fold and reuse the induction hypothesis on the tail.
      simpa [lbfgsHistoryInverseMatrix, List.foldl_cons] using
        ih (H0 := bfgsInverseUpdate H0 entry.s entry.y) hnext htail

/-- Helper for Chapter05 Theorem 5.7.4: in the raw reverse L-BFGS fold, the carried coefficient
suffix does not affect the vector component. -/
lemma lbfgsBackwardFold_fst_eq_nilTail
    (revHistory : List (LBFGS.CorrectionPair Point)) (q : Point) (tail : List ℝ) :
    (revHistory.foldl
        (fun (state : Point × List ℝ) entry ↦
          let α := entry.rho * inner ℝ entry.s state.1
          (state.1 - α • entry.y, α :: state.2))
        (q, tail)).1 =
      (revHistory.foldl
        (fun (state : Point × List ℝ) entry ↦
          let α := entry.rho * inner ℝ entry.s state.1
          (state.1 - α • entry.y, α :: state.2))
        (q, [])).1 := by
  induction revHistory generalizing q tail with
  | nil =>
      -- With no stored pairs, the vector component is the initial vector itself.
      simp
  | cons entry revHistory ih =>
      let α : ℝ := entry.rho * inner ℝ entry.s q
      have htail :
          (revHistory.foldl
              (fun (state : Point × List ℝ) entry ↦
                let α := entry.rho * inner ℝ entry.s state.1
                (state.1 - α • entry.y, α :: state.2))
              (q - α • entry.y, α :: tail)).1 =
            (revHistory.foldl
                (fun (state : Point × List ℝ) entry ↦
                  let α := entry.rho * inner ℝ entry.s state.1
                  (state.1 - α • entry.y, α :: state.2))
                (q - α • entry.y, [])).1 :=
        ih (q := q - α • entry.y) (tail := α :: tail)
      have hsingle :
          (revHistory.foldl
              (fun (state : Point × List ℝ) entry ↦
                let α := entry.rho * inner ℝ entry.s state.1
                (state.1 - α • entry.y, α :: state.2))
              (q - α • entry.y, [α])).1 =
            (revHistory.foldl
                (fun (state : Point × List ℝ) entry ↦
                  let α := entry.rho * inner ℝ entry.s state.1
                  (state.1 - α • entry.y, α :: state.2))
                (q - α • entry.y, [])).1 :=
        ih (q := q - α • entry.y) (tail := [α])
      -- After the first reverse step, the remaining vector fold is independent of the suffix.
      simp only [List.foldl_cons, α]
      exact htail.trans hsingle.symm

/-- Helper for Chapter05 Theorem 5.7.4: in the raw reverse L-BFGS fold, the carried coefficient
suffix is appended unchanged after the coefficients produced by the stored history. -/
lemma lbfgsBackwardFold_snd_eq_appendTail
    (revHistory : List (LBFGS.CorrectionPair Point)) (q : Point) (tail : List ℝ) :
    (revHistory.foldl
        (fun (state : Point × List ℝ) entry ↦
          let α := entry.rho * inner ℝ entry.s state.1
          (state.1 - α • entry.y, α :: state.2))
        (q, tail)).2 =
      (revHistory.foldl
        (fun (state : Point × List ℝ) entry ↦
          let α := entry.rho * inner ℝ entry.s state.1
          (state.1 - α • entry.y, α :: state.2))
        (q, [])).2 ++ tail := by
  induction revHistory generalizing q tail with
  | nil =>
      -- With no stored pairs, the accumulated coefficients are exactly the carried suffix.
      simp
  | cons entry revHistory ih =>
      let α : ℝ := entry.rho * inner ℝ entry.s q
      have htail :
          (revHistory.foldl
              (fun (state : Point × List ℝ) entry ↦
                let α := entry.rho * inner ℝ entry.s state.1
                (state.1 - α • entry.y, α :: state.2))
              (q - α • entry.y, α :: tail)).2 =
            (revHistory.foldl
                (fun (state : Point × List ℝ) entry ↦
                  let α := entry.rho * inner ℝ entry.s state.1
                  (state.1 - α • entry.y, α :: state.2))
                (q - α • entry.y, [])).2 ++ (α :: tail) :=
        ih (q := q - α • entry.y) (tail := α :: tail)
      have hsingle :
          (revHistory.foldl
              (fun (state : Point × List ℝ) entry ↦
                let α := entry.rho * inner ℝ entry.s state.1
                (state.1 - α • entry.y, α :: state.2))
              (q - α • entry.y, [α])).2 =
            (revHistory.foldl
                (fun (state : Point × List ℝ) entry ↦
                  let α := entry.rho * inner ℝ entry.s state.1
                  (state.1 - α • entry.y, α :: state.2))
                (q - α • entry.y, [])).2 ++ [α] :=
        ih (q := q - α • entry.y) (tail := [α])
      -- The residual list algebra is just associativity of append with the singleton suffix.
      simp only [List.foldl_cons, α]
      rw [htail, hsingle]
      simp [List.append_assoc]

/-- Helper for Chapter05 Theorem 5.7.4: carrying a suffix list of backward coefficients through
the reverse L-BFGS loop only appends that suffix to the coefficients produced by the history
itself. -/
lemma lbfgsBackwardLoop_appendCoeffs
    (q : Point) (history : List (LBFGS.CorrectionPair Point)) (tail : List ℝ) :
    history.reverse.foldl
        (fun (state : Point × List ℝ) entry ↦
          let α := entry.rho * inner ℝ entry.s state.1
          (state.1 - α • entry.y, α :: state.2))
        (q, tail) =
      let backward := LBFGS.backwardLoop q history
      (backward.1, backward.2 ++ tail) := by
  -- Split the raw reverse fold into vector and coefficient projections before repackaging it.
  apply Prod.ext
  · simpa [LBFGS.backwardLoop] using
      lbfgsBackwardFold_fst_eq_nilTail history.reverse q tail
  · simpa [LBFGS.backwardLoop] using
      lbfgsBackwardFold_snd_eq_appendTail history.reverse q tail

/-- Helper for Chapter05 Theorem 5.7.4: appending one newest history entry to the two-loop
recursion consumes that newest pair first in the backward pass and last in the forward pass. -/
lemma lbfgsBackwardLoop_snoc
    (g : Point) (history : List (LBFGS.CorrectionPair Point))
    (entry : LBFGS.CorrectionPair Point) :
    LBFGS.backwardLoop g (history ++ [entry]) =
      let α := entry.rho * inner ℝ entry.s g
      let backward := LBFGS.backwardLoop (g - α • entry.y) history
      (backward.1, backward.2 ++ [α]) := by
  let α : ℝ := entry.rho * inner ℝ entry.s g
  -- The newest pair becomes the head of the reversed snoc list, leaving a carried singleton tail.
  rw [LBFGS.backwardLoop, List.reverse_concat', List.foldl_cons]
  simpa [α] using
    (lbfgsBackwardLoop_appendCoeffs (q := g - α • entry.y) (history := history) (tail := [α]))

/-- Helper for Chapter05 Theorem 5.7.4: the backward L-BFGS loop produces exactly one
coefficient for each stored history entry. -/
lemma lbfgsBackwardLoop_coeffs_length
    (q : Point) (history : List (LBFGS.CorrectionPair Point)) :
    (LBFGS.backwardLoop q history).2.length = history.length := by
  induction history using List.reverseRecOn generalizing q with
  | nil =>
      -- The empty backward loop produces no coefficients.
      simp [LBFGS.backwardLoop]
  | append_singleton history entry ih =>
      -- A snoc history contributes one final coefficient after the older aligned list.
      rw [lbfgsBackwardLoop_snoc]
      simp [ih]

/-- Helper for Chapter05 Theorem 5.7.4: when the coefficient list is aligned with the history,
zipping a snoc pair of lists isolates the newest pair as a final singleton. -/
lemma zip_snoc_eq_of_length_eq
    (history : List (LBFGS.CorrectionPair Point)) (alphas : List ℝ)
    (entry : LBFGS.CorrectionPair Point) (α : ℝ)
    (halphas : alphas.length = history.length) :
    List.zip (history ++ [entry]) (alphas ++ [α]) =
      List.zip history alphas ++ [(entry, α)] := by
  revert alphas
  induction history with
  | nil =>
      intro alphas halphas
      -- With no stored history, alignment forces the coefficient list to be empty.
      simp at halphas
      simp [halphas]
  | cons hd history ih =>
      intro alphas halphas
      cases alphas with
      | nil =>
          simp at halphas
      | cons a alphas =>
          -- Strip the aligned heads and reuse the induction hypothesis on the tails.
          simp at halphas ⊢
          exact ih _ halphas

/-- Helper for Chapter05 Theorem 5.7.4: once the backward coefficients are aligned with the
older history, the forward loop over a snoc history is one final correction by the newest pair. -/
lemma lbfgsForwardLoop_snoc
    (r : Point) (history : List (LBFGS.CorrectionPair Point)) (alphas : List ℝ)
    (entry : LBFGS.CorrectionPair Point) (α : ℝ)
    (halphas : alphas.length = history.length) :
    LBFGS.forwardLoop r (history ++ [entry]) (alphas ++ [α]) =
      let rOld := LBFGS.forwardLoop r history alphas
      let β := entry.rho * dotProduct entry.y rOld
      rOld + (α - β) • entry.s := by
  -- Split the aligned zip into the old history pairs and one newest singleton pair.
  unfold LBFGS.forwardLoop
  rw [zip_snoc_eq_of_length_eq history alphas entry α halphas, List.foldl_concat]
  simpa [PiLp.inner_apply, dotProduct, mul_comm]

/-- Helper for Chapter05 Theorem 5.7.4: appending one newest history entry to the two-loop
recursion consumes that newest pair first in the backward pass and last in the forward pass. -/
lemma lbfgsTwoLoopRecursion_snoc_eq_consumeNewest
    (H0 : MatrixN) (g : Point) (history : List (LBFGS.CorrectionPair Point))
    (entry : LBFGS.CorrectionPair Point) :
    LBFGS.twoLoop H0.toEuclideanLin g (history ++ [entry]) =
      let α := entry.rho * inner ℝ entry.s g
      let q := g - α • entry.y
      let r := LBFGS.twoLoop H0.toEuclideanLin q history
      let β := entry.rho * inner ℝ entry.y r
      r + (α - β) • entry.s := by
  let α : ℝ := entry.rho * inner ℝ entry.s g
  -- Rewrite the backward pass through the newest pair, then evaluate the final forward step.
  rw [LBFGS.twoLoop, lbfgsBackwardLoop_snoc]
  rw [lbfgsForwardLoop_snoc
    (halphas := lbfgsBackwardLoop_coeffs_length (q := g - α • entry.y) (history := history))]
  -- Repackage the older forward pass as the recursive two-loop value.
  simpa [LBFGS.twoLoop, α, PiLp.inner_apply, dotProduct, mul_comm]

/-- Helper for Chapter05 Theorem 5.7.4: the two-loop recursion on any ordered L-BFGS history is
exactly the action of the realized inverse-history matrix obtained by folding inverse-BFGS
updates from oldest to newest. -/
lemma lbfgsTwoLoopRecursion_eq_historyInverseMatrix_apply
    (H0 : MatrixN) (g : Point) (history : List (LBFGS.CorrectionPair Point)) :
    LBFGS.twoLoop H0.toEuclideanLin g history =
      Matrix.toEuclideanLin (lbfgsHistoryInverseMatrix H0 history) g := by
  induction history using List.reverseRecOn generalizing g with
  | nil =>
      -- With no stored secant pairs, the two-loop recursion is just the seed matrix action.
      simp [LBFGS.twoLoop, LBFGS.backwardLoop, LBFGS.forwardLoop]
  | append_singleton history entry ih =>
      let α : ℝ := entry.rho * inner ℝ entry.s g
      have hold :
          LBFGS.twoLoop H0.toEuclideanLin (g - α • entry.y) history =
            Matrix.toEuclideanLin (lbfgsHistoryInverseMatrix H0 history) (g - α • entry.y) :=
        ih (g := g - α • entry.y)
      -- First rewrite the recursive `r` term through the induction hypothesis, then close the
      -- newest pair by the already-proved singleton bridge on the realized matrix owner.
      calc
        LBFGS.twoLoop H0.toEuclideanLin g (history ++ [entry])
            =
              let α := entry.rho * inner ℝ entry.s g
              let q := g - α • entry.y
              let r := LBFGS.twoLoop H0.toEuclideanLin q history
              let β := entry.rho * inner ℝ entry.y r
              r + (α - β) • entry.s := by
                exact lbfgsTwoLoopRecursion_snoc_eq_consumeNewest H0 g history entry
        _ =
              let α := entry.rho * inner ℝ entry.s g
              let q := g - α • entry.y
              let r := Matrix.toEuclideanLin (lbfgsHistoryInverseMatrix H0 history) q
              let β := entry.rho * inner ℝ entry.y r
              r + (α - β) • entry.s := by
                dsimp [α]
                rw [hold]
        _ = Matrix.toEuclideanLin (lbfgsHistoryInverseMatrix H0 (history ++ [entry])) g := by
              rw [lbfgsHistoryInverseMatrix_snoc]
              simpa [LBFGS.twoLoop_singleton, lbfgsHistoryInverseMatrix_singleton,
                PiLp.inner_apply, dotProduct, α] using
                (lbfgsTwoLoopRecursion_singleton_eq_historyInverseMatrix_apply
                  (H0 := lbfgsHistoryInverseMatrix H0 history) (g := g) (entry := entry))

/-- Helper for Chapter05 Theorem 5.7.4: the L-BFGS two-loop recursion sends the zero vector to
zero for every stored history. -/
lemma lbfgsTwoLoopRecursion_zero
    (H0 : MatrixN) (history : List (LBFGS.CorrectionPair Point)) :
    LBFGS.twoLoop H0.toEuclideanLin (0 : Point) history = 0 := by
  -- Rewrite the recursion through the realized matrix action and use linearity at the origin.
  rw [lbfgsTwoLoopRecursion_eq_historyInverseMatrix_apply]
  simp

/-- Helper for Chapter05 Theorem 5.7.4: a positive scalar multiple of the identity matrix is
positive definite. -/
lemma posDef_smul_identity
    (c : ℝ) (hc : 0 < c) :
    (c • (1 : MatrixN)).PosDef := by
  have hHerm : (c • (1 : MatrixN)).IsHermitian := by
    simpa [Matrix.isHermitian_iff_isSymm] using (Matrix.isSymm_one.smul c)
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hHerm ?_
  intro x hx
  let xPt : Point := (EuclideanSpace.equiv (Fin n) ℝ).symm x
  have hxPt : xPt ≠ 0 := by
    simpa [xPt] using hx
  have hx_norm_sq_pos : 0 < ‖xPt‖ ^ (2 : ℕ) := by
    have hx_norm_pos : 0 < ‖xPt‖ := norm_pos_iff.mpr hxPt
    positivity
  calc
    dotProduct x ((c • (1 : MatrixN)).mulVec x)
        = c * dotProduct x x := by
            simp [Matrix.smul_mulVec, dotProduct, Finset.mul_sum, mul_assoc, mul_left_comm,
              mul_comm]
    _ = c * ‖xPt‖ ^ (2 : ℕ) := by
          congr 1
          calc
            dotProduct x x = ∑ i, x i ^ (2 : ℕ) := by
              simp [dotProduct, pow_two]
            _ = ‖xPt‖ ^ (2 : ℕ) := by
              simpa [xPt] using (EuclideanSpace.real_norm_sq_eq xPt).symm
    _ > 0 := mul_pos hc hx_norm_sq_pos

/-- Helper for Chapter05 Theorem 5.7.4: the L-BFGS scaling seed `((sᵀy) / ‖y‖²) I` is positive
definite as soon as the secant curvature is positive. -/
lemma lbfgsScalingMatrix_posDef
    (s y : Point)
    (hcurv : 0 < dotProduct s y)
    (hy_ne : y ≠ 0) :
    (LBFGS.scalingMatrix s y).PosDef := by
  have hy_norm_pos : 0 < ‖y‖ ^ (2 : ℕ) := by
    -- The secant vector `y` is nonzero, so the squared scaling denominator is positive.
    exact pow_pos (norm_pos_iff.mpr hy_ne) 2
  have hscale_pos : 0 < dotProduct s y / ‖y‖ ^ (2 : ℕ) := by
    -- The L-BFGS scaling factor is the positive secant curvature divided by a positive norm.
    exact div_pos hcurv hy_norm_pos
  -- Route correction: prove positivity at the owner level by viewing the scaling seed as a
  -- positive scalar multiple of the identity matrix.
  simpa [LBFGS.scalingMatrix] using posDef_smul_identity (n := n) _ hscale_pos

/-- Helper for Chapter05 Theorem 5.7.4: every L-BFGS initial matrix seed is positive definite.
At stage `0` this is the recorded matrix `H0`; afterwards it is the positive scaling seed built
from the most recent secant pair. -/
lemma lbfgsInitialMatrix_posDef
    (f : Point → ℝ) (A : ExactLBFGSMethod f) :
    ∀ k : ℕ, (LBFGS.initialMatrix A.H0 A.s A.y k).PosDef := by
  intro k
  cases k with
  | zero =>
      -- The initial stage uses the recorded positive-definite seed matrix.
      simpa [LBFGS.initialMatrix] using A.H0_posDef
  | succ k =>
      -- Later stages use the scaled identity built from the latest secant pair.
      have hcurv : 0 < dotProduct (A.s k) (A.y k) := by
        exact satisfiesCurvatureCondition_iff_dotProduct_pos.mp (A.curvatureCondition k)
      have hy_ne : A.y k ≠ 0 := by
        intro hy
        simpa [hy] using hcurv.ne'
      simpa [LBFGS.initialMatrix] using lbfgsScalingMatrix_posDef (A.s k) (A.y k) hcurv hy_ne

/-- Helper for Chapter05 Theorem 5.7.4: in an exact L-BFGS run, the recorded gradient can never
vanish at a realized stage because that would force the next secant pair to have zero
curvature. -/
lemma exactLbfgs_gradient_ne_zero
    (f : Point → ℝ) (A : ExactLBFGSMethod f) (k : ℕ) :
    A.g k ≠ 0 := by
  intro hg_zero
  have hd_zero : A.d k = 0 := by
    -- A zero gradient would force the two-loop direction to vanish.
    rw [A.direction_eq k, hg_zero, lbfgsTwoLoopRecursion_zero]
    simp
  have hs_zero : A.s k = 0 := by
    -- The exact step relation then makes the recorded secant displacement zero as well.
    calc
      A.s k = A (k + 1) - A k := A.step_eq k
      _ = (A k + A.α k • A.d k) - A k := by rw [A.update k]
      _ = 0 := by simp [hd_zero]
  have hcurv : 0 < dotProduct (A.s k) (A.y k) := by
    exact satisfiesCurvatureCondition_iff_dotProduct_pos.mp (A.curvatureCondition k)
  -- A zero secant displacement contradicts the positive curvature condition.
  simpa [hs_zero] using hcurv

/-- Helper for Chapter05 Theorem 5.7.4: the realized exact L-BFGS direction is the negative
action of the realized inverse-history matrix on the current gradient. -/
lemma exactLbfgs_direction_eq_historyInverseMatrix
    (f : Point → ℝ) (A : ExactLBFGSMethod f) (k : ℕ) :
    A.d k =
      -Matrix.toEuclideanLin
          (lbfgsHistoryInverseMatrix
            (LBFGS.initialMatrix A.H0 A.s A.y k)
          (LBFGS.historyWindow A.s A.y A.m k))
          (A.g k) := by
  -- Rewrite the algorithmic two-loop recursion through the realized history-matrix action.
  rw [A.direction_eq k, lbfgsTwoLoopRecursion_eq_historyInverseMatrix_apply]

/-- Helper for Chapter05 Theorem 5.7.4: every exact L-BFGS direction is a strict descent
direction because the realized inverse-history matrix stays positive definite. -/
lemma exactLbfgs_searchDirectionDotProduct_neg
    (f : Point → ℝ) (A : ExactLBFGSMethod f) (k : ℕ) :
    dotProduct (A.g k) (A.d k) < 0 := by
  have hHkPos :
      (lbfgsHistoryInverseMatrix
        (LBFGS.initialMatrix A.H0 A.s A.y k)
        (LBFGS.historyWindow A.s A.y A.m k)).PosDef := by
    -- The realized inverse-history matrix stays positive definite along the exact run.
    refine lbfgsHistoryInverseMatrix_posDef
      (H0 := LBFGS.initialMatrix A.H0 A.s A.y k)
      (history := LBFGS.historyWindow A.s A.y A.m k)
      (lbfgsInitialMatrix_posDef f A k) ?_
    intro entry hentry
    exact lbfgsHistoryWindow_entry_curvaturePos f A hentry
  have hg_ne : A.g k ≠ 0 := exactLbfgs_gradient_ne_zero f A k
  have hg_ne' : (A.g k).1 ≠ 0 := by
    simpa using hg_ne
  have hQuadMul :
      0 < dotProduct (A.g k)
        ((lbfgsHistoryInverseMatrix
          (LBFGS.initialMatrix A.H0 A.s A.y k)
          (LBFGS.historyWindow A.s A.y A.m k)).mulVec (A.g k)) := by
    simpa using hHkPos.dotProduct_mulVec_pos hg_ne'
  have hQuad :
      0 < dotProduct (A.g k)
        (Matrix.toEuclideanLin
          (lbfgsHistoryInverseMatrix
            (LBFGS.initialMatrix A.H0 A.s A.y k)
            (LBFGS.historyWindow A.s A.y A.m k))
          (A.g k)) := by
    have hHv :
        (Matrix.toEuclideanLin
          (lbfgsHistoryInverseMatrix
            (LBFGS.initialMatrix A.H0 A.s A.y k)
            (LBFGS.historyWindow A.s A.y A.m k))
          (A.g k)).ofLp =
          (lbfgsHistoryInverseMatrix
            (LBFGS.initialMatrix A.H0 A.s A.y k)
            (LBFGS.historyWindow A.s A.y A.m k)).mulVec (A.g k).ofLp := by
      rw [Matrix.ofLp_toEuclideanLin_apply]
    -- Push the quadratic form from the raw matrix carrier back to the Euclidean owner.
    simpa [dotProduct, hHv] using hQuadMul
  have hNeg :
      -dotProduct (A.g k)
        (Matrix.toEuclideanLin
          (lbfgsHistoryInverseMatrix
            (LBFGS.initialMatrix A.H0 A.s A.y k)
            (LBFGS.historyWindow A.s A.y A.m k))
          (A.g k)) < 0 := by
    linarith
  -- Rewrite the exact L-BFGS direction through the realized inverse-history matrix action.
  rw [exactLbfgs_direction_eq_historyInverseMatrix]
  simpa [PiLp.inner_apply, dotProduct, mul_comm] using hNeg

/-- Helper for Chapter05 Theorem 5.7.4: the Armijo decrease and strict L-BFGS descent keep
every iterate inside the initial lower level set. -/
lemma exactLbfgs_iterates_mem_initialSublevelSet
    (f : Point → ℝ) (A : ExactLBFGSMethod f) :
    ∀ k : ℕ, A k ∈ initialSublevelSet f (A 0) := by
  intro k
  induction k with
  | zero =>
      -- The initial iterate belongs to its own anchored sublevel set.
      simp [initialSublevelSet]
  | succ k ih =>
      have hρ : 0 < A.rho := A.wolfeParameters.rho_pos
      have hα : 0 < A.α k := A.stepSize_pos k
      have hdescent :
          inner ℝ (gradient f (A k)) (A.d k) < 0 := by
        simpa [(A.hasGradientAt k).gradient, PiLp.inner_apply, dotProduct, mul_comm] using
          exactLbfgs_searchDirectionDotProduct_neg f A k
      have hstep :
          f (A (k + 1)) ≤ f (A k) := by
        -- The Armijo right-hand side is strictly below `f (A k)` because all scalar factors in
        -- the descent term have the source signs.
        have hArmijo :
            f (A (k + 1)) ≤ f (A k) + A.rho * A.α k * inner ℝ (gradient f (A k)) (A.d k) := by
          simpa [A.update k, (A.hasGradientAt k).gradient] using A.armijo k
        have hprod_neg : A.rho * A.α k * inner ℝ (gradient f (A k)) (A.d k) < 0 := by
          have hpos : 0 < A.rho * A.α k := by positivity
          exact mul_neg_of_pos_of_neg hpos hdescent
        have hsum_lt :
            f (A k) + A.rho * A.α k * inner ℝ (gradient f (A k)) (A.d k) < f (A k) := by
          linarith
        exact le_trans hArmijo hsum_lt.le
      -- Chain the one-step decrease with the induction hypothesis on the initial level value.
      exact le_trans hstep ih

/-- Helper for Chapter05 Theorem 5.7.4: the secant-ratio bounds from Lemma 5.7.3 control the
rank-one projector coefficient `ρ ‖s‖ ‖y‖` by the same ambient constant `M`. -/
lemma lbfgsProjectorCoefficient_le_of_secantRatioBounds
    (s y : Point) (M : ℝ)
    (hcurv : 0 < dotProduct s y)
    (hs : ‖s‖ ^ (2 : ℕ) / dotProduct s y ≤ M)
    (hy : ‖y‖ ^ (2 : ℕ) / dotProduct s y ≤ M) :
    (dotProduct s y)⁻¹ * (‖s‖ * ‖y‖) ≤ M := by
  have hsq :
      2 * (‖s‖ * ‖y‖) ≤ ‖s‖ ^ (2 : ℕ) + ‖y‖ ^ (2 : ℕ) := by
    -- Use the scalar inequality `2ab ≤ a² + b²` on the secant norms.
    nlinarith [sq_nonneg (‖s‖ - ‖y‖)]
  have hinv_nonneg : 0 ≤ (dotProduct s y)⁻¹ := by
    positivity
  have hscaled :
      (dotProduct s y)⁻¹ * (2 * (‖s‖ * ‖y‖)) ≤
        (dotProduct s y)⁻¹ * (‖s‖ ^ (2 : ℕ) + ‖y‖ ^ (2 : ℕ)) := by
    exact mul_le_mul_of_nonneg_left hsq hinv_nonneg
  have hs' : (dotProduct s y)⁻¹ * ‖s‖ ^ (2 : ℕ) ≤ M := by
    simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hs
  have hy' : (dotProduct s y)⁻¹ * ‖y‖ ^ (2 : ℕ) ≤ M := by
    simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hy
  have hsum :
      (dotProduct s y)⁻¹ * (‖s‖ ^ (2 : ℕ) + ‖y‖ ^ (2 : ℕ)) ≤ 2 * M := by
    calc
      (dotProduct s y)⁻¹ * (‖s‖ ^ (2 : ℕ) + ‖y‖ ^ (2 : ℕ))
          = (dotProduct s y)⁻¹ * ‖s‖ ^ (2 : ℕ) +
              (dotProduct s y)⁻¹ * ‖y‖ ^ (2 : ℕ) := by ring
      _ ≤ M + M := add_le_add hs' hy'
      _ = 2 * M := by ring
  have hhalf :
      (dotProduct s y)⁻¹ * (‖s‖ * ‖y‖) ≤
        ((dotProduct s y)⁻¹ * (2 * (‖s‖ * ‖y‖))) / 2 := by
    ring_nf
    exact le_rfl
  have hdiv :
      ((dotProduct s y)⁻¹ * (2 * (‖s‖ * ‖y‖))) / 2 ≤ M := by
    have htwo : 0 < (2 : ℝ) := by norm_num
    have htrans :
        (dotProduct s y)⁻¹ * (2 * (‖s‖ * ‖y‖)) ≤ 2 * M :=
      le_trans hscaled hsum
    exact (div_le_iff₀ htwo).2 (by simpa [mul_assoc, mul_left_comm, mul_comm] using htrans)
  exact hhalf.trans hdiv

/-- Helper for Chapter05 Theorem 5.7.4: one inverse-BFGS step obeys a coarse affine Frobenius
norm recurrence under the source secant-ratio bounds. -/
lemma bfgsInverseUpdate_norm_le_affine_of_secantRatioBounds
    (H : MatrixN) (s y : Point) (M : ℝ)
    (hM : 0 ≤ M)
    (hcurv : 0 < dotProduct s y)
    (hs : ‖s‖ ^ (2 : ℕ) / dotProduct s y ≤ M)
    (hy : ‖y‖ ^ (2 : ℕ) / dotProduct s y ≤ M) :
    ‖bfgsInverseUpdate H s y‖ ≤
      (max 1 (‖(1 : MatrixN)‖ + M)) ^ (2 : ℕ) * ‖H‖ + M := by
  let C : ℝ := max 1 (‖(1 : MatrixN)‖ + M)
  have hρ_nonneg : 0 ≤ (dotProduct s y)⁻¹ := by
    positivity
  have hρsy :
      (dotProduct s y)⁻¹ * (‖s‖ * ‖y‖) ≤ M :=
    lbfgsProjectorCoefficient_le_of_secantRatioBounds s y M hcurv hs hy
  have hprojRight :
      ‖1 - (dotProduct s y)⁻¹ • Matrix.vecMulVec y s‖ ≤ C := by
    -- Bound the right compact-form projector by `‖I‖ + ρ ‖y sᵀ‖`.
    calc
      ‖1 - (dotProduct s y)⁻¹ • Matrix.vecMulVec y s‖
          ≤ ‖(1 : MatrixN)‖ + ‖(dotProduct s y)⁻¹ • Matrix.vecMulVec y s‖ := by
            simpa [sub_eq_add_neg] using
              norm_add_le (1 : MatrixN) (-((dotProduct s y)⁻¹ • Matrix.vecMulVec y s))
      _ = ‖(1 : MatrixN)‖ + (dotProduct s y)⁻¹ * ‖Matrix.vecMulVec y s‖ := by
            rw [norm_smul, Real.norm_of_nonneg hρ_nonneg]
      _ = ‖(1 : MatrixN)‖ + (dotProduct s y)⁻¹ * (‖y‖ * ‖s‖) := by
            rw [frobenius_norm_vecMulVec_eq]
      _ = ‖(1 : MatrixN)‖ + (dotProduct s y)⁻¹ * (‖s‖ * ‖y‖) := by ring
      _ ≤ ‖(1 : MatrixN)‖ + M := by gcongr
      _ ≤ C := le_max_right _ _
  have hprojLeft :
      ‖1 - (dotProduct s y)⁻¹ • Matrix.vecMulVec s y‖ ≤ C := by
    -- The left projector has the same scalar bound after swapping the outer-product factors.
    calc
      ‖1 - (dotProduct s y)⁻¹ • Matrix.vecMulVec s y‖
          ≤ ‖(1 : MatrixN)‖ + ‖(dotProduct s y)⁻¹ • Matrix.vecMulVec s y‖ := by
            simpa [sub_eq_add_neg] using
              norm_add_le (1 : MatrixN) (-((dotProduct s y)⁻¹ • Matrix.vecMulVec s y))
      _ = ‖(1 : MatrixN)‖ + (dotProduct s y)⁻¹ * ‖Matrix.vecMulVec s y‖ := by
            rw [norm_smul, Real.norm_of_nonneg hρ_nonneg]
      _ = ‖(1 : MatrixN)‖ + (dotProduct s y)⁻¹ * (‖s‖ * ‖y‖) := by
            rw [frobenius_norm_vecMulVec_eq]
      _ ≤ ‖(1 : MatrixN)‖ + M := by gcongr
      _ ≤ C := le_max_right _ _
  have hrank :
      ‖(dotProduct s y)⁻¹ • Matrix.vecMulVec s s‖ ≤ M := by
    -- The remaining rank-one term is controlled by the step-ratio estimate.
    calc
      ‖(dotProduct s y)⁻¹ • Matrix.vecMulVec s s‖
          = (dotProduct s y)⁻¹ * ‖Matrix.vecMulVec s s‖ := by
              rw [norm_smul, Real.norm_of_nonneg hρ_nonneg]
      _ = (dotProduct s y)⁻¹ * (‖s‖ * ‖s‖) := by
            rw [frobenius_norm_vecMulVec_eq]
      _ = (dotProduct s y)⁻¹ * ‖s‖ ^ (2 : ℕ) := by ring
      _ ≤ M := by
            simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hs
  calc
    ‖bfgsInverseUpdate H s y‖
        ≤ ‖((1 - (dotProduct s y)⁻¹ • Matrix.vecMulVec s y) * H) *
              (1 - (dotProduct s y)⁻¹ • Matrix.vecMulVec y s)‖ +
            ‖(dotProduct s y)⁻¹ • Matrix.vecMulVec s s‖ := by
              simpa [bfgsInverseUpdate, Matrix.mul_assoc] using
                norm_add_le
                  (((1 - (dotProduct s y)⁻¹ • Matrix.vecMulVec s y) * H) *
                    (1 - (dotProduct s y)⁻¹ • Matrix.vecMulVec y s))
                  ((dotProduct s y)⁻¹ • Matrix.vecMulVec s s)
    _ ≤ ‖1 - (dotProduct s y)⁻¹ • Matrix.vecMulVec s y‖ * ‖H‖ *
            ‖1 - (dotProduct s y)⁻¹ • Matrix.vecMulVec y s‖ + M := by
          have hmul :
              ‖((1 - (dotProduct s y)⁻¹ • Matrix.vecMulVec s y) * H) *
                    (1 - (dotProduct s y)⁻¹ • Matrix.vecMulVec y s)‖
                ≤ ‖1 - (dotProduct s y)⁻¹ • Matrix.vecMulVec s y‖ * ‖H‖ *
                    ‖1 - (dotProduct s y)⁻¹ • Matrix.vecMulVec y s‖ := by
            calc
              ‖((1 - (dotProduct s y)⁻¹ • Matrix.vecMulVec s y) * H) *
                    (1 - (dotProduct s y)⁻¹ • Matrix.vecMulVec y s)‖
                  ≤ ‖(1 - (dotProduct s y)⁻¹ • Matrix.vecMulVec s y) * H‖ *
                      ‖1 - (dotProduct s y)⁻¹ • Matrix.vecMulVec y s‖ := by
                        exact norm_mul_le _ _
              _ ≤ (‖1 - (dotProduct s y)⁻¹ • Matrix.vecMulVec s y‖ * ‖H‖) *
                      ‖1 - (dotProduct s y)⁻¹ • Matrix.vecMulVec y s‖ := by
                        gcongr
                        exact norm_mul_le _ _
              _ = ‖1 - (dotProduct s y)⁻¹ • Matrix.vecMulVec s y‖ * ‖H‖ *
                    ‖1 - (dotProduct s y)⁻¹ • Matrix.vecMulVec y s‖ := by ring
          linarith
    _ ≤ C ^ (2 : ℕ) * ‖H‖ + M := by
          have hC_nonneg : 0 ≤ C := le_trans (by norm_num) (le_max_left _ _)
          have hprod :
              ‖1 - (dotProduct s y)⁻¹ • Matrix.vecMulVec s y‖ * ‖H‖ *
                  ‖1 - (dotProduct s y)⁻¹ • Matrix.vecMulVec y s‖
                ≤ C ^ (2 : ℕ) * ‖H‖ := by
            calc
              ‖1 - (dotProduct s y)⁻¹ • Matrix.vecMulVec s y‖ * ‖H‖ *
                  ‖1 - (dotProduct s y)⁻¹ • Matrix.vecMulVec y s‖
                  ≤ (C * ‖H‖) * C := by
                      gcongr
              _ = C ^ (2 : ℕ) * ‖H‖ := by ring
          linarith

/-- Helper for Chapter05 Theorem 5.7.4: the recursive scalar budget induced by the one-step
inverse-BFGS norm estimate. -/
def lbfgsHistoryInverseNormBudget (K C M : ℝ) : ℕ → ℝ
  | 0 => K
  | ℓ + 1 => C ^ (2 : ℕ) * lbfgsHistoryInverseNormBudget K C M ℓ + M

/-- Helper for Chapter05 Theorem 5.7.4: the norm-budget recursion stays nonnegative once the
seed bound and the scalar coefficients are nonnegative. -/
lemma lbfgsHistoryInverseNormBudget_nonneg
    {K C M : ℝ}
    (hK : 0 ≤ K) (hC : 0 ≤ C) (hM : 0 ≤ M) :
    ∀ ℓ : ℕ, 0 ≤ lbfgsHistoryInverseNormBudget K C M ℓ := by
  intro ℓ
  induction ℓ with
  | zero =>
      simpa [lbfgsHistoryInverseNormBudget] using hK
  | succ ℓ ih =>
      -- Each recursive step adds a nonnegative forcing term to a nonnegative predecessor.
      simpa [lbfgsHistoryInverseNormBudget] using
        add_nonneg (mul_nonneg (pow_nonneg hC _) ih) hM

/-- Helper for Chapter05 Theorem 5.7.4: once `C ≥ 1`, the recursive norm budget is monotone in
the history length. -/
lemma lbfgsHistoryInverseNormBudget_mono
    {K C M : ℝ}
    (hK : 0 ≤ K) (hC : 1 ≤ C) (hM : 0 ≤ M) :
    Monotone (lbfgsHistoryInverseNormBudget K C M) := by
  intro a b hab
  induction hab with
  | refl =>
      exact le_rfl
  | @step b hab ih =>
      have hnonneg :
          0 ≤ lbfgsHistoryInverseNormBudget K C M b :=
        lbfgsHistoryInverseNormBudget_nonneg hK (le_trans (by norm_num) hC) hM b
      have hstep :
          lbfgsHistoryInverseNormBudget K C M b ≤
            lbfgsHistoryInverseNormBudget K C M (b + 1) := by
        -- The recurrence is increasing because `C² ≥ 1` and the forcing term is nonnegative.
        calc
          lbfgsHistoryInverseNormBudget K C M b
              ≤ C ^ (2 : ℕ) * lbfgsHistoryInverseNormBudget K C M b := by
                  have hC2 : 1 ≤ C ^ (2 : ℕ) := by
                    nlinarith [hC]
                  have := (mul_le_mul_of_nonneg_right hC2 hnonneg)
                  simpa using this
          _ ≤ C ^ (2 : ℕ) * lbfgsHistoryInverseNormBudget K C M b + M := by
                exact le_add_of_nonneg_right hM
          _ = lbfgsHistoryInverseNormBudget K C M (b + 1) := by
                simp [lbfgsHistoryInverseNormBudget]
      exact ih.trans hstep

/-- Helper for Chapter05 Theorem 5.7.4: folding inverse-BFGS updates over a stored L-BFGS
history satisfies the coarse recursive Frobenius norm budget induced by the one-step estimate. -/
lemma lbfgsHistoryInverseMatrix_norm_le_of_entryBounds
    (H0 : MatrixN) (history : List (LBFGS.CorrectionPair Point)) (K M : ℝ)
    (hK : ‖H0‖ ≤ K)
    (hM : 0 ≤ M)
    (hentry :
      ∀ entry ∈ history,
        0 < dotProduct entry.s entry.y ∧
          ‖entry.s‖ ^ (2 : ℕ) / dotProduct entry.s entry.y ≤ M ∧
          ‖entry.y‖ ^ (2 : ℕ) / dotProduct entry.s entry.y ≤ M) :
    ‖lbfgsHistoryInverseMatrix H0 history‖ ≤
      lbfgsHistoryInverseNormBudget K (max 1 (‖(1 : MatrixN)‖ + M)) M history.length := by
  induction history using List.reverseRecOn with
  | nil =>
      -- The empty history is bounded by the seed budget.
      simpa [lbfgsHistoryInverseMatrix, lbfgsHistoryInverseNormBudget] using hK
  | append_singleton history entry ih =>
      have hold :
          ‖lbfgsHistoryInverseMatrix H0 history‖ ≤
            lbfgsHistoryInverseNormBudget K (max 1 (‖(1 : MatrixN)‖ + M)) M history.length := by
        -- Restrict the entrywise bounds to the older snoc-truncated history.
        apply ih
        intro oldEntry holdEntry
        exact hentry oldEntry (by simp [holdEntry])
      rcases hentry entry (by simp) with ⟨hcurv, hs, hy⟩
      -- Apply the one-step affine recurrence to the realized older history matrix.
      rw [lbfgsHistoryInverseMatrix_snoc]
      calc
        ‖bfgsInverseUpdate (lbfgsHistoryInverseMatrix H0 history) entry.s entry.y‖
            ≤ (max 1 (‖(1 : MatrixN)‖ + M)) ^ (2 : ℕ) *
                ‖lbfgsHistoryInverseMatrix H0 history‖ + M :=
              bfgsInverseUpdate_norm_le_affine_of_secantRatioBounds
                (lbfgsHistoryInverseMatrix H0 history) entry.s entry.y M hM hcurv hs hy
        _ ≤ (max 1 (‖(1 : MatrixN)‖ + M)) ^ (2 : ℕ) *
              lbfgsHistoryInverseNormBudget K (max 1 (‖(1 : MatrixN)‖ + M)) M history.length +
              M := by
                gcongr
        _ = lbfgsHistoryInverseNormBudget K (max 1 (‖(1 : MatrixN)‖ + M)) M ((history ++ [entry]).length) := by
              simp [lbfgsHistoryInverseNormBudget]

/-- Helper for Chapter05 Theorem 5.7.4: the realized Hessian-history fold obtained by applying
the Hessian-side BFGS update from oldest to newest. -/
def lbfgsHistoryHessianMatrix
    (B0 : MatrixN) (history : List (LBFGS.CorrectionPair Point)) : MatrixN :=
  history.foldl (fun B entry ↦ bfgsHessianUpdate B entry.s entry.y) B0

/-- Helper for Chapter05 Theorem 5.7.4: the empty realized Hessian history leaves the seed
matrix unchanged. -/
@[simp] theorem lbfgsHistoryHessianMatrix_nil
    (B0 : MatrixN) :
    lbfgsHistoryHessianMatrix B0 [] = B0 :=
  rfl

/-- Helper for Chapter05 Theorem 5.7.4: appending one newest secant pair applies one more
Hessian-side BFGS update to the realized Hessian-history fold. -/
@[simp] theorem lbfgsHistoryHessianMatrix_snoc
    (B0 : MatrixN) (history : List (LBFGS.CorrectionPair Point))
    (entry : LBFGS.CorrectionPair Point) :
    lbfgsHistoryHessianMatrix B0 (history ++ [entry]) =
      bfgsHessianUpdate (lbfgsHistoryHessianMatrix B0 history) entry.s entry.y := by
  -- Re-express the fold over a snoc list so the trace estimate can induct on the realized owner.
  simp [lbfgsHistoryHessianMatrix, List.foldl_append]

/-- Helper for Chapter05 Theorem 5.7.4: the Hessian-side BFGS update preserves positive
definiteness under positive secant curvature. -/
lemma bfgsHessianUpdate_posDef_of_posDef_of_curvature
    (B : MatrixN) (hB : B.PosDef) (s y : Point) (hcurv : 0 < dotProduct s y) :
    (bfgsHessianUpdate B s y).PosDef := by
  have hBase :
      dfpInverseUpdate B y s = bfgsHessianUpdate B s y := by
    -- Exchange the secant data once so the Hessian-side BFGS owner matches the inverse-side DFP
    -- positivity theorem already available from Exercise 5.3.
    simpa [dfpInverseUpdate, Matrix.toEuclideanLin, Matrix.toLpLin_apply, dotProduct_comm] using
      (bfgsHessianUpdate_eq_explicitBase B hB.isHermitian s y).symm
  -- Reuse the positive-definite DFP inverse theorem after swapping `(s, y)`.
  rw [← hBase]
  exact dfpInverseUpdate_posDef_of_posDef_of_curvature B hB y s
    (by simpa [dotProduct_comm] using hcurv)

/-- Helper for Chapter05 Theorem 5.7.4: a realized Hessian-history fold stays positive definite
when the seed matrix is positive definite and every stored secant pair has positive curvature. -/
lemma lbfgsHistoryHessianMatrix_posDef
    (B0 : MatrixN) (history : List (LBFGS.CorrectionPair Point))
    (hB0 : B0.PosDef)
    (hcurv : ∀ entry ∈ history, 0 < dotProduct entry.s entry.y) :
    (lbfgsHistoryHessianMatrix B0 history).PosDef := by
  induction history generalizing B0 with
  | nil =>
      simpa [lbfgsHistoryHessianMatrix] using hB0
  | cons entry history ih =>
      have hentry : 0 < dotProduct entry.s entry.y := hcurv entry (by simp)
      have hnext :
          (bfgsHessianUpdate B0 entry.s entry.y).PosDef :=
        bfgsHessianUpdate_posDef_of_posDef_of_curvature B0 hB0 entry.s entry.y hentry
      have htail :
          ∀ tailEntry ∈ history, 0 < dotProduct tailEntry.s tailEntry.y := by
        intro tailEntry htailEntry
        exact hcurv tailEntry (by simp [htailEntry])
      simpa [lbfgsHistoryHessianMatrix, List.foldl_cons] using
        ih (B0 := bfgsHessianUpdate B0 entry.s entry.y) hnext htail

/-- Helper for Chapter05 Theorem 5.7.4: one Hessian-side BFGS update increases the matrix trace
by at most the source secant-ratio constant `M`. -/
lemma bfgsHessianUpdate_trace_le_add_of_secantRatioBound
    (B : MatrixN) (hB : B.PosDef) (s y : Point) (M : ℝ)
    (hcurv : 0 < dotProduct s y)
    (hy : ‖y‖ ^ (2 : ℕ) / dotProduct s y ≤ M) :
    Matrix.trace (bfgsHessianUpdate B s y) ≤ Matrix.trace B + M := by
  have hs_ne : s ≠ 0 := by
    intro hs_zero
    simpa [hs_zero] using hcurv.ne'
  have hs_ne' : s.1 ≠ 0 := by
    simpa using hs_ne
  have hsBs_pos : 0 < dotProduct s (B.mulVec s) := by
    -- Positive definiteness makes the BFGS subtractive denominator strictly positive.
    simpa [dotProduct] using hB.dotProduct_mulVec_pos hs_ne'
  have hBsSq :
      0 ≤ ‖Matrix.toEuclideanLin B s‖ ^ (2 : ℕ) / dotProduct s (Matrix.toEuclideanLin B s) := by
    exact div_nonneg (sq_nonneg ‖Matrix.toEuclideanLin B s‖) hsBs_pos.le
  have htrace :
      Matrix.trace (bfgsHessianUpdate B s y) =
        Matrix.trace B + ‖y‖ ^ (2 : ℕ) / dotProduct s y -
          ‖Matrix.toEuclideanLin B s‖ ^ (2 : ℕ) / dotProduct s (Matrix.toEuclideanLin B s) := by
    -- Expand the symmetric Hessian-side update once so the trace only sees rank-one terms.
    rw [bfgsHessianUpdate_eq_explicitBase B hB.isHermitian s y]
    simp [sub_eq_add_neg, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_vecMulVec,
      EuclideanSpace.real_norm_sq_eq, dotProduct, div_eq_mul_inv, Matrix.toEuclideanLin,
      Matrix.toLpLin_apply, hcurv.ne', hsBs_pos.ne']
    ring
  calc
    Matrix.trace (bfgsHessianUpdate B s y)
        = Matrix.trace B + ‖y‖ ^ (2 : ℕ) / dotProduct s y -
            ‖Matrix.toEuclideanLin B s‖ ^ (2 : ℕ) / dotProduct s (Matrix.toEuclideanLin B s) :=
      htrace
    _ ≤ Matrix.trace B + ‖y‖ ^ (2 : ℕ) / dotProduct s y := by
          linarith
    _ ≤ Matrix.trace B + M := by
          gcongr

/-- Helper for Chapter05 Theorem 5.7.4: folding Hessian-side BFGS updates over a stored L-BFGS
history gives a linear trace budget controlled only by the seed trace and the secant-ratio
constant. -/
lemma lbfgsHistoryHessianMatrix_trace_le_of_entryBounds
    (B0 : MatrixN) (history : List (LBFGS.CorrectionPair Point)) (B0Bound M : ℝ)
    (hB0 : B0.PosDef)
    (htrace0 : Matrix.trace B0 ≤ B0Bound)
    (hentry :
      ∀ entry ∈ history,
        0 < dotProduct entry.s entry.y ∧
          ‖entry.y‖ ^ (2 : ℕ) / dotProduct entry.s entry.y ≤ M) :
    Matrix.trace (lbfgsHistoryHessianMatrix B0 history) ≤ B0Bound + history.length * M := by
  induction history generalizing B0 B0Bound with
  | nil =>
      simpa [lbfgsHistoryHessianMatrix] using htrace0
  | cons entry history ih =>
      rcases hentry entry (by simp) with ⟨hcurv, hy⟩
      have hnextPos :
          (bfgsHessianUpdate B0 entry.s entry.y).PosDef :=
        bfgsHessianUpdate_posDef_of_posDef_of_curvature B0 hB0 entry.s entry.y hcurv
      have hnextTrace :
          Matrix.trace (bfgsHessianUpdate B0 entry.s entry.y) ≤ B0Bound + M := by
        -- The newest update contributes at most one additional `M` to the trace budget.
        calc
          Matrix.trace (bfgsHessianUpdate B0 entry.s entry.y) ≤ Matrix.trace B0 + M :=
            bfgsHessianUpdate_trace_le_add_of_secantRatioBound B0 hB0 entry.s entry.y M hcurv hy
          _ ≤ B0Bound + M := by linarith
      have htail :
          ∀ tailEntry ∈ history,
            0 < dotProduct tailEntry.s tailEntry.y ∧
              ‖tailEntry.y‖ ^ (2 : ℕ) / dotProduct tailEntry.s tailEntry.y ≤ M := by
        intro tailEntry htailEntry
        exact hentry tailEntry (by simp [htailEntry])
      -- Push the newest trace increment into the induction hypothesis on the remaining fold.
      simpa [lbfgsHistoryHessianMatrix, List.foldl_cons, Nat.succ_eq_add_one,
        add_assoc, add_left_comm, add_comm, one_mul, add_mul, mul_add] using
        ih
          (B0 := bfgsHessianUpdate B0 entry.s entry.y)
          (B0Bound := B0Bound + M)
          hnextPos hnextTrace htail

/-- Helper for Chapter05 Theorem 5.7.4: a positive-definite matrix satisfies the weighted
Cauchy-Schwarz inequality on the Euclidean dot-product surface. -/
lemma posDefMatrixCauchySchwarz
    (A : MatrixN) (hA : A.PosDef) (x y : Point) :
    |dotProduct x (A.mulVec y)| ≤
      Real.sqrt (dotProduct x (A.mulVec x)) * Real.sqrt (dotProduct y (A.mulVec y)) := by
  have hsymmBilin : A.toBilin'.IsSymm := by
    rw [Matrix.isSymm_toBilin'_iff_isSymm]
    simpa using hA.isHermitian
  have hsq := A.toBilin'.apply_sq_le_of_symm
      (fun z ↦ by
        -- Repackage positive definiteness as nonnegativity of the associated quadratic form.
        simpa [Matrix.toBilin'_apply', Matrix.toQuadraticForm', Matrix.toLinearMap₂'_apply'] using
          hA.toQuadraticForm'.nonneg z)
      (show LinearMap.IsSymm A.toBilin' from ⟨hsymmBilin.eq⟩)
      x y
  have hxx : 0 ≤ dotProduct x (A.mulVec x) := by
    -- The diagonal quadratic term is nonnegative under positive definiteness.
    simpa [Matrix.toQuadraticForm', Matrix.toLinearMap₂'_apply'] using hA.toQuadraticForm'.nonneg x
  have hyy : 0 ≤ dotProduct y (A.mulVec y) := by
    -- The second diagonal quadratic term is handled the same way.
    simpa [Matrix.toQuadraticForm', Matrix.toLinearMap₂'_apply'] using hA.toQuadraticForm'.nonneg y
  have habs_sq :
      |dotProduct x (A.mulVec y)| ^ 2 ≤ dotProduct x (A.mulVec x) * dotProduct y (A.mulVec y) := by
    -- Convert the bilinear-form Cauchy-Schwarz inequality back to matrix dot products.
    simpa [Matrix.toBilin'_apply', sq_abs] using hsq
  have hsqrt :
      (Real.sqrt (dotProduct x (A.mulVec x)) * Real.sqrt (dotProduct y (A.mulVec y))) ^ 2 =
        dotProduct x (A.mulVec x) * dotProduct y (A.mulVec y) := by
    -- Squaring the right-hand side removes the square roots because both quadratic terms
    -- are already nonnegative.
    calc
      (Real.sqrt (dotProduct x (A.mulVec x)) * Real.sqrt (dotProduct y (A.mulVec y))) ^ 2 =
          (Real.sqrt (dotProduct x (A.mulVec x))) ^ 2 *
            (Real.sqrt (dotProduct y (A.mulVec y))) ^ 2 := by ring
      _ = dotProduct x (A.mulVec x) * dotProduct y (A.mulVec y) := by
        rw [Real.sq_sqrt hxx, Real.sq_sqrt hyy]
  exact le_of_sq_le_sq (hsqrt.symm ▸ habs_sq) (by positivity)

/-- Helper for Chapter05 Theorem 5.7.4: the finite positive-definite spectral range attains a
greatest eigenvalue as soon as `Fin n` is nonempty. -/
lemma posDefGreatestEigenvalueExists
    (A : MatrixN) (hA : A.PosDef) (hNonempty : Nonempty (Fin n)) :
    ∃ lambdaMax, IsGreatest (Set.range (posDefEigenvalues A hA)) lambdaMax := by
  classical
  let s : Set ℝ := Set.range (posDefEigenvalues A hA)
  have hFinite : s.Finite := by
    -- The positive-definite eigenvalue family is indexed by a finite type.
    simpa [s] using (Set.finite_range (posDefEigenvalues A hA))
  have hRangeNonempty : s.Nonempty := by
    let i0 : Fin n := Classical.choice hNonempty
    exact ⟨posDefEigenvalues A hA i0, ⟨i0, rfl⟩⟩
  -- Compactness upgrades the finite range to an actual top eigenvalue.
  obtain ⟨lambdaMax, hMax⟩ := hFinite.isCompact.exists_isGreatest hRangeNonempty
  exact ⟨lambdaMax, by simpa [s] using hMax⟩

/-- Helper for Chapter05 Theorem 5.7.4: the quadratic form of a positive-definite matrix is
bounded above by its trace times the Euclidean norm square. -/
lemma quadraticForm_le_trace_mul_normSq_of_posDef
    (A : MatrixN) (hA : A.PosDef) (x : Point) :
    dotProduct x (A.mulVec x) ≤ Matrix.trace A * ‖x‖ ^ (2 : ℕ) := by
  by_cases hx : x = 0
  · -- The zero vector gives the trivial quadratic-form bound.
    simp [hx]
  · have hNonempty : Nonempty (Fin n) := by
      by_contra hEmpty
      apply hx
      ext i
      exact (hEmpty ⟨i⟩).elim
    rcases posDefGreatestEigenvalueExists A hA hNonempty with ⟨lambdaMax, hLambdaMax⟩
    have hRay :=
      euclideanRayleighQuotient_le_greatestPosDefEigenvalue A hA lambdaMax hLambdaMax x hx
    have hxnorm_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hQuad : dotProduct x (A.mulVec x) ≤ lambdaMax * ‖x‖ ^ (2 : ℕ) := by
      -- Clear the positive Rayleigh denominator to isolate the top-eigenvalue budget.
      exact (div_le_iff₀ (pow_pos hxnorm_pos 2)).mp hRay
    have hTrace : lambdaMax ≤ Matrix.trace A := by
      rcases hLambdaMax.1 with ⟨i, hi⟩
      calc
        lambdaMax = posDefEigenvalues A hA i := hi.symm
        _ ≤ ∑ j : Fin n, posDefEigenvalues A hA j := by
              have hNonneg : ∀ j : Fin n, 0 ≤ (posDefEigenvalues A hA j : ℝ) := by
                intro j
                exact (hA.eigenvalues_pos j).le
              -- The trace is the sum of nonnegative eigenvalues, so it dominates any one term.
              simpa using Finset.single_le_sum (fun j _ ↦ hNonneg j) (Finset.mem_univ i)
        _ = Matrix.trace A := by
              rw [hA.isHermitian.trace_eq_sum_eigenvalues]
              simp [posDefEigenvalues_def]
    calc
      dotProduct x (A.mulVec x) ≤ lambdaMax * ‖x‖ ^ (2 : ℕ) := hQuad
      _ ≤ Matrix.trace A * ‖x‖ ^ (2 : ℕ) := by
        gcongr

/-- Helper for Chapter05 Theorem 5.7.4: if `B` acts as a left inverse of `H`, then one
Hessian-side BFGS update composed with the matching inverse-side BFGS update still acts as the
identity. -/
lemma bfgsHessianUpdate_comp_bfgsInverseUpdate_apply
    (B H : MatrixN) (s y z : Point)
    (hB : B.PosDef)
    (hLeftInv : ∀ u : Point, Matrix.toEuclideanLin B (Matrix.toEuclideanLin H u) = u)
    (hcurv : 0 < dotProduct s y) :
    Matrix.toEuclideanLin (bfgsHessianUpdate B s y)
      (Matrix.toEuclideanLin (bfgsInverseUpdate H s y) z) = z := by
  let α : ℝ := (dotProduct s y)⁻¹ * dotProduct s z
  let q : Point := z - α • y
  let r : Point := Matrix.toEuclideanLin H q
  let β : ℝ := (dotProduct s y)⁻¹ * dotProduct y r
  let entry : LBFGS.CorrectionPair Point := { s := s, y := y }
  have hBsymm : B.IsSymm := by
    simpa using hB.isHermitian
  have hs_ne : s ≠ 0 := by
    intro hs_zero
    simpa [hs_zero] using hcurv.ne'
  have hsBs_pos : 0 < dotProduct s (Matrix.toEuclideanLin B s) := by
    have hs_ne' : s.1 ≠ 0 := by
      simpa using hs_ne
    simpa [dotProduct] using hB.dotProduct_mulVec_pos hs_ne'
  have hSeedLeftInv : Matrix.toEuclideanLin B r = q := by
    -- Reuse the seed left-inverse hypothesis at the intermediate backward-loop vector `q`.
    simpa [r] using hLeftInv q
  have hBs_r :
      dotProduct (Matrix.toEuclideanLin B s) r = dotProduct s q := by
    -- Move the Hessian action across the dot product and then apply the seed left inverse.
    calc
      dotProduct (Matrix.toEuclideanLin B s) r
          = dotProduct r (Matrix.toEuclideanLin B s) := by rw [dotProduct_comm]
      _ = dotProduct s (Matrix.toEuclideanLin B.transpose r) := by
            simpa [Matrix.toEuclideanLin_apply] using
              (Matrix.dotProduct_transpose_mulVec B s r).symm
      _ = dotProduct s (Matrix.toEuclideanLin B r) := by
            simpa [hBsymm.eq]
      _ = dotProduct s q := by rw [hSeedLeftInv]
  have hBs_r_zero :
      dotProduct (Matrix.toEuclideanLin B s) r = 0 := by
    have hα_mul : α * dotProduct s y = dotProduct s z := by
      dsimp [α]
      field_simp [hcurv.ne']
    calc
      dotProduct (Matrix.toEuclideanLin B s) r = dotProduct s q := hBs_r
      _ = dotProduct s z - α * dotProduct s y := by
            simp [q, dotProduct_sub, dotProduct_smul, dotProduct_comm]
      _ = 0 := by rw [hα_mul]; ring
  have hInvApply :
      Matrix.toEuclideanLin (bfgsInverseUpdate H s y) z = r + (α - β) • s := by
    -- Rewrite the singleton two-loop recursion through the realized one-step inverse update.
    have hLoop :
        LBFGS.twoLoop H.toEuclideanLin z [entry] = r + (α - β) • s := by
      simp only [LBFGS.twoLoop_singleton, α, q, r, β, entry, LBFGS.rho_eq_dotProduct,
        PiLp.inner_apply, Real.inner_apply, dotProduct]
    calc
      Matrix.toEuclideanLin (bfgsInverseUpdate H s y) z
          = LBFGS.twoLoop H.toEuclideanLin z [entry] := by
              symm
              simpa [entry, lbfgsHistoryInverseMatrix_singleton] using
                (lbfgsTwoLoopRecursion_singleton_eq_historyInverseMatrix_apply
                  (H0 := H) (g := z) (entry := entry))
      _ = r + (α - β) • s := hLoop
  have hRankOneTerm :
      Matrix.toEuclideanLin ((dotProduct y s)⁻¹ • Matrix.vecMulVec y y)
        (r + (α - β) • s) = α • y := by
    -- The secant rank-one term contributes exactly the total forward coefficient `α`.
    rw [scaledVecMulVecSelf_apply]
    have hcoeff :
        (dotProduct y s)⁻¹ *
            dotProduct y (r + (α - β) • s) = α := by
      have hys : dotProduct y s = dotProduct s y := by rw [dotProduct_comm]
      have hys_ne : dotProduct y s ≠ 0 := by simpa [hys] using hcurv.ne'
      have hβEq : (dotProduct y s)⁻¹ * dotProduct y r = β := by
        dsimp [β]
        rw [hys]
      have hcancel : (dotProduct y s)⁻¹ * dotProduct y s = 1 := by
        field_simp [hys_ne]
      calc
        (dotProduct y s)⁻¹ * dotProduct y (r + (α - β) • s)
            = (dotProduct y s)⁻¹ * (dotProduct y r + (α - β) * dotProduct y s) := by
                simp [dotProduct_add, dotProduct_smul, smul_eq_mul]
        _ = (dotProduct y s)⁻¹ * dotProduct y r +
              ((dotProduct y s)⁻¹ * dotProduct y s) * (α - β) := by ring
        _ = β + (α - β) := by rw [hβEq, hcancel, one_mul]
        _ = α := by ring
    simpa using congrArg (fun t : ℝ ↦ t • y) hcoeff
  have hSandwichTerm :
      Matrix.toEuclideanLin
          ((dotProduct s (Matrix.toEuclideanLin B s))⁻¹ • (B * Matrix.vecMulVec s s * B))
          (r + (α - β) • s) =
        (α - β) • Matrix.toEuclideanLin B s := by
    -- The Hessian-side secant sandwich only sees the final `s` component because the `r` part
    -- is orthogonal to `B s`.
    have hdot :
        dotProduct (Matrix.toEuclideanLin B s) (r + (α - β) • s) =
          (α - β) * dotProduct s (Matrix.toEuclideanLin B s) := by
      calc
        dotProduct (Matrix.toEuclideanLin B s) (r + (α - β) • s)
            = dotProduct (Matrix.toEuclideanLin B s) r +
                (α - β) * dotProduct (Matrix.toEuclideanLin B s) s := by
                  simp [dotProduct_add, dotProduct_smul]
        _ = (α - β) * dotProduct s (Matrix.toEuclideanLin B s) := by
              rw [hBs_r_zero, zero_add, dotProduct_comm]
    calc
      Matrix.toEuclideanLin
          ((dotProduct s (Matrix.toEuclideanLin B s))⁻¹ • (B * Matrix.vecMulVec s s * B))
          (r + (α - β) • s)
          =
        Matrix.toEuclideanLin
          ((dotProduct s (Matrix.toEuclideanLin B s))⁻¹ •
            Matrix.vecMulVec (Matrix.toEuclideanLin B s) (Matrix.toEuclideanLin B s))
          (r + (α - β) • s) := by
            rw [symmetricSandwich_eq_rankOneOfMulVec hBsymm s]
      _ = (α - β) • Matrix.toEuclideanLin B s := by
            rw [scaledVecMulVecSelf_apply]
            have hcoeff :
                (dotProduct s (Matrix.toEuclideanLin B s))⁻¹ *
                    dotProduct (Matrix.toEuclideanLin B s) (r + (α - β) • s) = α - β := by
              rw [hdot]
              field_simp [hsBs_pos.ne']
            simpa using congrArg (fun t : ℝ ↦ t • Matrix.toEuclideanLin B s) hcoeff
  -- Expand the Hessian-side update once and cancel the matched secant correction terms.
  calc
    Matrix.toEuclideanLin (bfgsHessianUpdate B s y)
        (Matrix.toEuclideanLin (bfgsInverseUpdate H s y) z)
        = Matrix.toEuclideanLin (bfgsHessianUpdate B s y) (r + (α - β) • s) := by
            rw [hInvApply]
    _ = Matrix.toEuclideanLin B (r + (α - β) • s) +
          Matrix.toEuclideanLin ((dotProduct y s)⁻¹ • Matrix.vecMulVec y y)
            (r + (α - β) • s) -
          Matrix.toEuclideanLin
            ((dotProduct s (Matrix.toEuclideanLin B s))⁻¹ • (B * Matrix.vecMulVec s s * B))
            (r + (α - β) • s) := by
              simp [bfgsHessianUpdate, sub_eq_add_neg]
    _ = (q + (α - β) • Matrix.toEuclideanLin B s) + α • y -
          (α - β) • Matrix.toEuclideanLin B s := by
            rw [LinearMap.map_add, LinearMap.map_smul, hSeedLeftInv, hRankOneTerm, hSandwichTerm]
    _ = q + α • y := by abel
    _ = z := by
          simp [q]

/-- Helper for Chapter05 Theorem 5.7.4: the companion Hessian-side history fold acts as a left
inverse on the realized inverse-history fold. -/
lemma lbfgsHistoryHessianMatrix_comp_historyInverseMatrix_apply
    (B0 H0 : MatrixN) (history : List (LBFGS.CorrectionPair Point))
    (hB0 : B0.PosDef)
    (hBH0 : B0 * H0 = 1)
    (hcurv : ∀ entry ∈ history, 0 < dotProduct entry.s entry.y) :
    ∀ z : Point,
      Matrix.toEuclideanLin (lbfgsHistoryHessianMatrix B0 history)
        (Matrix.toEuclideanLin (lbfgsHistoryInverseMatrix H0 history) z) = z := by
  induction history using List.reverseRecOn generalizing B0 H0 with
  | nil =>
      intro z
      -- The empty folds are exactly the seed pair `B0` and `H0`.
      simpa [lbfgsHistoryHessianMatrix, lbfgsHistoryInverseMatrix, hBH0,
        Matrix.toEuclideanLin_apply, Matrix.mulVec_mulVec]
  | append_singleton history entry ih =>
      intro z
      have hcurvHistory :
          ∀ oldEntry ∈ history, 0 < dotProduct oldEntry.s oldEntry.y := by
        intro oldEntry holdEntry
        exact hcurv oldEntry (by simp [holdEntry])
      have hCurvEntry : 0 < dotProduct entry.s entry.y := hcurv entry (by simp)
      have hBHistoryPos :
          (lbfgsHistoryHessianMatrix B0 history).PosDef :=
        lbfgsHistoryHessianMatrix_posDef B0 history hB0 hcurvHistory
      have hHistoryLeftInv :
          ∀ u : Point,
            Matrix.toEuclideanLin (lbfgsHistoryHessianMatrix B0 history)
              (Matrix.toEuclideanLin (lbfgsHistoryInverseMatrix H0 history) u) = u := by
        intro u
        exact ih B0 H0 hB0 hBH0 hcurvHistory u
      -- Push the newest correction pair through the old companion inverse interface.
      rw [lbfgsHistoryHessianMatrix_snoc, lbfgsHistoryInverseMatrix_snoc]
      exact
        bfgsHessianUpdate_comp_bfgsInverseUpdate_apply
          (B := lbfgsHistoryHessianMatrix B0 history)
          (H := lbfgsHistoryInverseMatrix H0 history)
          (s := entry.s) (y := entry.y) (z := z)
          hBHistoryPos hHistoryLeftInv hCurvEntry

/-- Helper for Chapter05 Theorem 5.7.4: a positive-definite matrix pair with a bounded
left-inverse trace and inverse-history norm yields a uniform lower bound on the cosine angle
between `-H g` and `-g`. -/
lemma cosAngleLowerBound_of_traceNormBounds
    (H B : MatrixN) (g : Point)
    (hH : H.PosDef) (hB : B.PosDef)
    (hBridge : Matrix.toEuclideanLin B (Matrix.toEuclideanLin H g) = g)
    {K T : ℝ}
    (hNorm : ‖H‖ ≤ K)
    (hTrace : Matrix.trace B ≤ T)
    (hg : g ≠ 0)
    (hKpos : 0 < K)
    (hTpos : 0 < T) :
    inner ℝ g (-Matrix.toEuclideanLin H g) < 0 ∧
      1 / (T * K) ≤ Real.cos (InnerProductGeometry.angle (-Matrix.toEuclideanLin H g) (-g)) := by
  have hg_ne' : g.1 ≠ 0 := by
    simpa using hg
  have hHg_pos : 0 < dotProduct g (Matrix.toEuclideanLin H g) := by
    -- Positive definiteness of `H` makes the quadratic form on `g` strictly positive.
    simpa [dotProduct] using hH.dotProduct_mulVec_pos hg_ne'
  have hBridgeAbs :
      |dotProduct g (Matrix.toEuclideanLin B (Matrix.toEuclideanLin H g))| = ‖g‖ ^ (2 : ℕ) := by
    rw [hBridge]
    have hself_nonneg : 0 ≤ dotProduct g g := by
      calc
        0 ≤ ‖g‖ ^ (2 : ℕ) := by positivity
        _ = dotProduct g g := by
              calc
                ‖g‖ ^ (2 : ℕ) = ∑ i, g.ofLp i ^ (2 : ℕ) := by
                  simpa using EuclideanSpace.real_norm_sq_eq g
                _ = ∑ i, g.ofLp i * g.ofLp i := by
                      simp [pow_two]
                _ = dotProduct g g := by rfl
    rw [abs_of_nonneg hself_nonneg]
    calc
      dotProduct g g = ∑ i, g.ofLp i ^ (2 : ℕ) := by
        simp [dotProduct, pow_two]
      _ = ‖g‖ ^ (2 : ℕ) := by
        simpa using (EuclideanSpace.real_norm_sq_eq g).symm
  have hCauchy :
      ‖g‖ ^ (2 : ℕ) ≤
        Real.sqrt (dotProduct g (Matrix.toEuclideanLin B g)) *
          Real.sqrt (dotProduct g (Matrix.toEuclideanLin H g)) := by
    -- Apply positive-definite Cauchy-Schwarz to `g` and `H g`, then use the bridge `B (H g)=g`.
    have hBridgeMulVec :
        B.mulVec (Matrix.toEuclideanLin H g).ofLp = g.ofLp := by
      simpa [Matrix.toEuclideanLin_apply] using congrArg WithLp.ofLp hBridge
    have hCauchyRaw :=
      posDefMatrixCauchySchwarz B hB g (Matrix.toEuclideanLin H g)
    have hBridgeQuad :
        dotProduct (Matrix.toEuclideanLin H g) (B.mulVec (Matrix.toEuclideanLin H g).ofLp) =
          dotProduct g (Matrix.toEuclideanLin H g) := by
      rw [hBridgeMulVec, dotProduct_comm]
    have hBridgeAbsMulVec :
        |dotProduct g (B.mulVec (Matrix.toEuclideanLin H g).ofLp)| = ‖g‖ ^ (2 : ℕ) := by
      simpa [Matrix.toEuclideanLin_apply] using hBridgeAbs
    rw [hBridgeAbsMulVec, hBridgeQuad] at hCauchyRaw
    simpa [Matrix.toEuclideanLin_apply] using hCauchyRaw
  have hBg_nonneg : 0 ≤ dotProduct g (Matrix.toEuclideanLin B g) := by
    simpa [dotProduct] using hB.posSemidef.dotProduct_mulVec_nonneg g
  have hHg_nonneg : 0 ≤ dotProduct g (Matrix.toEuclideanLin H g) := hHg_pos.le
  have hSqBound :
      (‖g‖ ^ (2 : ℕ)) ^ (2 : ℕ) ≤
        dotProduct g (Matrix.toEuclideanLin B g) * dotProduct g (Matrix.toEuclideanLin H g) := by
    -- Square the Cauchy bound and collapse both square roots using positivity.
    nlinarith [hCauchy, Real.sq_sqrt hBg_nonneg, Real.sq_sqrt hHg_nonneg]
  have hTraceQuad :
      dotProduct g (Matrix.toEuclideanLin B g) ≤ T * ‖g‖ ^ (2 : ℕ) := by
    calc
      dotProduct g (Matrix.toEuclideanLin B g) ≤ Matrix.trace B * ‖g‖ ^ (2 : ℕ) :=
        quadraticForm_le_trace_mul_normSq_of_posDef B hB g
      _ ≤ T * ‖g‖ ^ (2 : ℕ) := by
            gcongr
  have hNormSq_pos : 0 < ‖g‖ ^ (2 : ℕ) := by
    have hg_norm_pos : 0 < ‖g‖ := norm_pos_iff.mpr hg
    positivity
  have hLowerCore :
      ‖g‖ ^ (2 : ℕ) ≤ T * dotProduct g (Matrix.toEuclideanLin H g) := by
    -- Cancel one positive copy of `‖g‖²` from the squared Cauchy estimate.
    nlinarith [hSqBound, hTraceQuad, hNormSq_pos]
  have hHgNorm :
      ‖Matrix.toEuclideanLin H g‖ ≤ K * ‖g‖ := by
    calc
      ‖Matrix.toEuclideanLin H g‖ ≤ ‖H‖ * ‖g‖ := by
            simpa [Matrix.toLpLin_apply (p := (2 : ENNReal)) (q := (2 : ENNReal)), l2Norm,
              lpNorm] using
              (matrixMulVecTwoNorm_le_matrixFrobeniusNorm_mul_vectorTwoNorm H g.ofLp)
      _ ≤ K * ‖g‖ := by
            gcongr
  have hCosEq :
      Real.cos (InnerProductGeometry.angle (-Matrix.toEuclideanLin H g) (-g)) =
        dotProduct g (Matrix.toEuclideanLin H g) /
          (‖Matrix.toEuclideanLin H g‖ * ‖g‖) := by
    -- Cancel the paired negative signs in the standard cosine-angle formula.
    rw [InnerProductGeometry.cos_angle]
    ring_nf
    simp [PiLp.inner_apply, dotProduct, mul_comm, mul_left_comm, mul_assoc]
  have hDenomLe :
      ‖Matrix.toEuclideanLin H g‖ * ‖g‖ ≤ K * ‖g‖ ^ (2 : ℕ) := by
    calc
      ‖Matrix.toEuclideanLin H g‖ * ‖g‖ ≤ (K * ‖g‖) * ‖g‖ := by
            gcongr
      _ = K * ‖g‖ ^ (2 : ℕ) := by
            rw [pow_two]
            ring
  have hLowerFrac :
      1 / T ≤ dotProduct g (Matrix.toEuclideanLin H g) / ‖g‖ ^ (2 : ℕ) := by
    have hCoreDiv :
        ‖g‖ ^ (2 : ℕ) / T ≤ dotProduct g (Matrix.toEuclideanLin H g) := by
      exact (div_le_iff₀ hTpos).2 (by simpa [mul_comm] using hLowerCore)
    exact (le_div_iff₀ hNormSq_pos).2 <| by
      simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hCoreDiv
  have hLowerFracK :
      1 / (T * K) ≤
        dotProduct g (Matrix.toEuclideanLin H g) / (K * ‖g‖ ^ (2 : ℕ)) := by
    -- Multiply the previous quotient lower bound by the positive scalar `1 / K`.
    have hInvK_nonneg : 0 ≤ 1 / K := by positivity
    have hMul :=
      mul_le_mul_of_nonneg_left hLowerFrac hInvK_nonneg
    simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hMul
  have hCosLower :
      1 / (T * K) ≤
        dotProduct g (Matrix.toEuclideanLin H g) /
          (‖Matrix.toEuclideanLin H g‖ * ‖g‖) := by
    have hDenomPos : 0 < ‖Matrix.toEuclideanLin H g‖ * ‖g‖ := by
      have hHg_ne : Matrix.toEuclideanLin H g ≠ 0 := by
        intro hzero
        have hquad_zero : dotProduct g (Matrix.toEuclideanLin H g) = 0 := by simp [hzero]
        exact hHg_pos.ne' hquad_zero
      exact mul_pos (norm_pos_iff.mpr hHg_ne) (norm_pos_iff.mpr hg)
    have hScaled :=
      div_le_div_of_nonneg_left hHg_nonneg hDenomPos hDenomLe
    exact hLowerFracK.trans hScaled
  constructor
  · -- The search direction `-H g` is strictly descending because `H` is positive definite.
    have hdesc :
        inner ℝ g (-Matrix.toEuclideanLin H g) = -dotProduct g (Matrix.toEuclideanLin H g) := by
      simp [PiLp.inner_apply, dotProduct, Matrix.toEuclideanLin_apply, mul_comm]
    rw [hdesc]
    exact neg_neg_of_pos hHg_pos
  · rw [hCosEq]
    exact hCosLower

/-- Helper for Chapter05 Theorem 5.7.4: the remaining exact L-BFGS-specific input is a uniform
positive lower bound on the cosine angle between `A.d k` and `-gradient f (A k)`. -/
lemma lbfgsCosAngleLowerBound_exactRun
    (f : Point → ℝ) (A : ExactLBFGSMethod f) (m : ℝ)
    (hC2 : ContDiff ℝ 2 f)
    (hm : 0 < m)
    (hStrong : StrongConvexOn Set.univ m f) :
    ∃ ρ > 0, ∀ k : ℕ,
      inner ℝ (gradient f (A k)) (A.d k) < 0 ∧
        ρ ≤ Real.cos (InnerProductGeometry.angle (A.d k) (-gradient f (A k))) := by
  -- Route correction: prove a uniform bound through the realized inverse-history owner
  -- `lbfgsHistoryInverseMatrix`, then build the companion Hessian-side fold only as a left
  -- inverse interface for the cosine estimate.
  have hHasGradient : ∀ x : Point, HasGradientAt f (gradient f x) x := by
    intro x
    have hC1At : ContDiffAt ℝ 1 f x :=
      ((hC2.of_le (by norm_num) : ContDiff ℝ 1 f).contDiffAt : ContDiffAt ℝ 1 f x)
    exact hC1At.differentiableAt_one.hasGradientAt
  have hGradDifferentiable : ∀ z : Point, DifferentiableAt ℝ (gradient f) z := by
    intro z
    have hGradC1At : ContDiffAt ℝ 1 (gradient f) z :=
      (gradient_contDiffOnUniv f hC2).contDiffAt (isOpen_univ.mem_nhds (by simp))
    exact hGradC1At.differentiableAt_one
  have hInitialConvex :
      Convex ℝ (initialSublevelSet f (A 0)) :=
    initialSublevelSet_convex_of_strongConvex f (A 0) m hm hStrong
  obtain ⟨L0, hL0_pos, hL0_bound⟩ :=
    initialSublevelSet_fderivGradientNormBound f (A 0) m hC2 hm hStrong
  let Cratio : ℝ := max (1 / m) (L0 ^ (2 : ℕ) / m)
  have hCratio_nonneg : 0 ≤ Cratio := by
    dsimp [Cratio]
    exact le_trans (by positivity : 0 ≤ 1 / m) (le_max_left _ _)
  have hStageRatios :
      ∀ j : ℕ,
        ‖A.s j‖ ^ (2 : ℕ) / dotProduct (A.s j) (A.y j) ≤ Cratio ∧
          ‖A.y j‖ ^ (2 : ℕ) / dotProduct (A.s j) (A.y j) ≤ Cratio := by
    intro j
    have hcurv : 0 < dotProduct (A.s j) (A.y j) := by
      exact satisfiesCurvatureCondition_iff_dotProduct_pos.mp (A.curvatureCondition j)
    have hs_ne : A.s j ≠ 0 := by
      intro hs_zero
      simpa [hs_zero] using hcurv.ne'
    have hstep : A (j + 1) = A j + A.s j := by
      calc
        A (j + 1) = A j + (A (j + 1) - A j) := by abel
        _ = A j + A.s j := by rw [← A.step_eq j]
    have hy_eq :
        A.y j = gradient f (A j + A.s j) - gradient f (A j) := by
      calc
        A.y j = A.g (j + 1) - A.g j := A.gradientDifference_eq j
        _ = gradient f (A (j + 1)) - gradient f (A j) := by
              simp [(A.hasGradientAt (j + 1)).gradient, (A.hasGradientAt j).gradient]
        _ = gradient f (A j + A.s j) - gradient f (A j) := by rw [hstep]
    have hmono :
        m * ‖A.s j‖ ^ (2 : ℕ) ≤ dotProduct (A.s j) (A.y j) := by
      -- Strong convexity makes the gradient globally strongly monotone on the ambient space.
      simpa [PiLp.inner_apply, dotProduct, hy_eq, sub_eq_add_neg, add_assoc, add_left_comm,
        add_comm, mul_comm] using
        hStrong.gradientStrongMonotone_univ hHasGradient (A j + A.s j) (A j)
    have hStepRatio :
        ‖A.s j‖ ^ (2 : ℕ) / dotProduct (A.s j) (A.y j) ≤ 1 / m := by
      have hmul :
          m * (‖A.s j‖ ^ (2 : ℕ) / dotProduct (A.s j) (A.y j)) ≤ 1 := by
        calc
          m * (‖A.s j‖ ^ (2 : ℕ) / dotProduct (A.s j) (A.y j))
              = (m * ‖A.s j‖ ^ (2 : ℕ)) / dotProduct (A.s j) (A.y j) := by
                  rw [mul_div_assoc]
          _ ≤ 1 := by
                exact (div_le_iff₀ hcurv).2 (by simpa [one_mul] using hmono)
      have hmul' :
          (‖A.s j‖ ^ (2 : ℕ) / dotProduct (A.s j) (A.y j)) * m ≤ 1 := by
        simpa [mul_comm] using hmul
      exact (le_div_iff₀ hm).2 hmul'
    have hxj : A j ∈ initialSublevelSet f (A 0) :=
      exactLbfgs_iterates_mem_initialSublevelSet f A j
    have hxj1 : A (j + 1) ∈ initialSublevelSet f (A 0) :=
      exactLbfgs_iterates_mem_initialSublevelSet f A (j + 1)
    have hGradDiff :
        ‖gradient f (A (j + 1)) - gradient f (A j)‖ ≤
          L0 * ‖A (j + 1) - A j‖ := by
      exact
        hInitialConvex.norm_image_sub_le_of_norm_fderiv_le
          (f := gradient f)
          (fun z _hz ↦ hGradDifferentiable z)
          hL0_bound
          hxj
          hxj1
    have hLip : ‖A.y j‖ ≤ L0 * ‖A.s j‖ := by
      simpa [hy_eq, hstep] using hGradDiff
    have hSecantRatio :
        ‖A.y j‖ ^ (2 : ℕ) / dotProduct (A.s j) (A.y j) ≤ L0 ^ (2 : ℕ) / m := by
      -- Combine the gradient Lipschitz estimate on the initial level set with strong
      -- monotonicity to bound the source secant ratio.
      have hLipSq : ‖A.y j‖ ^ (2 : ℕ) ≤ L0 ^ (2 : ℕ) * ‖A.s j‖ ^ (2 : ℕ) := by
        nlinarith [hLip, hL0_pos, norm_nonneg (A.s j), norm_nonneg (A.y j)]
      calc
        ‖A.y j‖ ^ (2 : ℕ) / dotProduct (A.s j) (A.y j)
            ≤ (L0 ^ (2 : ℕ) * ‖A.s j‖ ^ (2 : ℕ)) / dotProduct (A.s j) (A.y j) := by
                gcongr
        _ = L0 ^ (2 : ℕ) * (‖A.s j‖ ^ (2 : ℕ) / dotProduct (A.s j) (A.y j)) := by
              rw [mul_div_assoc]
        _ ≤ L0 ^ (2 : ℕ) * (1 / m) := by
              gcongr
        _ = L0 ^ (2 : ℕ) / m := by rw [one_div, div_eq_mul_inv]
    exact ⟨le_trans hStepRatio (le_max_left _ _), le_trans hSecantRatio (le_max_right _ _)⟩
  let Kseed : ℝ := max ‖A.H0‖ ((1 / m) * ‖(1 : MatrixN)‖)
  have hKseed_nonneg : 0 ≤ Kseed := by
    dsimp [Kseed]
    exact le_trans (norm_nonneg _) (le_max_left _ _)
  have hSeedNorm :
      ∀ k : ℕ, ‖LBFGS.initialMatrix A.H0 A.s A.y k‖ ≤ Kseed := by
    intro k
    cases k with
    | zero =>
        -- At stage `0`, the seed is the recorded initial inverse-Hessian approximation.
        dsimp [Kseed]
        simpa [LBFGS.initialMatrix] using (le_max_left ‖A.H0‖ ((1 / m) * ‖(1 : MatrixN)‖))
    | succ j =>
        have hcurv : 0 < dotProduct (A.s j) (A.y j) := by
          exact satisfiesCurvatureCondition_iff_dotProduct_pos.mp (A.curvatureCondition j)
        have hy_ne : A.y j ≠ 0 := by
          intro hy_zero
          simpa [hy_zero] using hcurv.ne'
        have hcurv_lower :
            m * ‖A.s j‖ ^ (2 : ℕ) ≤ dotProduct (A.s j) (A.y j) := by
          have hstep : A (j + 1) = A j + A.s j := by
            calc
              A (j + 1) = A j + (A (j + 1) - A j) := by abel
              _ = A j + A.s j := by rw [← A.step_eq j]
          have hy_eq :
              A.y j = gradient f (A j + A.s j) - gradient f (A j) := by
            calc
              A.y j = A.g (j + 1) - A.g j := A.gradientDifference_eq j
              _ = gradient f (A (j + 1)) - gradient f (A j) := by
                    simp [(A.hasGradientAt (j + 1)).gradient, (A.hasGradientAt j).gradient]
              _ = gradient f (A j + A.s j) - gradient f (A j) := by rw [hstep]
          simpa [PiLp.inner_apply, dotProduct, hy_eq, sub_eq_add_neg, add_assoc, add_left_comm,
            add_comm, mul_comm] using
            hStrong.gradientStrongMonotone_univ hHasGradient (A j + A.s j) (A j)
        have hsecant_lower : m * ‖A.s j‖ ≤ ‖A.y j‖ := by
          have hdot_le : dotProduct (A.s j) (A.y j) ≤ ‖A.s j‖ * ‖A.y j‖ := by
            simpa [PiLp.inner_apply, dotProduct, mul_comm] using
              (real_inner_le_norm (A.s j) (A.y j))
          nlinarith [hcurv_lower, hdot_le, hm,
            norm_nonneg (A.s j), norm_nonneg (A.y j)]
        have hscale_le :
            dotProduct (A.s j) (A.y j) / ‖A.y j‖ ^ (2 : ℕ) ≤ 1 / m := by
          have hy_norm_sq_pos : 0 < ‖A.y j‖ ^ (2 : ℕ) := by
            have hy_norm_pos : 0 < ‖A.y j‖ := norm_pos_iff.mpr hy_ne
            positivity
          have hdot_le :
              dotProduct (A.s j) (A.y j) ≤ ‖A.s j‖ * ‖A.y j‖ :=
            by
              simpa [PiLp.inner_apply, dotProduct, mul_comm] using
                (real_inner_le_norm (A.s j) (A.y j))
          have hs_bound : ‖A.s j‖ ≤ (1 / m) * ‖A.y j‖ := by
            have hs_bound_div : ‖A.s j‖ ≤ ‖A.y j‖ / m :=
              (le_div_iff₀ hm).2 (by simpa [mul_comm] using hsecant_lower)
            simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hs_bound_div
          have hbound : dotProduct (A.s j) (A.y j) ≤ (1 / m) * ‖A.y j‖ ^ (2 : ℕ) := by
            calc
              dotProduct (A.s j) (A.y j) ≤ ‖A.s j‖ * ‖A.y j‖ := hdot_le
              _ ≤ ((1 / m) * ‖A.y j‖) * ‖A.y j‖ := by gcongr
              _ = (1 / m) * ‖A.y j‖ ^ (2 : ℕ) := by
                    rw [pow_two]
                    ring
          exact (div_le_iff₀ hy_norm_sq_pos).2 (by simpa [one_mul, mul_comm, mul_left_comm,
            mul_assoc] using hbound)
        have hscale_nonneg :
            0 ≤ dotProduct (A.s j) (A.y j) / ‖A.y j‖ ^ (2 : ℕ) := by
          exact div_nonneg hcurv.le (sq_nonneg ‖A.y j‖)
        calc
          ‖LBFGS.initialMatrix A.H0 A.s A.y (j + 1)‖
              = ‖(dotProduct (A.s j) (A.y j) / ‖A.y j‖ ^ (2 : ℕ)) • (1 : MatrixN)‖ := by
                  simp [LBFGS.initialMatrix, LBFGS.scalingMatrix]
          _ = (dotProduct (A.s j) (A.y j) / ‖A.y j‖ ^ (2 : ℕ)) * ‖(1 : MatrixN)‖ := by
                rw [norm_smul, Real.norm_of_nonneg hscale_nonneg]
          _ ≤ (1 / m) * ‖(1 : MatrixN)‖ := by
                gcongr
          _ ≤ Kseed := by
                dsimp [Kseed]
                exact le_max_right ‖A.H0‖ ((1 / m) * ‖(1 : MatrixN)‖)
  let Cbudget : ℝ := max 1 (‖(1 : MatrixN)‖ + Cratio)
  have hCbudget_ge : 1 ≤ Cbudget := by
    dsimp [Cbudget]
    exact le_max_left 1 (‖(1 : MatrixN)‖ + Cratio)
  let Kcore : ℝ := lbfgsHistoryInverseNormBudget Kseed Cbudget Cratio A.m
  let K : ℝ := max 1 Kcore
  let Tseed : ℝ := max (Matrix.trace A.H0⁻¹) (((Fintype.card (Fin n) : ℝ) * Cratio))
  let T : ℝ := max 1 (Tseed + A.m * Cratio)
  have hK_pos : 0 < K := by
    dsimp [K]
    exact lt_of_lt_of_le zero_lt_one (le_max_left 1 Kcore)
  have hT_pos : 0 < T := by
    dsimp [T]
    exact lt_of_lt_of_le zero_lt_one (le_max_left 1 (Tseed + A.m * Cratio))
  refine ⟨1 / (T * K), one_div_pos.mpr (mul_pos hT_pos hK_pos), ?_⟩
  intro k
  let history := LBFGS.historyWindow A.s A.y A.m k
  let Hseed := LBFGS.initialMatrix A.H0 A.s A.y k
  let Hk := lbfgsHistoryInverseMatrix Hseed history
  have hHistoryLength : history.length ≤ A.m := by
    simpa [history] using lbfgsHistoryWindow_length_le (s := A.s) (y := A.y) (m := A.m) (k := k)
  have hHistoryEntryBounds :
      ∀ entry ∈ history,
        0 < dotProduct entry.s entry.y ∧
          ‖entry.s‖ ^ (2 : ℕ) / dotProduct entry.s entry.y ≤ Cratio ∧
          ‖entry.y‖ ^ (2 : ℕ) / dotProduct entry.s entry.y ≤ Cratio := by
    intro entry hentry
    rcases lbfgsHistoryWindow_entrySpec (s := A.s) (y := A.y) (m := A.m) (k := k) hentry with
      ⟨j, _hjk, hs, hy⟩
    rcases hStageRatios j with ⟨hsRatio, hyRatio⟩
    have hcurv : 0 < dotProduct (A.s j) (A.y j) := by
      exact satisfiesCurvatureCondition_iff_dotProduct_pos.mp (A.curvatureCondition j)
    exact ⟨by simpa [hs, hy] using hcurv, by simpa [hs, hy] using hsRatio,
      by simpa [hs, hy] using hyRatio⟩
  have hHkPos : Hk.PosDef := by
    -- The realized inverse-history matrix stays positive definite under positive stored
    -- curvature.
    refine
      lbfgsHistoryInverseMatrix_posDef
        (H0 := Hseed) (history := history)
        (lbfgsInitialMatrix_posDef f A k) ?_
    intro entry hentry
    exact (hHistoryEntryBounds entry hentry).1
  have hHkNormBudget :
      ‖Hk‖ ≤ lbfgsHistoryInverseNormBudget Kseed Cbudget Cratio history.length := by
    -- Feed the stage-uniform secant-ratio bound into the realized inverse-history norm budget.
    refine
      lbfgsHistoryInverseMatrix_norm_le_of_entryBounds
        (H0 := Hseed) (history := history) (K := Kseed) (M := Cratio)
        (hK := hSeedNorm k) hCratio_nonneg ?_
    intro entry hentry
    exact hHistoryEntryBounds entry hentry
  have hHkNormCore : ‖Hk‖ ≤ Kcore := by
    have hMono :=
      lbfgsHistoryInverseNormBudget_mono hKseed_nonneg hCbudget_ge hCratio_nonneg
    exact le_trans hHkNormBudget (hMono hHistoryLength)
  have hHkNorm : ‖Hk‖ ≤ K := by
    exact le_trans hHkNormCore (le_max_right 1 Kcore)
  have hCompanion :
      ∃ Bk : MatrixN,
        Bk.PosDef ∧
          Matrix.trace Bk ≤ Tseed + A.m * Cratio ∧
          ∀ z : Point, Matrix.toEuclideanLin Bk (Matrix.toEuclideanLin Hk z) = z := by
    cases k with
    | zero =>
        -- Local instance justification (matrix invertibility): the positive-definite initial
        -- inverse-Hessian seed `A.H0` is invertible, and its inverse is the natural companion
        -- Hessian seed at stage `0`.
        let _ := A.H0_posDef.isUnit.invertible
        let Bseed : MatrixN := A.H0⁻¹
        have hBseedPos : Bseed.PosDef := by
          simpa [Bseed] using A.H0_posDef.inv
        have hSeedComp : Bseed * Hseed = 1 := by
          dsimp [Bseed, Hseed, LBFGS.initialMatrix]
          simpa using (Matrix.inv_mul_of_invertible (A := A.H0))
        have hTraceSeed : Matrix.trace Bseed ≤ Tseed := by
          dsimp [Tseed, Bseed]
          exact le_max_left _ _
        refine ⟨lbfgsHistoryHessianMatrix Bseed history, ?_, ?_, ?_⟩
        · -- The empty history leaves the positive-definite companion seed unchanged.
          refine lbfgsHistoryHessianMatrix_posDef Bseed history hBseedPos ?_
          intro entry hentry
          exact (hHistoryEntryBounds entry hentry).1
        · have hTraceHist :
              Matrix.trace (lbfgsHistoryHessianMatrix Bseed history) ≤
                Tseed + history.length * Cratio := by
            refine
              lbfgsHistoryHessianMatrix_trace_le_of_entryBounds
                (B0 := Bseed) (history := history) (B0Bound := Tseed) (M := Cratio)
                hBseedPos hTraceSeed ?_
            intro entry hentry
            exact ⟨(hHistoryEntryBounds entry hentry).1, (hHistoryEntryBounds entry hentry).2.2⟩
          exact le_trans hTraceHist (by gcongr)
        · intro z
          exact
            lbfgsHistoryHessianMatrix_comp_historyInverseMatrix_apply
              Bseed Hseed history hBseedPos hSeedComp
              (fun entry hentry ↦ (hHistoryEntryBounds entry hentry).1) z
    | succ j =>
        let Bseed : MatrixN :=
          (‖A.y j‖ ^ (2 : ℕ) / dotProduct (A.s j) (A.y j)) • (1 : MatrixN)
        have hcurv : 0 < dotProduct (A.s j) (A.y j) := by
          exact satisfiesCurvatureCondition_iff_dotProduct_pos.mp (A.curvatureCondition j)
        have hy_ne : A.y j ≠ 0 := by
          intro hy_zero
          simpa [hy_zero] using hcurv.ne'
        have hy_norm_sq_pos : 0 < ‖A.y j‖ ^ (2 : ℕ) := by
          have hy_norm_pos : 0 < ‖A.y j‖ := norm_pos_iff.mpr hy_ne
          positivity
        have hBseedPos : Bseed.PosDef := by
          have hscale_pos :
              0 < ‖A.y j‖ ^ (2 : ℕ) / dotProduct (A.s j) (A.y j) := by
            exact div_pos hy_norm_sq_pos hcurv
          simpa [Bseed] using posDef_smul_identity (n := n) _ hscale_pos
        have hSeedComp : Bseed * Hseed = 1 := by
          -- The scaled identity companion is the exact inverse of the L-BFGS scaling seed.
          dsimp [Bseed, Hseed, LBFGS.initialMatrix, LBFGS.scalingMatrix]
          have hscale_inv :
              (‖A.y j‖ ^ (2 : ℕ) / dotProduct (A.s j) (A.y j)) *
                  (dotProduct (A.s j) (A.y j) / ‖A.y j‖ ^ (2 : ℕ)) =
                1 := by
            field_simp [hcurv.ne', hy_norm_sq_pos.ne']
          have hHseed :
              Hseed =
                (dotProduct (A.s j) (A.y j) / ‖A.y j‖ ^ (2 : ℕ)) • (1 : MatrixN) := by
            rfl
          calc
            Bseed * Hseed = (‖A.y j‖ ^ (2 : ℕ) / dotProduct (A.s j) (A.y j)) • Hseed := by
              rw [smul_mul_assoc, Matrix.one_mul]
            _ = ((‖A.y j‖ ^ (2 : ℕ) / dotProduct (A.s j) (A.y j)) *
                  (dotProduct (A.s j) (A.y j) / ‖A.y j‖ ^ (2 : ℕ))) • (1 : MatrixN) := by
                    rw [hHseed, smul_smul]
            _ = 1 := by rw [hscale_inv, one_smul]
        have hTraceSeed : Matrix.trace Bseed ≤ Tseed := by
          rcases hStageRatios j with ⟨_hsRatio, hyRatio⟩
          calc
            Matrix.trace Bseed
                = (Fintype.card (Fin n) : ℝ) *
                    (‖A.y j‖ ^ (2 : ℕ) / dotProduct (A.s j) (A.y j)) := by
                      simp [Bseed, mul_comm]
            _ ≤ (Fintype.card (Fin n) : ℝ) * Cratio := by
                  gcongr
            _ ≤ Tseed := by
                  dsimp [Tseed]
                  exact le_max_right _ _
        refine ⟨lbfgsHistoryHessianMatrix Bseed history, ?_, ?_, ?_⟩
        · -- Every stored secant pair preserves positivity of the companion Hessian history.
          refine lbfgsHistoryHessianMatrix_posDef Bseed history hBseedPos ?_
          intro entry hentry
          exact (hHistoryEntryBounds entry hentry).1
        · have hTraceHist :
              Matrix.trace (lbfgsHistoryHessianMatrix Bseed history) ≤
                Tseed + history.length * Cratio := by
            refine
              lbfgsHistoryHessianMatrix_trace_le_of_entryBounds
                (B0 := Bseed) (history := history) (B0Bound := Tseed) (M := Cratio)
                hBseedPos hTraceSeed ?_
            intro entry hentry
            exact ⟨(hHistoryEntryBounds entry hentry).1, (hHistoryEntryBounds entry hentry).2.2⟩
          exact le_trans hTraceHist (by gcongr)
        · intro z
          exact
            lbfgsHistoryHessianMatrix_comp_historyInverseMatrix_apply
              Bseed Hseed history hBseedPos hSeedComp
              (fun entry hentry ↦ (hHistoryEntryBounds entry hentry).1) z
  obtain ⟨Bk, hBkPos, hBkTraceCore, hBkBridge⟩ := hCompanion
  have hBkTrace : Matrix.trace Bk ≤ T := by
    exact le_trans hBkTraceCore (le_max_right 1 (Tseed + A.m * Cratio))
  have hDir :
      A.d k = -Matrix.toEuclideanLin Hk (A.g k) := by
    simpa [Hk, Hseed, history] using
      exactLbfgs_direction_eq_historyInverseMatrix f A k
  have hGradEq : gradient f (A k) = A.g k := by
    exact (A.hasGradientAt k).gradient
  have hCosCore :=
    cosAngleLowerBound_of_traceNormBounds
      (H := Hk) (B := Bk) (g := A.g k)
      hHkPos hBkPos (hBkBridge (A.g k))
      hHkNorm hBkTrace
      (exactLbfgs_gradient_ne_zero f A k)
      (show 0 < K from hK_pos)
      (show 0 < T from hT_pos)
  constructor
  · -- Rewrite the generic `-Hk gk` descent inequality back to the exact L-BFGS direction.
    simpa [hDir, hGradEq] using hCosCore.1
  · -- The same rewrite transports the generic cosine lower bound to the source direction.
    simpa [hDir, hGradEq] using hCosCore.2

/-- Helper for Chapter05 Theorem 5.7.4: once the exact L-BFGS run has a uniform positive cosine
lower bound, the Chapter 2 Wolfe theorem forces `‖gradient f (A k)‖ → 0`. -/
lemma exactLbfgs_gradientNorm_tendsto_zero_of_cosineLowerBound
    (f : Point → ℝ) (A : ExactLBFGSMethod f) (xStar : Point)
    (hC2 : ContDiff ℝ 2 f)
    (hBounded : Bornology.IsBounded (initialSublevelSet f (A 0)))
    (hxMin : IsMinOn f Set.univ xStar)
    (hCos :
      ∃ ρ > 0, ∀ k : ℕ,
        inner ℝ (gradient f (A k)) (A.d k) < 0 ∧
          ρ ≤ Real.cos (InnerProductGeometry.angle (A.d k) (-gradient f (A k)))) :
    Tendsto (fun k : ℕ ↦ ‖gradient f (A k)‖) atTop (nhds 0) := by
  rcases hCos with ⟨ρ, hρ, hCos⟩
  have hC1 : ContDiff ℝ 1 f := hC2.of_le (by norm_num)
  have hGrad :
      Continuous (gradient f) := by
    -- Continuity of the ambient gradient comes from the continuous Fréchet derivative of `f`.
    have hGradAux :
        Continuous (fun y : Point ↦ (InnerProductSpace.toDual ℝ Point).symm (fderiv ℝ f y)) :=
      (InnerProductSpace.toDual ℝ Point).symm.continuous.comp
        (hC1.continuous_fderiv one_ne_zero)
    change Continuous (fun y : Point ↦ (InnerProductSpace.toDual ℝ Point).symm (fderiv ℝ f y))
    exact hGradAux
  have hClosed :
      IsClosed (initialSublevelSet f (A 0)) := by
    -- The initial sublevel set is a closed lower-level set of the continuous objective.
    simpa [initialSublevelSet] using isClosed_le hC2.continuous continuous_const
  have hCompact :
      IsCompact (initialSublevelSet f (A 0)) := by
    -- In finite-dimensional Euclidean space, closed and bounded sets are compact.
    exact (Metric.isCompact_iff_isClosed_bounded).2 ⟨hClosed, hBounded⟩
  have h_hasGradient :
      ∀ y ∈ initialSublevelSet f (A 0), HasGradientAt f (gradient f y) y := by
    intro y _hy
    -- Global `C²` regularity gives the exact gradient witness at every ambient point.
    exact ((show ContDiffAt ℝ 1 f y from hC1.contDiffAt).differentiableAt_one).hasGradientAt
  have h_gradUniform :
      UniformContinuousOn (gradient f) (initialSublevelSet f (A 0)) := by
    -- The continuous gradient is uniformly continuous on the compact initial sublevel set.
    exact hCompact.uniformContinuousOn_of_continuous hGrad.continuousOn
  have h_bddBelow : BddBelow (Set.range f) := by
    -- A global minimizer supplies a lower bound for the objective range.
    refine ⟨f xStar, ?_⟩
    rintro z ⟨y, rfl⟩
    exact (isMinOn_iff.mp hxMin) y (by simp)
  have h_wolfeStep :
      ∀ k,
        WolfePowellCondition
          (LineSearch.profile f (A k) (A.d k))
          (deriv (LineSearch.profile f (A k) (A.d k)))
          A.rho A.sigma (A.α k) := by
    intro k
    have hDerivZero :
        deriv (LineSearch.profile f (A k) (A.d k)) 0 =
          inner ℝ (gradient f (A k)) (A.d k) := by
      -- Differentiate the line-search profile at the current iterate.
      have hDiff0 : DifferentiableAt ℝ f (A k + (0 : ℝ) • A.d k) := by
        simpa [zero_smul] using (A.hasGradientAt k).differentiableAt
      simpa [LineSearch.profile_zero, (A.hasGradientAt k).gradient] using
        deriv_lineSearchObjective_apply f (A k) (A.d k) 0 hDiff0
    have hDerivStep :
        deriv (LineSearch.profile f (A k) (A.d k)) (A.α k) =
          inner ℝ (gradient f (A (k + 1))) (A.d k) := by
      -- Differentiate the same profile at the accepted Wolfe step.
      have hDiffStep : DifferentiableAt ℝ f (A k + A.α k • A.d k) := by
        simpa [A.update k] using (A.hasGradientAt (k + 1)).differentiableAt
      simpa [A.update k] using
        deriv_lineSearchObjective_apply f (A k) (A.d k) (A.α k) hDiffStep
    refine (wolfePowellCondition_iff).2 ?_
    refine ⟨A.wolfeParameters, A.stepSize_pos k, ?_, ?_⟩
    · -- Rewrite the sufficient-decrease field on the Chapter 2 profile surface.
      simpa [LineSearch.profile_apply, LineSearch.profile_zero, hDerivZero,
        (A.hasGradientAt k).gradient] using A.armijo k
    · -- Rewrite the curvature inequality on the same one-dimensional profile.
      simpa [hDerivZero, hDerivStep, (A.hasGradientAt k).gradient,
        (A.hasGradientAt (k + 1)).gradient] using A.curvature k
  have h_product :
      Tendsto
        (fun k : ℕ ↦
          ‖gradient f (A k)‖ *
            Real.cos (InnerProductGeometry.angle (A.d k) (-gradient f (A k))))
        atTop
        (nhds 0) := by
    -- Apply the Chapter 2 Wolfe product-limit theorem on the exact L-BFGS iterate data.
    exact
      wolfePowellLineSearch_gradientNorm_mul_cos_angle_tendsto_zero
        f A A.d A.α A.rho A.sigma h_bddBelow h_hasGradient h_gradUniform
        A.update (fun k ↦ (hCos k).1) h_wolfeStep
  have h_bound :
      ∀ k : ℕ,
        ‖gradient f (A k)‖ ≤
          (1 / ρ) *
            (‖gradient f (A k)‖ *
              Real.cos (InnerProductGeometry.angle (A.d k) (-gradient f (A k)))) := by
    intro k
    have hscale :
        ‖gradient f (A k)‖ * ρ ≤
          ‖gradient f (A k)‖ *
            Real.cos (InnerProductGeometry.angle (A.d k) (-gradient f (A k))) := by
      -- Multiply the cosine lower bound by the nonnegative gradient norm.
      exact mul_le_mul_of_nonneg_left (hCos k).2 (norm_nonneg _)
    have hdiv :
        ‖gradient f (A k)‖ ≤
          (‖gradient f (A k)‖ *
            Real.cos (InnerProductGeometry.angle (A.d k) (-gradient f (A k)))) / ρ := by
      exact (le_div_iff₀ hρ).2 (by simpa [mul_comm] using hscale)
    simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hdiv
  -- Squeeze the gradient norm between `0` and a constant multiple of the Wolfe product term.
  refine squeeze_zero (fun k ↦ norm_nonneg _) h_bound ?_
  simpa [mul_assoc, mul_left_comm, mul_comm] using
    ((tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ 1 / ρ) atTop (nhds (1 / ρ))).mul h_product)

-- Domain sampling for this refine pass:
-- * primary domain: Chapter 5 L-BFGS convergence on strongly convex `C²` objectives in `ℝ^n`;
-- * sampled owner declarations in the minimal closure:
--   `LBFGSMethod`,
--   `ContDiff`,
--   `StrongConvexOn`;
-- * layer triage:
--   source-facing item: `lbfgs_tendsto_globalMinimizer_of_strongConvex`;
--   item-local foundation owner: `ExactLBFGSMethod`, which keeps the exact generated L-BFGS
--     stage data and exposes a named bridge from `LBFGSMethod`;
--   core/canonical owners: mathlib's global smoothness and strong-convexity owners;
--   bridge/view layer: no local uniqueness theorem is re-owned here, since uniqueness is the
--     canonical external consequence of strong convexity.
-- * primitive data for the main source-facing theorem: the L-BFGS run owner, global `C²`
--   regularity, and global strong convexity.

/-- Chapter05 Theorem 5.7.4: let `f : ℝ^n → ℝ` be twice continuously differentiable and uniformly,
equivalently strongly, convex on `ℝ^n` with modulus `m > 0`. If `A` is the exact iterative
sequence generated by Chapter05 Algorithm 5.7.2, then the L-BFGS iterates converge to the unique
minimizer of `f`. -/
theorem lbfgs_tendsto_globalMinimizer_of_strongConvex
    (f : Point → ℝ)
    (A : ExactLBFGSMethod f) (m : ℝ)
    (hC2 : ContDiff ℝ 2 f)
    (hm : 0 < m)
    (hStrong : StrongConvexOn Set.univ m f) :
    ∃ xStar : Point,
      Tendsto A atTop (nhds xStar) ∧
        IsMinOn f Set.univ xStar ∧
        ∀ y : Point, IsMinOn f Set.univ y → y = xStar := by
  obtain ⟨xStar, hxMin, hxUnique⟩ :=
    existsUniqueGlobalMinimizer_of_strongConvex f A.x0 m hC2 hm hStrong
  -- Route correction: the minimizer existence/uniqueness half is settled directly from strong
  -- convexity. The remaining blocker is the source-specific L-BFGS convergence bridge.
  have hDistControl :
      ∀ x : Point, ‖x - xStar‖ ≤ (1 / m) * ‖gradient f x‖ :=
    norm_sub_minimizer_le_invMul_gradientNorm_of_strongConvex
      f xStar m hC2 hm hStrong hxMin
  have hInitialBounded :
      Bornology.IsBounded (initialSublevelSet f (A 0)) := by
    -- Strong convexity bounds the initial sublevel set needed by the Chapter 2 Wolfe theorem.
    simpa [initialSublevelSet, lowerLevelSetOn] using
      boundedSublevelSet_of_strongConvex f (A 0) m hC2 hm hStrong
  have hCos :
      ∃ ρ > 0, ∀ k : ℕ,
        inner ℝ (gradient f (A k)) (A.d k) < 0 ∧
          ρ ≤ Real.cos (InnerProductGeometry.angle (A.d k) (-gradient f (A k))) :=
    lbfgsCosAngleLowerBound_exactRun f A m hC2 hm hStrong
  have hGradTendsto :
      Tendsto (fun k : ℕ ↦ ‖gradient f (A k)‖) atTop (nhds 0) := by
    -- Route correction: once the exact L-BFGS cosine bound is available, Chapter 2 gives the
    -- product limit and strong convexity converts `‖∇f(A k)‖ → 0` into iterate convergence.
    exact
      exactLbfgs_gradientNorm_tendsto_zero_of_cosineLowerBound
        f A xStar hC2 hInitialBounded hxMin hCos
  have hDistTendsto :
      Tendsto (fun k : ℕ ↦ ‖A k - xStar‖) atTop (nhds 0) := by
    -- Compare the iterate distance to the scaled gradient norm and pass to the limit.
    refine squeeze_zero (fun k ↦ norm_nonneg _) (fun k ↦ hDistControl (A k)) ?_
    simpa [mul_assoc, mul_left_comm, mul_comm] using
      ((tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ 1 / m) atTop (nhds (1 / m))).mul hGradTendsto)
  have hTendsto : Tendsto A atTop (nhds xStar) := by
    -- Vanishing distances to `xStar` are exactly convergence in the ambient normed space.
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simpa using hDistTendsto
  exact ⟨xStar, hTendsto, hxMin, fun y hy ↦ hxUnique y hy⟩

end
