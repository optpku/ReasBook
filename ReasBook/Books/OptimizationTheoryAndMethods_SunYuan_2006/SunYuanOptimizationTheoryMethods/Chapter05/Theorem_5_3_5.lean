/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter05.Algorithm_5_1_4
import SunYuanOptimizationTheoryMethods.Chapter05.Assumption_5_3_1
import SunYuanOptimizationTheoryMethods.Chapter05.Corollary_5_1_6
import SunYuanOptimizationTheoryMethods.Chapter05.Lemma_5_3_2
import SunYuanOptimizationTheoryMethods.Chapter05.Lemma_5_3_3
import SunYuanOptimizationTheoryMethods.Chapter05.Lemma_5_3_4
import SunYuanOptimizationTheoryMethods.Chapter05.Theorem_5_1_2
import SunYuanOptimizationTheoryMethods.Chapter01.Definition_1_2_3
import SunYuanOptimizationTheoryMethods.Chapter02.Theorem_2_2_4
import SunYuanOptimizationTheoryMethods.Chapter01.Theorem_1_3_17
import SunYuanOptimizationTheoryMethods.Chapter01.Theorem_1_4_4
import Mathlib.Order.Filter.AtTopBot.Basic

noncomputable section

open Filter

section Chapter05Theorem535

variable {n : ℕ}

local notation "Point" => EuclideanSpace ℝ (Fin n)

-- Domain sampling for this refine pass:
-- * primary domain: exact-line-search DFP quasi-Newton runs on the Chapter 5 Euclidean surface;
-- * sampled project owners in the minimal closure:
--   `DfpMethod`,
--   `DfpMethod.IsExactLineSearchOnQuadratic`,
--   `GeneralQuasiNewtonMethod.HasExactLineSearchOnNonnegativeRay`,
--   `HasQuasiNewtonGlobalConvergenceAssumptions`,
--   `bfgsWithWolfePowell_tendsto_to_minimizer`;
-- * best owner abstraction: the source-facing DFP owner `DfpMethod`, together with the
--   canonical exact-line-search owner
--   `A.toGeneralQuasiNewtonMethod.HasExactLineSearchOnNonnegativeRay` and the canonical
--   quasi-Newton termination/tail owner `GeneralQuasiNewtonMethod`;
-- * source-facing minimizer layer: Chapter 5 convergence theorems are organized around
--   `IsMinOn f (quasiNewtonLevelSet f A.x0) xStar`;
-- * primitive source-facing data used here: exact line search, zero stopping tolerance, and the
--   owner-level frozen-tail convention already carried by `GeneralQuasiNewtonMethod`;
-- * derived API here: level-set membership, secant-curvature positivity, and the generated-stage
--   DFP curvature conditions forced by Assumption 5.3.1.

namespace DfpMethod

/-- At every nonterminal DFP stage, the displacement is nonzero because the DFP secant
denominator is primitive data of `DfpMethod`. -/
theorem step_ne_zero
    {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {A : DfpMethod f} {k : ℕ}
    (hk : A.ε < ‖A.g k‖) :
    A (k + 1) - A k ≠ 0 := by
  intro hs
  apply A.secant_denom_ne_zero k hk
  simp [hs]

/-- At every nonterminal DFP stage, the secant vector is nonzero because the same primitive DFP
denominator cannot vanish. -/
theorem secant_ne_zero
    {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {A : DfpMethod f} {k : ℕ}
    (hk : A.ε < ‖A.g k‖) :
    A.g (k + 1) - A.g k ≠ 0 := by
  intro hy
  have hy' : (A.g (k + 1)).ofLp - (A.g k).ofLp = 0 := by
    simpa using congrArg (fun v ↦ v.ofLp) hy
  apply A.secant_denom_ne_zero k hk
  simp [hy']

/-- Exact line search together with zero stopping tolerance keeps every iterate in the canonical
Chapter 5 level set `quasiNewtonLevelSet f A.x0`. The owner-level frozen-tail convention on
`GeneralQuasiNewtonMethod` handles the post-termination tail. -/
theorem x_mem_levelSet
    {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {A : DfpMethod f}
    (hExactLineSearch : A.toGeneralQuasiNewtonMethod.HasExactLineSearchOnNonnegativeRay)
    (hε : A.ε = 0)
    (k : ℕ) :
    A k ∈ quasiNewtonLevelSet f A.x0 := by
  induction k with
  | zero =>
      -- The initial iterate belongs to its own lower level set by definition.
      simpa using mem_quasiNewtonLevelSet_self f A.x0
  | succ k ih =>
      by_cases hTerm : A.terminatedAt k
      · -- Once the stopping condition holds, the owner keeps the iterate frozen.
        have hx : A (k + 1) = A k := A.x_eq_succ_of_terminatedAt hTerm
        simpa [hx] using ih
      · -- Otherwise the exact line-search step cannot increase the objective.
        have hk : A.ε < ‖A.g k‖ := lt_of_not_ge hTerm
        have hMin : IsMinOn (LineSearch.profile f (A k) (A.d k)) (Set.Ici 0) (A.α k) :=
          hExactLineSearch.isMinOn k
        have hStep :
            f (A (k + 1)) ≤ f (A k) := by
          have hOpt :
              LineSearch.profile f (A k) (A.d k) (A.α k) ≤
                LineSearch.profile f (A k) (A.d k) 0 :=
            (isMinOn_iff.mp hMin) 0 (by simp)
          simpa [LineSearch.profile_apply, LineSearch.profile_zero, A.update k hk] using hOpt
        rw [mem_quasiNewtonLevelSet] at ih ⊢
        exact le_trans hStep ih

/-- A current nonterminal DFP stage forces every earlier stage to be nonterminal as well, at the
level of the canonical quasi-Newton owner
`A.toGeneralQuasiNewtonMethod.GeneratedThrough`. -/
theorem toGeneralQuasiNewtonMethod_generatedThrough
    {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {A : DfpMethod f}
    {k : ℕ} (hk : A.ε < ‖A.g k‖) :
    A.toGeneralQuasiNewtonMethod.GeneratedThrough (k + 1) := by
  intro i hi
  let hnotTermK : ¬ A.terminatedAt k := not_le_of_gt hk
  let hnotTermI : ¬ A.terminatedAt i := fun hiTerm ↦
    hnotTermK (A.terminatedAt_mono hiTerm (Nat.le_of_lt_succ hi))
  exact lt_of_not_ge hnotTermI

/-- Every nonterminal exact-line-search DFP stage sits inside the canonical generated-through
owner `A.GeneratedThrough (k + 1)`. -/
theorem generatedThrough
    {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ} {D : Set (EuclideanSpace ℝ (Fin n))}
    {A : DfpMethod f}
    (hExactLineSearch : A.toGeneralQuasiNewtonMethod.HasExactLineSearchOnNonnegativeRay)
    (hε : A.ε = 0)
    {k : ℕ}
    (h_assumption : HasQuasiNewtonGlobalConvergenceAssumptions D f A.x0)
    (hk : A.ε < ‖A.g k‖) :
    A.GeneratedThrough (k + 1) := by
  refine ⟨A.toGeneralQuasiNewtonMethod_generatedThrough hk, ?_⟩
  intro i hi
  -- Re-run the Hessian-lower-bound curvature argument at each earlier nonterminal stage.
  have hiNotStopped : A.ε < ‖A.g i‖ :=
    A.toGeneralQuasiNewtonMethod_generatedThrough hk i hi
  exact satisfiesCurvatureCondition_iff_dotProduct_pos.mpr <| by
    rcases h_assumption.lower_hessian with ⟨m, hm, hLower⟩
    have hxiD : A i ∈ D := by
      exact h_assumption.levelSet_subset (A.x_mem_levelSet hExactLineSearch hε i)
    have hxi1D : A (i + 1) ∈ D := by
      exact h_assumption.levelSet_subset (A.x_mem_levelSet hExactLineSearch hε (i + 1))
    have hStrongMono :
        stronglyMonotoneOperatorOn (fun x : D ↦ gradient f x) Set.univ := by
      exact
        (gradientStrongMonotoneOn_iff_iteratedFDeriv_uniformly_pos
          (S := D) (f := f) h_assumption.open_domain h_assumption.convex_domain
          h_assumption.contDiffOn).2 ⟨m, hm, fun x hx u ↦ hLower x hx u⟩
    rcases hStrongMono with ⟨c, hc, hmono⟩
    have hcurv_lower :
        c * ‖A (i + 1) - A i‖ ^ (2 : ℕ) ≤
          dotProduct (A (i + 1) - A i) (A.g (i + 1) - A.g i) := by
      simpa [A.toGeneralQuasiNewtonMethod.gradient_eq, PiLp.inner_apply, dotProduct, mul_comm] using
        (hmono (x := (⟨A (i + 1), hxi1D⟩ : D)) (y := (⟨A i, hxiD⟩ : D)) (by simp) (by simp))
    have hstep_nonzero : A (i + 1) - A i ≠ 0 := A.step_ne_zero hiNotStopped
    have hmul_pos : 0 < c * ‖A (i + 1) - A i‖ ^ (2 : ℕ) := by
      have hnorm_pos : 0 < ‖A (i + 1) - A i‖ := norm_pos_iff.mpr hstep_nonzero
      positivity
    exact lt_of_lt_of_le hmul_pos hcurv_lower

/-- Under Chapter05 Assumption 5.3.1, every nonterminal stage of an exact-line-search DFP run has
positive secant curvature. This is derived from exact line search, level-set containment, and the
level-set lower Hessian bound, not stored as primitive run data. -/
theorem secant_curvature_pos
    {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ} {D : Set (EuclideanSpace ℝ (Fin n))}
    {A : DfpMethod f}
    (hExactLineSearch : A.toGeneralQuasiNewtonMethod.HasExactLineSearchOnNonnegativeRay)
    (hε : A.ε = 0)
    {k : ℕ}
    (h_assumption : HasQuasiNewtonGlobalConvergenceAssumptions D f A.x0)
    (hk : A.ε < ‖A.g k‖) :
    0 < dotProduct (A (k + 1) - A k) (A.g (k + 1) - A.g k) := by
  rcases h_assumption.lower_hessian with ⟨m, hm, hLower⟩
  have hxkD : A k ∈ D := by
    exact h_assumption.levelSet_subset (A.x_mem_levelSet hExactLineSearch hε k)
  have hxk1D : A (k + 1) ∈ D := by
    exact h_assumption.levelSet_subset (A.x_mem_levelSet hExactLineSearch hε (k + 1))
  have hStrongMono :
      stronglyMonotoneOperatorOn (fun x : D ↦ gradient f x) Set.univ := by
    exact
      (gradientStrongMonotoneOn_iff_iteratedFDeriv_uniformly_pos
        (S := D) (f := f) h_assumption.open_domain h_assumption.convex_domain
        h_assumption.contDiffOn).2 ⟨m, hm, fun x hx u ↦ hLower x hx u⟩
  rcases hStrongMono with ⟨c, hc, hmono⟩
  have hcurv_lower :
      c * ‖A (k + 1) - A k‖ ^ (2 : ℕ) ≤
        dotProduct (A (k + 1) - A k) (A.g (k + 1) - A.g k) := by
    simpa [A.toGeneralQuasiNewtonMethod.gradient_eq, PiLp.inner_apply, dotProduct, mul_comm] using
      (hmono (x := (⟨A (k + 1), hxk1D⟩ : D)) (y := (⟨A k, hxkD⟩ : D)) (by simp) (by simp))
  have hstep_nonzero : A (k + 1) - A k ≠ 0 := A.step_ne_zero hk
  have hmul_pos : 0 < c * ‖A (k + 1) - A k‖ ^ (2 : ℕ) := by
    have hnorm_pos : 0 < ‖A (k + 1) - A k‖ := norm_pos_iff.mpr hstep_nonzero
    positivity
  exact lt_of_lt_of_le hmul_pos hcurv_lower

end DfpMethod

/-- Helper for Chapter05 Theorem 5.3.5: a minimizer on the Chapter 5 level set is already a
minimizer on the ambient open domain `D`, because points outside the level set have larger
objective value than `f x0`. Hence its gradient vanishes. -/
theorem gradient_eq_zero_of_isMinOn_quasiNewtonLevelSet
    {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (D : Set (EuclideanSpace ℝ (Fin n)))
    (A : DfpMethod f)
    (h_assumption : HasQuasiNewtonGlobalConvergenceAssumptions D f A.x0)
    (xStar : EuclideanSpace ℝ (Fin n))
    (hxStar : IsMinOn f (quasiNewtonLevelSet f A.x0) xStar) :
    gradient f xStar = 0 := by
  have hxStar_mem_level : xStar ∈ quasiNewtonLevelSet f A.x0 :=
    isMinOn_mem_quasiNewtonLevelSet hxStar
  have hxStar_mem_D : xStar ∈ D := h_assumption.levelSet_subset hxStar_mem_level
  have hC1xStar : ContDiffAt ℝ 1 f xStar := by
    -- Restrict the recorded `C²` regularity on `D` to the minimizer point.
    exact
      (h_assumption.contDiffOn.contDiffAt
        (h_assumption.open_domain.mem_nhds hxStar_mem_D)).of_le (by norm_num)
  have hMinOnD : IsMinOn f D xStar := by
    -- Split the ambient-domain comparison into the level-set branch and its complement.
    rw [isMinOn_iff]
    intro y hyD
    by_cases hyLevel : y ∈ quasiNewtonLevelSet f A.x0
    · exact (isMinOn_iff.mp hxStar) y hyLevel
    · have hx0_lower : f xStar ≤ f A.x0 := by
        exact (isMinOn_iff.mp hxStar) A.x0 (mem_quasiNewtonLevelSet_self f A.x0)
      have hy_gt : f A.x0 < f y := by
        have hy_not_le : ¬ f y ≤ f A.x0 := by
          simpa [mem_quasiNewtonLevelSet] using hyLevel
        linarith
      linarith
  -- Route correction: prove stationarity on the open ambient set `D`, not on the non-open level
  -- set itself.
  exact
    gradient_eq_zero_of_isLocalMinOn D f xStar
      h_assumption.open_domain
      hxStar_mem_D
      hC1xStar.differentiableAt_one
      hMinOnD.localize

/-- Helper for Chapter05 Theorem 5.3.5: exact line search makes the DFP objective trace
antitone, because each accepted step beats the zero step on the nonnegative search ray. -/
lemma dfpObjective_antitone_of_exactLineSearch
    {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (A : DfpMethod f)
    (hExactLineSearch : A.toGeneralQuasiNewtonMethod.HasExactLineSearchOnNonnegativeRay) :
    Antitone (fun k ↦ f (A k)) := by
  refine antitone_nat_of_succ_le ?_
  intro k
  by_cases hTerm : A.terminatedAt k
  · -- Once the method has terminated, the iterate sequence is frozen.
    have hx : A (k + 1) = A k := A.x_eq_succ_of_terminatedAt hTerm
    simp [hx]
  · have hk : A.ε < ‖A.g k‖ := lt_of_not_ge hTerm
    have hMin : IsMinOn (LineSearch.profile f (A k) (A.d k)) (Set.Ici 0) (A.α k) :=
      hExactLineSearch.isMinOn k
    have hOpt :
        LineSearch.profile f (A k) (A.d k) (A.α k) ≤
          LineSearch.profile f (A k) (A.d k) 0 :=
      (isMinOn_iff.mp hMin) 0 (by simp)
    -- Compare the accepted step against the feasible zero step.
    simpa [LineSearch.profile_apply, LineSearch.profile_zero, A.update k hk] using hOpt

/-- Helper for Chapter05 Theorem 5.3.5: exact line search along the recorded DFP direction
`A.d k` transports to exact line search along the realized displacement
`A (k + 1) - A k`, with accepted step length `1`. -/
lemma dfpExactLineSearch_onRealizedStep
    {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (A : DfpMethod f)
    (hExactLineSearch : A.toGeneralQuasiNewtonMethod.HasExactLineSearchOnNonnegativeRay)
    (k : ℕ) :
    IsExactLineSearchStepOnNonnegativeRay f (A k) (A (k + 1) - A k) 1 := by
  by_cases hTerm : A.terminatedAt k
  · rw [isExactLineSearchStepOnNonnegativeRay_iff]
    constructor
    · norm_num
    -- After termination the iterate is frozen, so the realized-step profile is constant.
    intro α hα
    have hx : A (k + 1) = A k := A.x_eq_succ_of_terminatedAt hTerm
    simp [broydenStep, hx, LineSearch.profile_apply]
  · have hk : A.ε < ‖A.g k‖ := lt_of_not_ge hTerm
    have hα_pos : 0 < A.α k := (A.stepSpec hk).2.1
    have hStep :
        A (k + 1) - A k = A.α k • A.d k := by
      have hUpdate : A (k + 1) = A k + A.α k • A.d k := (A.stepSpec hk).2.2.1
      -- Rewrite the realized displacement through the recorded iterate update.
      calc
        A (k + 1) - A k = (A k + A.α k • A.d k) - A k := by rw [hUpdate]
        _ = A.α k • A.d k := by abel
    rw [isExactLineSearchStepOnNonnegativeRay_iff]
    constructor
    · norm_num
    -- Reparameterizing the line-search ray by the positive scalar `A.α k` identifies `1` as the
    -- exact minimizer on the realized step.
    intro α hα
    have hOpt :
        LineSearch.profile f (A k) (A.d k) (A.α k) ≤
          LineSearch.profile f (A k) (A.d k) (A.α k * α) := by
      exact (isMinOn_iff.mp (hExactLineSearch.isMinOn k)) _ (mul_nonneg hα_pos.le hα)
    simpa [hStep, LineSearch.profile_apply, one_smul, smul_smul, mul_assoc, mul_left_comm,
      mul_comm] using hOpt

/-- Helper for Chapter05 Theorem 5.3.5: if a positive multiple of `u k ^ 2` is controlled by a
sequence tending to `0`, then `u k` itself tends to `0`. -/
lemma tendsto_zero_of_mul_sq_le_of_tendsto_zero
    {a : ℝ} (ha : 0 < a) {u v : ℕ → ℝ}
    (hbound : ∀ k, a * u k ^ (2 : ℕ) ≤ v k)
    (hv : Tendsto v atTop (nhds 0)) :
    Tendsto u atTop (nhds 0) := by
  have hauSq : Tendsto (fun k ↦ a * u k ^ (2 : ℕ)) atTop (nhds 0) := by
    refine squeeze_zero ?_ hbound hv
    intro k
    positivity
  have huSq : Tendsto (fun k ↦ u k ^ (2 : ℕ)) atTop (nhds 0) := by
    -- Cancel the positive scalar once at the squared level.
    simpa [one_div, ha.ne', mul_assoc] using
      ((tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ 1 / a) atTop (nhds (1 / a))).mul hauSq)
  have huAbs : Tendsto (fun k ↦ |u k|) atTop (nhds 0) := by
    -- Taking square roots turns the squared convergence back into absolute-value convergence.
    simpa [Real.sqrt_sq_eq_abs] using Filter.Tendsto.sqrt huSq
  exact (tendsto_zero_iff_abs_tendsto_zero _).2 huAbs

/-- Helper for Chapter05 Theorem 5.3.5: exact line search on the realized DFP step forces the
next gradient to be orthogonal to that realized displacement. -/
lemma dfpExactLineSearch_stepOrthogonal
    {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (D : Set (EuclideanSpace ℝ (Fin n)))
    (A : DfpMethod f)
    (hExactLineSearch : A.toGeneralQuasiNewtonMethod.HasExactLineSearchOnNonnegativeRay)
    (hε : A.ε = 0)
    (h_assumption : HasQuasiNewtonGlobalConvergenceAssumptions D f A.x0)
    {k : ℕ}
    (hk : A.ε < ‖A.g k‖) :
    dotProduct (A.g (k + 1)) (A (k + 1) - A k) = 0 := by
  have hDerivZero :
      deriv (LineSearch.profile f (A k) (A (k + 1) - A k)) 1 = 0 := by
    have hRealized :
        IsExactLineSearchStepOnNonnegativeRay f (A k) (A (k + 1) - A k) 1 :=
      dfpExactLineSearch_onRealizedStep f A hExactLineSearch k
    have hlocal :
        IsLocalMin (LineSearch.profile f (A k) (A (k + 1) - A k)) 1 :=
      hRealized.isMinOn.isLocalMin (Ici_mem_nhds (by norm_num : (0 : ℝ) < 1))
    -- The realized step length `1` lies in the interior of the nonnegative ray.
    exact hlocal.deriv_eq_zero
  have hGradAt :
      HasGradientAt f (A.g (k + 1)) (A k + (1 : ℝ) • (A (k + 1) - A k)) := by
    -- Rewrite the next iterate as the base point plus the realized displacement.
    simpa [broydenStep, one_smul, sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using
      A.hasGradientAt (k + 1)
  have hDeriv :
      deriv (LineSearch.profile f (A k) (A (k + 1) - A k)) 1 =
        dotProduct (A.g (k + 1)) (A (k + 1) - A k) := by
    -- The derivative of the realized-step profile is the gradient pairing with that step.
    simpa [PiLp.inner_apply, dotProduct, mul_comm] using
      hGradAt.deriv_lineSearchObjective_apply
        (x := A k) (d := A (k + 1) - A k) (t := (1 : ℝ))
  rw [hDeriv] at hDerivZero
  exact hDerivZero

/-- Helper for Chapter05 Theorem 5.3.5: a symmetric DFP inverse update remains symmetric. This
keeps the metric cross terms on one spelling of `dotProduct` in the later scalar DFP identities.
-/
lemma dfpInverseUpdate_isSymm_local
    {n : ℕ} {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.IsSymm)
    (s y : EuclideanSpace ℝ (Fin n)) :
    (dfpInverseUpdate H s y).IsSymm := by
  ext i j
  simp [dfpInverseUpdate, Matrix.vecMulVec_apply, dotProduct, mul_comm, mul_assoc]
  simpa using hH.apply i j

/-- Helper for Chapter05 Theorem 5.3.5: every DFP matrix generated through a nonterminal prefix
is symmetric. The induction only uses the DFP update formula and the previous-step symmetry. -/
lemma dfpMethod_matrix_isSymm
    {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (A : DfpMethod f) :
    ∀ {k : ℕ}, A.GeneratedThrough k → (A.matrix k).IsSymm
  | 0, _ => by
      simpa [Matrix.isHermitian_iff_isSymm] using A.matrix0_posDef.1
  | k + 1, hGenerated => by
      have hPrev : (A.matrix k).IsSymm :=
        dfpMethod_matrix_isSymm A (hGenerated.of_le (Nat.le_succ k))
      have hk : A.ε < ‖A.g k‖ := hGenerated.notStopped (Nat.lt_succ_self k)
      rw [A.matrix_update_eq hk]
      exact dfpInverseUpdate_isSymm_local hPrev (A (k + 1) - A k) (A.g (k + 1) - A.g k)

/-- Helper for Chapter05 Theorem 5.3.5: the earlier Chapter 5 DFP positivity theorem applies to
the current run once its generated-through prefix is available locally. -/
lemma dfpMethod_matrix_posDef_local
    {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (A : DfpMethod f) :
    ∀ {k : ℕ}, A.GeneratedThrough k → (A.matrix k).PosDef
  | 0, _ => by
      simpa using A.matrix0_posDef
  | k + 1, hGenerated => by
      have hPrev : (A.matrix k).PosDef :=
        dfpMethod_matrix_posDef_local A (hGenerated.of_le (Nat.le_succ k))
      have hk : A.ε < ‖A.g k‖ := hGenerated.notStopped (Nat.lt_succ_self k)
      have hCurv :
          0 < dotProduct (A (k + 1) - A k) (A.g (k + 1) - A.g k) := by
        exact satisfiesCurvatureCondition_iff_dotProduct_pos.mp <|
          hGenerated.curvature (Nat.lt_succ_self k)
      rw [A.matrix_update_eq hk]
      exact
        dfpInverseUpdate_posDef_of_posDef_of_curvature
          (A.matrix k) hPrev (A (k + 1) - A k) (A.g (k + 1) - A.g k) hCurv

/-- Helper for Chapter05 Theorem 5.3.5: a subsequence whose gradient norms stay uniformly away
from `0` consists entirely of genuine nonterminal DFP stages, so the generated-through prefix,
positive-definite inverse matrix, positive-definite Hessian, and positive secant curvature are all
available at the realized subsequence stage. -/
lemma dfpSubsequenceStageData
    {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (D : Set (EuclideanSpace ℝ (Fin n)))
    (A : DfpMethod f)
    (hExactLineSearch : A.toGeneralQuasiNewtonMethod.HasExactLineSearchOnNonnegativeRay)
    (hε : A.ε = 0)
    (h_assumption : HasQuasiNewtonGlobalConvergenceAssumptions D f A.x0)
    {δ : ℝ} (hδ : 0 < δ) {t : ℕ → ℕ}
    (htLarge : ∀ i : ℕ, δ ≤ ‖A.g (t i)‖) :
    ∀ i : ℕ,
      A.ε < ‖A.g (t i)‖ ∧
        A.GeneratedThrough (t i + 1) ∧
        (A.matrix (t i + 1)).PosDef ∧
        (A.hessian (t i + 1)).PosDef ∧
        0 < dotProduct (A (t i + 1) - A (t i)) (A.g (t i + 1) - A.g (t i)) := by
  intro i
  have hk : A.ε < ‖A.g (t i)‖ := by
    -- Zero stopping tolerance plus the positive subsequence lower bound keeps the stage active.
    rw [hε]
    exact lt_of_lt_of_le hδ (htLarge i)
  have hGenerated : A.GeneratedThrough (t i + 1) :=
    A.generatedThrough hExactLineSearch hε h_assumption hk
  have hMatrixPosDef : (A.matrix (t i + 1)).PosDef :=
    dfpMethod_matrix_posDef_local A hGenerated
  have hHessianPosDef : (A.hessian (t i + 1)).PosDef := by
    -- The Hessian view is the inverse of the positive-definite inverse-form matrix.
    simpa [GeneralQuasiNewtonMethod.hessian] using hMatrixPosDef.inv
  have hCurvature :
      0 < dotProduct (A (t i + 1) - A (t i)) (A.g (t i + 1) - A.g (t i)) :=
    A.secant_curvature_pos hExactLineSearch hε h_assumption hk
  exact ⟨hk, hGenerated, hMatrixPosDef, hHessianPosDef, hCurvature⟩

/-- Helper for Chapter05 Theorem 5.3.5: if the DFP gradient norms do not tend to zero, then some
positive lower bound persists along a strictly increasing subsequence. This packages the
`frequently` front-end needed for the later trace contradiction. -/
lemma dfpExtractLargeGradientSubsequence_of_not_tendsto_zero
    {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (A : DfpMethod f)
    (hNot : ¬ Tendsto (fun k ↦ ‖A.g k‖) atTop (nhds 0)) :
    ∃ ε > 0, ∃ t : ℕ → ℕ, StrictMono t ∧ ∀ i : ℕ, ε ≤ ‖A.g (t i)‖ := by
  have hNotNorm :
      ¬ Tendsto (fun k : ℕ ↦ ‖A.g k‖) atTop (nhds (0 : ℝ)) := hNot
  have hnorm_char :
      Tendsto (fun k : ℕ ↦ ‖A.g k‖) atTop (nhds (0 : ℝ)) ↔
        ∀ ε > 0, ∃ N, ∀ n ≥ N, dist (‖A.g n‖) 0 < ε := by
    exact Metric.tendsto_atTop
  rw [hnorm_char] at hNotNorm
  push Not at hNotNorm
  rcases hNotNorm with ⟨ε, hε, hFail⟩
  have hFreq : ∃ᶠ k : ℕ in atTop, ε ≤ ‖A.g k‖ := by
    -- Rewrite the negated metric convergence statement into the frequent lower bound needed for
    -- subsequence extraction.
    rw [frequently_atTop]
    intro N
    rcases hFail N with ⟨n, hnN, hn⟩
    refine ⟨n, hnN, ?_⟩
    simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg _)] using hn
  obtain ⟨t, htMono, htLarge⟩ := Filter.extraction_of_frequently_atTop hFreq
  refine ⟨ε, hε, t, htMono, fun i ↦ ?_⟩
  -- The extracted subsequence already lives in the recorded DFP gradient-norm spelling.
  exact htLarge i

/-- Helper for Chapter05 Theorem 5.3.5: exact line search and zero stopping tolerance keep the
frozen generic quasi-Newton owner inside the Chapter 5 level set. -/
lemma dfpOwner_iterates_mem_levelSet
    {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (D : Set (EuclideanSpace ℝ (Fin n)))
    (A : DfpMethod f)
    (hExactLineSearch : A.toGeneralQuasiNewtonMethod.HasExactLineSearchOnNonnegativeRay)
    (hε : A.ε = 0)
    (h_assumption : HasQuasiNewtonGlobalConvergenceAssumptions D f A.x0) :
    ∀ k : ℕ, A.toGeneralQuasiNewtonMethod k ∈ quasiNewtonLevelSet f A.x0 := by
  intro k
  -- The generic owner sees the same iterate sequence as the DFP owner.
  simpa using A.x_mem_levelSet hExactLineSearch hε k

/-- Helper for Chapter05 Theorem 5.3.5: on the frozen generic owner, the realized DFP
displacement is already the accepted exact line-search step of length `1`. -/
lemma dfpOwner_realizedStep_exactLineSearch
    {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (D : Set (EuclideanSpace ℝ (Fin n)))
    (A : DfpMethod f)
    (hExactLineSearch : A.toGeneralQuasiNewtonMethod.HasExactLineSearchOnNonnegativeRay)
    (hε : A.ε = 0)
    (h_assumption : HasQuasiNewtonGlobalConvergenceAssumptions D f A.x0) :
    ∀ k : ℕ,
      IsExactLineSearchStepOnNonnegativeRay
        f
        (A.toGeneralQuasiNewtonMethod k)
        (broydenStep A.toGeneralQuasiNewtonMethod k)
        1 := by
  intro k
  -- The realized displacement spelling coincides with the frozen owner's step object.
  simpa [broydenStep] using dfpExactLineSearch_onRealizedStep f A hExactLineSearch k

/-- Helper for Chapter05 Theorem 5.3.5: each realized DFP step satisfies the same one-step
strong-convexity objective drop as the generic Chapter 5 exact-line-search step. -/
lemma dfpOneStepObjectiveDrop
    {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (D : Set (EuclideanSpace ℝ (Fin n)))
    (A : DfpMethod f)
    (hExactLineSearch : A.toGeneralQuasiNewtonMethod.HasExactLineSearchOnNonnegativeRay)
    (hε : A.ε = 0)
    (h_assumption : HasQuasiNewtonGlobalConvergenceAssumptions D f A.x0)
    {m : ℝ} (hStrong : StrongConvexOn D m f)
    (k : ℕ) :
    (m / 2) * ‖A (k + 1) - A k‖ ^ (2 : ℕ) ≤ f (A k) - f (A (k + 1)) := by
  let hIterates : ∀ k : ℕ, A.toGeneralQuasiNewtonMethod k ∈ quasiNewtonLevelSet f A.x0 :=
    dfpOwner_iterates_mem_levelSet f D A hExactLineSearch hε h_assumption
  let hStepExact :
      ∀ k : ℕ,
        IsExactLineSearchStepOnNonnegativeRay
          f
          (A.toGeneralQuasiNewtonMethod k)
          (broydenStep A.toGeneralQuasiNewtonMethod k)
          1 :=
    dfpOwner_realizedStep_exactLineSearch f D A hExactLineSearch hε h_assumption
  -- Route correction: specialize the small objective-drop helper directly to the realized DFP
  -- step instead of transporting the entire summability theorem through the frozen owner.
  simpa [broydenStep] using
    oneStepObjectiveDrop
      (A := A.toGeneralQuasiNewtonMethod)
      (D := D)
      (f := f)
      (hA := h_assumption)
      (hIterates := hIterates)
      (hExactLineSearch := hStepExact)
      hStrong
      k

/-- Helper for Chapter05 Theorem 5.3.5: under exact line search, the realized DFP step-square
series is summable. -/
lemma dfpStepNormSq_summable_of_exactLineSearch
    {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (D : Set (EuclideanSpace ℝ (Fin n)))
    (A : DfpMethod f)
    (hExactLineSearch : A.toGeneralQuasiNewtonMethod.HasExactLineSearchOnNonnegativeRay)
    (hε : A.ε = 0)
    (h_assumption : HasQuasiNewtonGlobalConvergenceAssumptions D f A.x0) :
    Summable (fun k ↦ ‖A (k + 1) - A k‖ ^ (2 : ℕ)) := by
  let hIterates : ∀ k : ℕ, A.toGeneralQuasiNewtonMethod k ∈ quasiNewtonLevelSet f A.x0 :=
    dfpOwner_iterates_mem_levelSet f D A hExactLineSearch hε h_assumption
  rcases h_assumption.lower_hessian with ⟨m, hm, hLowerD⟩
  have hStrong : StrongConvexOn D m f := by
    exact
      (strongConvexOn_iff_iteratedFDeriv_lower_bound
        h_assumption.open_domain h_assumption.convex_domain h_assumption.contDiffOn m).2 hLowerD
  rcases
      objectiveLowerBoundOnLevelSet
        (A := A.toGeneralQuasiNewtonMethod)
        (D := D)
        (f := f)
        (hA := h_assumption)

    with ⟨c, hc⟩
  have hscaled :
      Summable (fun k ↦ (m / 2) * ‖A (k + 1) - A k‖ ^ (2 : ℕ)) := by
    refine summable_of_sum_range_le (c := f (A 0) - c) (fun _ ↦ by positivity) ?_
    intro N
    calc
      ∑ i ∈ Finset.range N, (m / 2) * ‖A (i + 1) - A i‖ ^ (2 : ℕ)
          = (m / 2) * Finset.sum (Finset.range N) (fun i ↦ ‖A (i + 1) - A i‖ ^ (2 : ℕ)) := by
              rw [Finset.mul_sum]
      _ ≤ f (A 0) - f (A N) := by
            -- Reuse the telescoping objective-gap estimate after freezing the DFP spelling.
            simpa [broydenStep] using
              sumRange_stepNormSq_le_objectiveGap
                (A := A.toGeneralQuasiNewtonMethod)
                (D := D)
                (f := f)
                (hA := h_assumption)
                (hIterates := hIterates)
                (hExactLineSearch :=
                  dfpOwner_realizedStep_exactLineSearch
                    f D A hExactLineSearch hε h_assumption)
                hStrong
                N
      _ ≤ f (A 0) - c := by
            gcongr
            exact hc (A N) (hIterates N)
  have hm_ne : m / 2 ≠ 0 := by
    positivity
  -- Cancel the positive strong-convexity factor once at the series level.
  simpa using (summable_mul_left_iff hm_ne).mp hscaled

/-- Helper for Chapter05 Theorem 5.3.5: under exact line search, the realized DFP secant-square
series is summable. -/
lemma dfpSecantNormSq_summable_of_exactLineSearch
    {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (D : Set (EuclideanSpace ℝ (Fin n)))
    (A : DfpMethod f)
    (hExactLineSearch : A.toGeneralQuasiNewtonMethod.HasExactLineSearchOnNonnegativeRay)
    (hε : A.ε = 0)
    (h_assumption : HasQuasiNewtonGlobalConvergenceAssumptions D f A.x0) :
    Summable (fun k ↦ ‖A.g (k + 1) - A.g k‖ ^ (2 : ℕ)) := by
  let hIterates : ∀ k : ℕ, A.toGeneralQuasiNewtonMethod k ∈ quasiNewtonLevelSet f A.x0 :=
    dfpOwner_iterates_mem_levelSet f D A hExactLineSearch hε h_assumption
  rcases h_assumption.lower_hessianOn_levelSet with ⟨m, hm, hLower⟩
  rcases h_assumption.upper_hessianOn_levelSet with ⟨M, hM, hUpper⟩
  have hStep :
      Summable (fun k ↦ ‖A (k + 1) - A k‖ ^ (2 : ℕ)) :=
    dfpStepNormSq_summable_of_exactLineSearch f D A hExactLineSearch hε h_assumption
  have hScaled :
      Summable (fun k ↦ M ^ (2 : ℕ) * ‖A (k + 1) - A k‖ ^ (2 : ℕ)) := by
    exact Summable.mul_left _ hStep
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) ?_ hScaled
  intro k
  -- Compare each realized secant square directly to the realized step square on the same DFP
  -- stage, so the summability front-end stays in DFP spelling.
  simpa [broydenStep, broydenSecant] using
    secantNormSq_le_mul_stepNormSq
      (A := A.toGeneralQuasiNewtonMethod)
      (D := D)
      (f := f)
      (hA := h_assumption)
      (hIterates := hIterates)
      hm
      hM
      hLower
      hUpper
      k

/-- Helper for Chapter05 Theorem 5.3.5: once the frozen-owner specialization of Lemma 5.3.3 is
compiled behind the support bridge, both realized DFP step norms and realized secant norms tend
to `0`. -/
lemma dfpRealizedNorms_tendsto_zero
    {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (D : Set (EuclideanSpace ℝ (Fin n)))
    (A : DfpMethod f)
    (hExactLineSearch : A.toGeneralQuasiNewtonMethod.HasExactLineSearchOnNonnegativeRay)
    (hε : A.ε = 0)
    (h_assumption : HasQuasiNewtonGlobalConvergenceAssumptions D f A.x0) :
    Tendsto (fun k ↦ ‖A (k + 1) - A k‖) atTop (nhds 0) ∧
      Tendsto (fun k ↦ ‖A.g (k + 1) - A.g k‖) atTop (nhds 0) := by
  have hStepSq :=
    dfpStepNormSq_summable_of_exactLineSearch f D A hExactLineSearch hε h_assumption
  have hSecantSq :=
    dfpSecantNormSq_summable_of_exactLineSearch f D A hExactLineSearch hε h_assumption
  constructor
  · -- Route correction: consume the local DFP-native step summability lemma rather than the
    -- frozen-owner bridge wrapper.
    simpa using
      tendsto_zero_of_mul_sq_le_of_tendsto_zero
        (a := 1)
        (by norm_num)
        (u := fun k ↦ ‖A (k + 1) - A k‖)
        (v := fun k ↦ ‖A (k + 1) - A k‖ ^ (2 : ℕ))
        (fun k ↦ by simp)
        (Summable.tendsto_atTop_zero hStepSq)
  · -- The same square-summability argument applies to the realized secant norms.
    simpa using
      tendsto_zero_of_mul_sq_le_of_tendsto_zero
        (a := 1)
        (by norm_num)
        (u := fun k ↦ ‖A.g (k + 1) - A.g k‖)
        (v := fun k ↦ ‖A.g (k + 1) - A.g k‖ ^ (2 : ℕ))
        (fun k ↦ by simp)
        (Summable.tendsto_atTop_zero hSecantSq)

/-- Helper for Chapter05 Theorem 5.3.5: applying the inverse matrix to its forward Euclidean
action recovers the original vector. This keeps later DFP step normalization on the cheap
matrix-action layer instead of reopening inverse transport. -/
lemma inverseToEuclideanLin_cancel_left
    {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (hMdet : IsUnit M.det)
    (s : EuclideanSpace ℝ (Fin n)) :
    Matrix.toEuclideanLin (M⁻¹) (Matrix.toEuclideanLin M s) = s := by
  -- Apply `ofLp` once so the inverse relation becomes the matrix identity `M⁻¹ * M = 1`.
  apply WithLp.ofLp_injective
  have hmul :
      (M⁻¹ * M).mulVec s.ofLp = (1 : Matrix (Fin n) (Fin n) ℝ).mulVec s.ofLp := by
    simpa using
      congrArg (fun A : Matrix (Fin n) (Fin n) ℝ ↦ A.mulVec s.ofLp)
        (Matrix.nonsing_inv_mul M hMdet)
  simpa [Matrix.ofLp_toLpLin (p := (2 : ENNReal)) (q := (2 : ENNReal)),
    Matrix.mulVec_mulVec] using hmul

/-- Helper for Chapter05 Theorem 5.3.5: applying a nonsingular matrix after its inverse
Euclidean action also recovers the original vector. This is the right-cancellation companion
used when a Hessian-side transport lands in the spelling `M (M⁻¹ x)`. -/
lemma toEuclideanLin_inverse_cancel_right
    {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (hMdet : IsUnit M.det)
    (s : EuclideanSpace ℝ (Fin n)) :
    Matrix.toEuclideanLin M (Matrix.toEuclideanLin (M⁻¹) s) = s := by
  -- Apply `ofLp` once so the cancellation becomes the matrix identity `M * M⁻¹ = 1`.
  apply WithLp.ofLp_injective
  have hmul :
      (M * M⁻¹).mulVec s.ofLp = (1 : Matrix (Fin n) (Fin n) ℝ).mulVec s.ofLp := by
    simpa using
      congrArg (fun A : Matrix (Fin n) (Fin n) ℝ ↦ A.mulVec s.ofLp)
        (Matrix.mul_nonsing_inv_cancel_right (A := M) (B := (1 : Matrix (Fin n) (Fin n) ℝ))
          hMdet)
  simpa [Matrix.ofLp_toLpLin (p := (2 : ENNReal)) (q := (2 : ENNReal)),
    Matrix.mulVec_mulVec] using hmul

/-- Helper for Chapter05 Theorem 5.3.5: Euclidean matrix actions compose by matrix
multiplication. This keeps later inverse/Hessian transport at the action layer instead of
reopening coordinate formulas. -/
lemma QuasiNewton.toEuclideanLin_mul_apply
    {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ)
    (z : EuclideanSpace ℝ (Fin n)) :
    Matrix.toEuclideanLin (A * B) z =
      Matrix.toEuclideanLin A (Matrix.toEuclideanLin B z) := by
  -- Apply `ofLp` once so matrix composition becomes the standard `mulVec` composition formula.
  apply WithLp.ofLp_injective
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]

/-- Helper for Chapter05 Theorem 5.3.5: the left rank-one projector from the BFGS compact form
acts on a test vector by subtracting the corresponding rank-one correction. -/
private lemma rankOneProjector_apply
    {n : ℕ} (s y z : EuclideanSpace ℝ (Fin n)) (ρ : ℝ) :
    Matrix.toEuclideanLin (1 - ρ • Matrix.vecMulVec s y) z =
      z - (ρ * dotProduct y z) • s := by
  -- Expand the matrix action coordinatewise and collapse the outer product on `z`.
  ext i
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.vecMulVec_mulVec, dotProduct,
    sub_eq_add_neg]
  ring

/-- Helper for Chapter05 Theorem 5.3.5: a scaled rank-one self-outer-product acts by the
expected scalar multiple of the stored vector. -/
private lemma scaledVecMulVecSelf_apply
    {n : ℕ} (s z : EuclideanSpace ℝ (Fin n)) (ρ : ℝ) :
    Matrix.toEuclideanLin (ρ • Matrix.vecMulVec s s) z =
      (ρ * dotProduct s z) • s := by
  -- Evaluate the scaled outer product on `z` and collect the common scalar factor.
  ext i
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.vecMulVec_mulVec, dotProduct]
  ring

/-- Helper for Chapter05 Theorem 5.3.5: in the symmetric matrix setting, the Hessian-side BFGS
sandwich is the rank-one outer product of `B s` with itself. -/
lemma symmetricSandwich_eq_rankOneOfMulVec_local
    {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ} (hB : Matrix.IsSymm B)
    (s : EuclideanSpace ℝ (Fin n)) :
    B * Matrix.vecMulVec s s * B =
      Matrix.vecMulVec (Matrix.toEuclideanLin B s) (Matrix.toEuclideanLin B s) := by
  have hVecMul : Matrix.vecMul s.ofLp B = Matrix.toEuclideanLin B s := by
    simpa [hB.eq] using Matrix.vecMul_transpose B s
  -- Rewrite both row factors through symmetry, then collapse the rank-one products.
  calc
    B * Matrix.vecMulVec s s * B
        = Matrix.vecMulVec (Matrix.toEuclideanLin B s) s * B := by
            simp [Matrix.mul_vecMulVec, Matrix.toEuclideanLin, Matrix.toLpLin_apply]
    _ = Matrix.vecMulVec (Matrix.toEuclideanLin B s) (Matrix.vecMul s.ofLp B) := by
          rw [Matrix.vecMulVec_mul]
    _ = Matrix.vecMulVec (Matrix.toEuclideanLin B s) (Matrix.toEuclideanLin B s) := by
          rw [hVecMul]

/-- Helper for Chapter05 Theorem 5.3.5: if `B` acts as a left inverse of `H`, then one
Hessian-side BFGS update composed with the matching inverse-side BFGS update still acts as the
identity. This local one-step bridge avoids importing the later L-BFGS history API. -/
lemma bfgsHessianUpdate_comp_bfgsInverseUpdate_apply_local
    {n : ℕ} (B H : Matrix (Fin n) (Fin n) ℝ)
    (s y z : EuclideanSpace ℝ (Fin n))
    (hB : B.PosDef)
    (hLeftInv : ∀ u : EuclideanSpace ℝ (Fin n),
      Matrix.toEuclideanLin B (Matrix.toEuclideanLin H u) = u)
    (hcurv : 0 < dotProduct s y) :
    Matrix.toEuclideanLin (bfgsHessianUpdate B s y)
      (Matrix.toEuclideanLin (bfgsInverseUpdate H s y) z) = z := by
  let ρ : ℝ := (dotProduct s y)⁻¹
  let α : ℝ := ρ * dotProduct s z
  let q : EuclideanSpace ℝ (Fin n) := z - α • y
  let r : EuclideanSpace ℝ (Fin n) := Matrix.toEuclideanLin H q
  let β : ℝ := ρ * dotProduct y r
  have hBsymm : B.IsSymm := by
    simpa using hB.isHermitian
  have hs_ne : s ≠ 0 := by
    intro hs_zero
    simpa [hs_zero] using hcurv.ne'
  have hsBs_pos : 0 < dotProduct s (Matrix.toEuclideanLin B s) := by
    have hs_ne' : s.1 ≠ 0 := by
      simpa using hs_ne
    simpa [dotProduct] using hB.dotProduct_mulVec_pos hs_ne'
  have hq :
      Matrix.toEuclideanLin (1 - ρ • Matrix.vecMulVec y s) z = q := by
    -- The right compact projector removes the `y` component measured against `s`.
    simpa only [q, α] using rankOneProjector_apply y s z ρ
  have hr :
      Matrix.toEuclideanLin H (Matrix.toEuclideanLin (1 - ρ • Matrix.vecMulVec y s) z) = r := by
    -- The intermediate vector `r` is just the seed inverse matrix applied to the projected
    -- vector `q`.
    simpa only [q, r] using congrArg (Matrix.toEuclideanLin H) hq
  have hleft :
      Matrix.toEuclideanLin (1 - ρ • Matrix.vecMulVec s y) r = r - β • s := by
    -- The left compact projector contributes the forward correction coefficient `β`.
    simpa only [β] using rankOneProjector_apply s y r ρ
  have hright :
      Matrix.toEuclideanLin (ρ • Matrix.vecMulVec s s) z = α • s := by
    -- The rank-one secant term contributes the remaining `α • s`.
    simpa only [α] using scaledVecMulVecSelf_apply s z ρ
  have hSeedLeftInv : Matrix.toEuclideanLin B r = q := by
    -- Reuse the seed inverse relation at the projected vector `q`.
    simpa [r] using hLeftInv q
  have hBs_r :
      dotProduct (Matrix.toEuclideanLin B s) r = dotProduct s q := by
    -- Move the `B` action across the dot product and then collapse with the seed left inverse.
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
      dsimp [α, ρ]
      field_simp [hcurv.ne']
    calc
      dotProduct (Matrix.toEuclideanLin B s) r = dotProduct s q := hBs_r
      _ = dotProduct s z - α * dotProduct s y := by
            simp [q, dotProduct_sub, dotProduct_smul, dotProduct_comm]
      _ = 0 := by rw [hα_mul]; ring
  have hInvApply :
      Matrix.toEuclideanLin (bfgsInverseUpdate H s y) z = r + (α - β) • s := by
    -- Expand the compact inverse BFGS update once and identify its three projector pieces.
    calc
      Matrix.toEuclideanLin (bfgsInverseUpdate H s y) z
          = Matrix.toEuclideanLin
              ((1 - ρ • Matrix.vecMulVec s y) * H * (1 - ρ • Matrix.vecMulVec y s)) z +
              Matrix.toEuclideanLin (ρ • Matrix.vecMulVec s s) z := by
                simp only [bfgsInverseUpdate, ρ, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
                  Matrix.add_mulVec, Matrix.smul_mulVec, WithLp.toLp_add]
      _ = Matrix.toEuclideanLin (1 - ρ • Matrix.vecMulVec s y)
              (Matrix.toEuclideanLin H (Matrix.toEuclideanLin (1 - ρ • Matrix.vecMulVec y s) z)) +
              α • s := by
                rw [hright]
                simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec,
                  Matrix.mul_assoc]
      _ = (r - β • s) + α • s := by rw [hr, hleft]
      _ = r + (α - β) • s := by
            calc
              (r - β • s) + α • s = α • s + (r + -(β • s)) := by
                  simp [sub_eq_add_neg, add_assoc, add_left_comm, add_comm]
              _ = r + (α • s + -(β • s)) := by
                    simp [add_assoc, add_left_comm, add_comm]
              _ = r + (α • s + -β • s) := by simp
              _ = r + (α + -β) • s := by rw [add_smul]
              _ = r + (α - β) • s := by simp [sub_eq_add_neg]
  have hRankOneTerm :
      Matrix.toEuclideanLin ((dotProduct y s)⁻¹ • Matrix.vecMulVec y y)
        (r + (α - β) • s) = α • y := by
    -- The Hessian-side rank-one term contributes exactly the forward coefficient `α`.
    rw [scaledVecMulVecSelf_apply]
    have hcoeff :
        (dotProduct y s)⁻¹ *
            dotProduct y (r + (α - β) • s) = α := by
      have hys : dotProduct y s = dotProduct s y := by rw [dotProduct_comm]
      have hys_ne : dotProduct y s ≠ 0 := by simpa [hys] using hcurv.ne'
      have hβEq : (dotProduct y s)⁻¹ * dotProduct y r = β := by
        dsimp [β, ρ]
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
    -- The Hessian-side sandwich only sees the final `s` component because the `r` part is
    -- orthogonal to `B s`.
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
            rw [symmetricSandwich_eq_rankOneOfMulVec_local hBsymm s]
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
    _ = z := by simp [q]

/-- Helper for Chapter05 Theorem 5.3.5: in the symmetric matrix setting, the Hessian-side BFGS
update is exactly the DFP inverse update with the secant data swapped. -/
lemma bfgsHessianUpdate_eq_dfpInverseUpdate_swapped_local
    {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ)
    (hB : B.IsSymm) (s y : EuclideanSpace ℝ (Fin n)) :
    bfgsHessianUpdate B s y = dfpInverseUpdate B y s := by
  -- Rewrite the symmetric BFGS Hessian update once into the swapped DFP inverse formula.
  simpa [dfpInverseUpdate, Matrix.toEuclideanLin, Matrix.toLpLin_apply, dotProduct_comm] using
    bfgsHessianUpdate_eq_explicitBase B hB s y

/-- Helper for Chapter05 Theorem 5.3.5: the realized DFP displacement is the accepted step size
times the stored inverse-matrix action on the current gradient. -/
lemma dfpRealizedStep_eq_negAlphaMatrixGradient
    {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (A : DfpMethod f) {k : ℕ}
    (hk : A.ε < ‖A.g k‖) :
    A (k + 1) - A k = -(A.α k) • Matrix.toEuclideanLin (A.matrix k) (A.g k) := by
  have hUpdate : A (k + 1) = A k + A.α k • A.d k := (A.stepSpec hk).2.2.1
  have hDir :
      A.d k = -Matrix.toEuclideanLin (A.matrix k) (A.g k) :=
    A.toGeneralQuasiNewtonMethod.direction_eq_matrix hk
  -- Normalize the realized displacement through the accepted DFP step and the matrix-side
  -- search-direction formula.
  calc
    A (k + 1) - A k = A.α k • A.d k := by
      rw [hUpdate]
      abel
    _ = A.α k • (-Matrix.toEuclideanLin (A.matrix k) (A.g k)) := by rw [hDir]
    _ = -(A.α k) • Matrix.toEuclideanLin (A.matrix k) (A.g k) := by
      simp [smul_neg]

/-- Helper for Chapter05 Theorem 5.3.5: exact line search makes the next gradient orthogonal to
the current inverse-matrix image of the gradient. This is the cheap cross-term vanishing used in
the DFP quadratic-form algebra. -/
lemma dfpNextGradient_dot_matrixGradient_eq_zero
    {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (D : Set (EuclideanSpace ℝ (Fin n)))
    (A : DfpMethod f)
    (hExactLineSearch : A.toGeneralQuasiNewtonMethod.HasExactLineSearchOnNonnegativeRay)
    (hε : A.ε = 0)
    (h_assumption : HasQuasiNewtonGlobalConvergenceAssumptions D f A.x0)
    {k : ℕ}
    (hk : A.ε < ‖A.g k‖) :
    dotProduct (A.g (k + 1)) (Matrix.toEuclideanLin (A.matrix k) (A.g k)) = 0 := by
  have hOrth :
      dotProduct (A.g (k + 1)) (A (k + 1) - A k) = 0 :=
    dfpExactLineSearch_stepOrthogonal f D A hExactLineSearch hε h_assumption hk
  have hStep :
      A (k + 1) - A k = -(A.α k) • Matrix.toEuclideanLin (A.matrix k) (A.g k) :=
    dfpRealizedStep_eq_negAlphaMatrixGradient A hk
  have hAlphaPos : 0 < A.α k := (A.stepSpec hk).2.1
  have hStepOfLp :
      (A.x (k + 1)).ofLp - (A.x k).ofLp =
        -(A.α k) • (Matrix.toEuclideanLin (A.matrix k) (A.g k)).ofLp := by
    simpa using congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v.ofLp) hStep
  have hMulZero :
      A.α k * dotProduct (A.g (k + 1))
        (Matrix.toEuclideanLin (A.matrix k) (A.g k)) = 0 := by
    -- Rewrite the orthogonality identity through the `ofLp` spelling of the realized step.
    rw [hStepOfLp] at hOrth
    rw [dotProduct_smul, smul_eq_mul, neg_mul] at hOrth
    have hInnerZero :
        A.α k * ((A.g (k + 1)).ofLp ⬝ᵥ
          (Matrix.toEuclideanLin (A.matrix k) (A.g k)).ofLp) = 0 := by
      linarith
    simpa [PiLp.inner_apply, dotProduct] using hInnerZero
  exact (mul_eq_zero.mp hMulZero).resolve_left (ne_of_gt hAlphaPos)

/-- Helper for Chapter05 Theorem 5.3.5: applying the Hessian-side matrix `A.hessian k` to the
realized DFP step recovers the source scalar form `-αₖ gₖ`. This freezes the inverse transport
once before the trace algebra. -/
lemma dfpHessian_apply_step_eq_negAlphaGradient
    {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (A : DfpMethod f) {k : ℕ}
    (hGenerated : A.GeneratedThrough (k + 1))
    (hk : A.ε < ‖A.g k‖) :
    Matrix.toEuclideanLin (A.hessian k) (A (k + 1) - A k) = -(A.α k) • A.g k := by
  have hMatrixPosDef : (A.matrix k).PosDef :=
    dfpMethod_matrix_posDef_local A (hGenerated.of_le (Nat.le_succ k))
  have hMatrixDet : IsUnit (A.matrix k).det :=
    isUnit_iff_ne_zero.mpr (ne_of_gt hMatrixPosDef.det_pos)
  have hStep :
      A (k + 1) - A k = -(A.α k) • Matrix.toEuclideanLin (A.matrix k) (A.g k) :=
    dfpRealizedStep_eq_negAlphaMatrixGradient A hk
  -- Rewrite the realized step through the inverse-form matrix action, then collapse the inverse
  -- pair with the positive-definite determinant witness.
  calc
    Matrix.toEuclideanLin (A.hessian k) (A (k + 1) - A k)
        = Matrix.toEuclideanLin ((A.matrix k)⁻¹)
            (-(A.α k) • Matrix.toEuclideanLin (A.matrix k) (A.g k)) := by
              rw [GeneralQuasiNewtonMethod.hessian, hStep]
    _ = -(A.α k) •
          Matrix.toEuclideanLin ((A.matrix k)⁻¹)
            (Matrix.toEuclideanLin (A.matrix k) (A.g k)) := by
              simp
    _ = -(A.α k) • A.g k := by
          rw [inverseToEuclideanLin_cancel_left (A.matrix k) hMatrixDet (A.g k)]

/-- Helper for Chapter05 Theorem 5.3.5: the secant quadratic form for `A.matrix k` splits into
the sum of the next and current gradient quadratic forms once exact line search kills the cross
terms. This is the scalar normal form behind source formula `(5.3.17)`. -/
lemma dfpSecantQuadraticForm_eq_next_add_current
    {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (D : Set (EuclideanSpace ℝ (Fin n)))
    (A : DfpMethod f)
    (hExactLineSearch : A.toGeneralQuasiNewtonMethod.HasExactLineSearchOnNonnegativeRay)
    (hε : A.ε = 0)
    (h_assumption : HasQuasiNewtonGlobalConvergenceAssumptions D f A.x0)
    {k : ℕ}
    (hGenerated : A.GeneratedThrough (k + 1))
    (hk : A.ε < ‖A.g k‖) :
    dotProduct (A.g (k + 1) - A.g k)
        (Matrix.toEuclideanLin (A.matrix k) (A.g (k + 1) - A.g k)) =
      dotProduct (A.g (k + 1)) (Matrix.toEuclideanLin (A.matrix k) (A.g (k + 1))) +
        dotProduct (A.g k) (Matrix.toEuclideanLin (A.matrix k) (A.g k)) := by
  have hSymm : (A.matrix k).IsSymm :=
    dfpMethod_matrix_isSymm A (hGenerated.of_le (Nat.le_succ k))
  have hCross :
      dotProduct (A.g (k + 1)) (Matrix.toEuclideanLin (A.matrix k) (A.g k)) = 0 :=
    dfpNextGradient_dot_matrixGradient_eq_zero
      f D A hExactLineSearch hε h_assumption hk
  have hCross' :
      dotProduct (A.g k) (Matrix.toEuclideanLin (A.matrix k) (A.g (k + 1))) = 0 := by
    rw [← dotProduct_toEuclideanLin_of_isSymm hSymm (A.g k) (A.g (k + 1))]
    simpa [dotProduct_comm] using hCross
  -- Expand the secant quadratic form once and eliminate the two mixed terms by exact-line-search
  -- orthogonality in matrix spelling.
  calc
    dotProduct (A.g (k + 1) - A.g k)
        (Matrix.toEuclideanLin (A.matrix k) (A.g (k + 1) - A.g k))
        =
          dotProduct (A.g (k + 1)) (Matrix.toEuclideanLin (A.matrix k) (A.g (k + 1))) -
            dotProduct (A.g (k + 1)) (Matrix.toEuclideanLin (A.matrix k) (A.g k)) -
            dotProduct (A.g k) (Matrix.toEuclideanLin (A.matrix k) (A.g (k + 1))) +
            dotProduct (A.g k) (Matrix.toEuclideanLin (A.matrix k) (A.g k)) := by
              simp [sub_eq_add_neg, dotProduct_add, dotProduct_sub, add_comm, add_left_comm,
                add_assoc]
    _ =
          dotProduct (A.g (k + 1)) (Matrix.toEuclideanLin (A.matrix k) (A.g (k + 1))) +
            dotProduct (A.g k) (Matrix.toEuclideanLin (A.matrix k) (A.g k)) := by
              rw [hCross, hCross']
              ring

/-- Helper for Chapter05 Theorem 5.3.5: once the next gradient is known to be nonzero, the
next inverse-side quadratic term is the harmonic mean of the old and current quadratic terms.
This is the scalar core of source formula `(5.3.17)` before taking reciprocals. -/
lemma dfpInverseQuadratic_step_eq_harmonicMean
    {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (D : Set (EuclideanSpace ℝ (Fin n)))
    (A : DfpMethod f)
    (hExactLineSearch : A.toGeneralQuasiNewtonMethod.HasExactLineSearchOnNonnegativeRay)
    (hε : A.ε = 0)
    (h_assumption : HasQuasiNewtonGlobalConvergenceAssumptions D f A.x0)
    {k : ℕ}
    (hGenerated : A.GeneratedThrough (k + 1))
    (hk : A.ε < ‖A.g k‖)
    (hNextGradPos : 0 < ‖A.g (k + 1)‖) :
    dotProduct (A.g (k + 1))
        (Matrix.toEuclideanLin (A.matrix (k + 1)) (A.g (k + 1))) =
      (dotProduct (A.g (k + 1))
          (Matrix.toEuclideanLin (A.matrix k) (A.g (k + 1))) *
        dotProduct (A.g k) (Matrix.toEuclideanLin (A.matrix k) (A.g k))) /
      (dotProduct (A.g (k + 1))
          (Matrix.toEuclideanLin (A.matrix k) (A.g (k + 1))) +
        dotProduct (A.g k) (Matrix.toEuclideanLin (A.matrix k) (A.g k))) := by
  let H : Matrix (Fin n) (Fin n) ℝ := A.matrix k
  let s : EuclideanSpace ℝ (Fin n) := A (k + 1) - A k
  let g0 : EuclideanSpace ℝ (Fin n) := A.g k
  let g1 : EuclideanSpace ℝ (Fin n) := A.g (k + 1)
  let y : EuclideanSpace ℝ (Fin n) := g1 - g0
  let qOld : ℝ := dotProduct g1 (Matrix.toEuclideanLin H g1)
  let qCur : ℝ := dotProduct g0 (Matrix.toEuclideanLin H g0)
  let v : EuclideanSpace ℝ (Fin n) := Matrix.toEuclideanLin H y
  have hMatrixPosDef : H.PosDef := by
    simpa [H] using dfpMethod_matrix_posDef_local A (hGenerated.of_le (Nat.le_succ k))
  have hg0_ne : g0 ≠ 0 := by
    intro hg0
    have hlt : A.ε < 0 := by simpa [g0, hg0] using hk
    exact (not_lt_of_ge A.epsilon_nonneg) hlt
  have hg1_ne : g1 ≠ 0 := norm_pos_iff.mp hNextGradPos
  have hqCur_pos : 0 < qCur := by
    have hg0_ne' : g0.1 ≠ 0 := by simpa [g0] using hg0_ne
    have hHg0 :
        (Matrix.toEuclideanLin H g0).ofLp = H.mulVec g0.ofLp := by
      rw [Matrix.ofLp_toEuclideanLin_apply]
    simpa [qCur, dotProduct, hHg0] using hMatrixPosDef.dotProduct_mulVec_pos hg0_ne'
  have hqOld_pos : 0 < qOld := by
    have hg1_ne' : g1.1 ≠ 0 := by simpa [g1] using hg1_ne
    have hHg1 :
        (Matrix.toEuclideanLin H g1).ofLp = H.mulVec g1.ofLp := by
      rw [Matrix.ofLp_toEuclideanLin_apply]
    simpa [qOld, dotProduct, hHg1] using hMatrixPosDef.dotProduct_mulVec_pos hg1_ne'
  have hOrthStep :
      dotProduct g1 s = 0 := by
    simpa [g1, s, dotProduct_comm] using
      dfpExactLineSearch_stepOrthogonal f D A hExactLineSearch hε h_assumption hk
  have hCross :
      dotProduct g1 (Matrix.toEuclideanLin H g0) = 0 := by
    simpa [H, g0, g1] using
      dfpNextGradient_dot_matrixGradient_eq_zero
        f D A hExactLineSearch hε h_assumption hk
  have hMetricDen :
      dotProduct y v = qOld + qCur := by
    simpa [H, g0, g1, y, v, qOld, qCur] using
      dfpSecantQuadraticForm_eq_next_add_current
        f D A hExactLineSearch hε h_assumption hGenerated hk
  have hNextMetric :
      dotProduct g1 v = qOld := by
    -- Exact-line-search orthogonality kills the mixed current/next term in the secant image.
    calc
      dotProduct g1 v = dotProduct g1 (Matrix.toEuclideanLin H (g1 - g0)) := by
        rfl
      _ = dotProduct g1 (Matrix.toEuclideanLin H g1) -
            dotProduct g1 (Matrix.toEuclideanLin H g0) := by
              simp [dotProduct_sub]
      _ = qOld - 0 := by rw [hCross]
      _ = qOld := by ring
  have hUpdate :
      A.matrix (k + 1) =
        H + (dotProduct s y)⁻¹ • Matrix.vecMulVec s s -
          (dotProduct y v)⁻¹ • Matrix.vecMulVec v v := by
    -- Route correction: rewrite the DFP update on the matrix side in the stable `v = H y`
    -- spelling before expanding the next quadratic term.
    rw [A.matrix_update_eq hk]
    change
      H + (dotProduct s y)⁻¹ • Matrix.vecMulVec s s -
          (dotProduct y (Matrix.toEuclideanLin H y))⁻¹ •
            Matrix.vecMulVec ((Matrix.toEuclideanLin H y)) ((Matrix.toEuclideanLin H y)) =
        H + (dotProduct s y)⁻¹ • Matrix.vecMulVec s s - (dotProduct y v)⁻¹ • Matrix.vecMulVec v v
    simp [v]
  have hExpanded :
      dotProduct g1 (Matrix.toEuclideanLin (A.matrix (k + 1)) g1) =
        qOld - qOld ^ (2 : ℕ) / (qOld + qCur) := by
    -- Expand the DFP update once: the step correction vanishes by exact line search, and the
    -- metric correction collapses to the square of the old quadratic term.
    rw [hUpdate]
    calc
      dotProduct g1 (Matrix.toEuclideanLin
          (H + (dotProduct s y)⁻¹ • Matrix.vecMulVec s s -
            (dotProduct y v)⁻¹ • Matrix.vecMulVec v v) g1)
          =
            dotProduct g1 (Matrix.toEuclideanLin H g1) +
              dotProduct g1
                (Matrix.toEuclideanLin ((dotProduct s y)⁻¹ • Matrix.vecMulVec s s) g1) -
              dotProduct g1
                (Matrix.toEuclideanLin ((dotProduct y v)⁻¹ • Matrix.vecMulVec v v) g1) := by
                  simp [dotProduct_add, dotProduct_sub]
      _ = qOld + 0 - dotProduct g1
            (Matrix.toEuclideanLin ((dotProduct y v)⁻¹ • Matrix.vecMulVec v v) g1) := by
              have hStepEval :
                  dotProduct g1
                      (Matrix.toEuclideanLin ((dotProduct s y)⁻¹ • Matrix.vecMulVec s s) g1) =
                    0 := by
                    calc
                      dotProduct g1
                          (Matrix.toEuclideanLin ((dotProduct s y)⁻¹ • Matrix.vecMulVec s s) g1)
                          =
                            (dotProduct s y)⁻¹ * dotProduct s g1 * dotProduct g1 s := by
                              rw [scaledVecMulVecSelf_apply]
                              simp [dotProduct_smul, smul_eq_mul, mul_comm, mul_left_comm,
                                mul_assoc]
                      _ = 0 := by rw [hOrthStep]; ring
              rw [show dotProduct g1 (Matrix.toEuclideanLin H g1) = qOld by rfl, hStepEval]
      _ = qOld - qOld ^ (2 : ℕ) / (qOld + qCur) := by
            have hMetricEval :
                dotProduct g1
                    (Matrix.toEuclideanLin ((dotProduct y v)⁻¹ • Matrix.vecMulVec v v) g1) =
                  qOld ^ (2 : ℕ) / (qOld + qCur) := by
                  calc
                    dotProduct g1
                        (Matrix.toEuclideanLin ((dotProduct y v)⁻¹ • Matrix.vecMulVec v v) g1)
                        = (dotProduct y v)⁻¹ * dotProduct v g1 * dotProduct g1 v := by
                            rw [scaledVecMulVecSelf_apply]
                            simp [dotProduct_smul, smul_eq_mul, mul_comm, mul_left_comm,
                              mul_assoc]
                    _ = qOld ^ (2 : ℕ) / (qOld + qCur) := by
                          rw [dotProduct_comm v g1, hNextMetric, hMetricDen]
                          field_simp [hqOld_pos.ne', hqCur_pos.ne']
            rw [hMetricEval]
            ring
  have hDenom_pos : 0 < qOld + qCur := by
    linarith
  -- Repackage the expanded quadratic identity into the harmonic-mean form expected downstream.
  calc
    dotProduct (A.g (k + 1))
        (Matrix.toEuclideanLin (A.matrix (k + 1)) (A.g (k + 1)))
        = qOld - qOld ^ (2 : ℕ) / (qOld + qCur) := by
            simpa [H, g1, qOld, qCur] using hExpanded
    _ = (qOld * qCur) / (qOld + qCur) := by
          field_simp [hqOld_pos.ne', hqCur_pos.ne', hDenom_pos.ne']
          ring
    _ =
        (dotProduct (A.g (k + 1))
            (Matrix.toEuclideanLin (A.matrix k) (A.g (k + 1))) *
          dotProduct (A.g k) (Matrix.toEuclideanLin (A.matrix k) (A.g k))) /
        (dotProduct (A.g (k + 1))
            (Matrix.toEuclideanLin (A.matrix k) (A.g (k + 1))) +
          dotProduct (A.g k) (Matrix.toEuclideanLin (A.matrix k) (A.g k))) := by
            rfl

/-- Helper for Chapter05 Theorem 5.3.5: after adding the missing side condition that the next
gradient is nonzero, the source reciprocal identity `(5.3.17)` holds in the theorem-local
quadratic spellings. -/
lemma dfpInverseQuadraticReciprocal_step
    {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (D : Set (EuclideanSpace ℝ (Fin n)))
    (A : DfpMethod f)
    (hExactLineSearch : A.toGeneralQuasiNewtonMethod.HasExactLineSearchOnNonnegativeRay)
    (hε : A.ε = 0)
    (h_assumption : HasQuasiNewtonGlobalConvergenceAssumptions D f A.x0)
    {k : ℕ}
    (hGenerated : A.GeneratedThrough (k + 1))
    (hk : A.ε < ‖A.g k‖)
    (hNextGradPos : 0 < ‖A.g (k + 1)‖) :
    let qNext :=
      dotProduct (A.g (k + 1))
        (Matrix.toEuclideanLin (A.matrix (k + 1)) (A.g (k + 1)))
    let qOld :=
      dotProduct (A.g (k + 1))
        (Matrix.toEuclideanLin (A.matrix k) (A.g (k + 1)))
    let qCur :=
      dotProduct (A.g k) (Matrix.toEuclideanLin (A.matrix k) (A.g k))
    1 / qNext = 1 / qOld + 1 / qCur := by
  let qNext : ℝ :=
    dotProduct (A.g (k + 1))
      (Matrix.toEuclideanLin (A.matrix (k + 1)) (A.g (k + 1)))
  let qOld : ℝ :=
    dotProduct (A.g (k + 1))
      (Matrix.toEuclideanLin (A.matrix k) (A.g (k + 1)))
  let qCur : ℝ :=
    dotProduct (A.g k) (Matrix.toEuclideanLin (A.matrix k) (A.g k))
  have hMatrixPosDef : (A.matrix k).PosDef := by
    simpa using dfpMethod_matrix_posDef_local A (hGenerated.of_le (Nat.le_succ k))
  have hNextMatrixPosDef : (A.matrix (k + 1)).PosDef :=
    dfpMethod_matrix_posDef_local A hGenerated
  have hgCur_ne : A.g k ≠ 0 := by
    intro hgCur
    have hlt : A.ε < 0 := by simpa [hgCur] using hk
    exact (not_lt_of_ge A.epsilon_nonneg) hlt
  have hqCur_pos : 0 < qCur := by
    have hgCur_ne' : (A.g k).1 ≠ 0 := by
      simpa using hgCur_ne
    have hHgCur :
        (A.H k (A.g k)).ofLp = (A.matrix k).mulVec (A.g k).ofLp := by
      calc
        (A.H k (A.g k)).ofLp = (((A.matrix k).toEuclideanLin) (A.g k)).ofLp := by
          rw [A.matrix_toEuclideanLin k]
        _ = (A.matrix k).mulVec (A.g k).ofLp := by
          rw [Matrix.ofLp_toEuclideanLin_apply]
    simpa [qCur, dotProduct, hHgCur] using hMatrixPosDef.dotProduct_mulVec_pos hgCur_ne'
  have hqOld_pos : 0 < qOld := by
    have hgNext_ne : (A.g (k + 1)).1 ≠ 0 := by
      simpa using norm_pos_iff.mp hNextGradPos
    have hHgNext :
        (A.H k (A.g (k + 1))).ofLp =
          (A.matrix k).mulVec (A.g (k + 1)).ofLp := by
      calc
        (A.H k (A.g (k + 1))).ofLp =
            (((A.matrix k).toEuclideanLin) (A.g (k + 1))).ofLp := by
              rw [A.matrix_toEuclideanLin k]
        _ = (A.matrix k).mulVec (A.g (k + 1)).ofLp := by
              rw [Matrix.ofLp_toEuclideanLin_apply]
    simpa [qOld, dotProduct, hHgNext] using hMatrixPosDef.dotProduct_mulVec_pos hgNext_ne
  have hqNext_pos : 0 < qNext := by
    have hgNext_ne : (A.g (k + 1)).1 ≠ 0 := by
      simpa using norm_pos_iff.mp hNextGradPos
    have hHnextg :
        (A.H (k + 1) (A.g (k + 1))).ofLp =
          (A.matrix (k + 1)).mulVec (A.g (k + 1)).ofLp := by
      calc
        (A.H (k + 1) (A.g (k + 1))).ofLp =
            (((A.matrix (k + 1)).toEuclideanLin) (A.g (k + 1))).ofLp := by
              rw [A.matrix_toEuclideanLin (k + 1)]
        _ = (A.matrix (k + 1)).mulVec (A.g (k + 1)).ofLp := by
              rw [Matrix.ofLp_toEuclideanLin_apply]
    simpa [qNext, dotProduct, hHnextg] using hNextMatrixPosDef.dotProduct_mulVec_pos hgNext_ne
  have hDenom_pos : 0 < qOld + qCur := by
    linarith
  have hStep :
      qNext = (qOld * qCur) / (qOld + qCur) := by
    simpa [qNext, qOld, qCur] using
      dfpInverseQuadratic_step_eq_harmonicMean
        f D A hExactLineSearch hε h_assumption hGenerated hk hNextGradPos
  -- Repackage the harmonic-mean identity into the reciprocal form used by the source proof.
  calc
    1 / qNext = (qOld + qCur) / (qOld * qCur) := by
      rw [hStep]
      field_simp [hqOld_pos.ne', hqCur_pos.ne', hDenom_pos.ne']
    _ = 1 / qOld + 1 / qCur := by
      field_simp [hqOld_pos.ne', hqCur_pos.ne']
      ring

/-- Helper for Chapter05 Theorem 5.3.5: tracing the inverse-side DFP update produces the source
step-curvature ratio minus the metric quadratic ratio. This is the inverse-side telescoping
identity used before the Hessian-side contradiction. -/
lemma dfpInverseUpdate_trace_eq_stepRatio_sub_metricRatio
    {n : ℕ} {H : Matrix (Fin n) (Fin n) ℝ}
    (s y : EuclideanSpace ℝ (Fin n)) :
    Matrix.trace (dfpInverseUpdate H s y) =
      Matrix.trace H + ‖s‖ ^ (2 : ℕ) / dotProduct s y -
        ‖Matrix.toEuclideanLin H y‖ ^ (2 : ℕ) /
          dotProduct y (Matrix.toEuclideanLin H y) := by
  -- Freeze the two rank-one traces first so the DFP trace recurrence is a scalar identity.
  rw [dfpInverseUpdate]
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  simp [Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_vecMulVec,
    Matrix.toEuclideanLin, Matrix.toLpLin_apply, dotProduct, div_eq_mul_inv, mul_comm,
    mul_left_comm, mul_assoc]
  ring_nf

/-- Helper for Chapter05 Theorem 5.3.5: the inverse-side DFP trace recurrence is the source
one-step identity `Tr(Hₖ₊₁) = Tr(Hₖ) + ‖sₖ‖² / ⟪sₖ, yₖ⟫ - ‖Hₖ yₖ‖² / (yₖᵀ Hₖ yₖ)`. Keeping it as
an owner-level lemma lets later bounds use a stable scalar interface instead of reopening the
matrix update term-by-term. -/
lemma dfpMatrixTrace_step_eq_stepRatio_sub_metricRatio
    {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (A : DfpMethod f)
    {k : ℕ}
    (hk : A.ε < ‖A.g k‖) :
    Matrix.trace (A.matrix (k + 1)) =
      Matrix.trace (A.matrix k) +
        ‖A (k + 1) - A k‖ ^ (2 : ℕ) /
          dotProduct (A (k + 1) - A k) (A.g (k + 1) - A.g k) -
        ‖Matrix.toEuclideanLin (A.matrix k) (A.g (k + 1) - A.g k)‖ ^ (2 : ℕ) /
          dotProduct (A.g (k + 1) - A.g k)
            (Matrix.toEuclideanLin (A.matrix k) (A.g (k + 1) - A.g k)) := by
  let s : EuclideanSpace ℝ (Fin n) := A (k + 1) - A k
  let y : EuclideanSpace ℝ (Fin n) := A.g (k + 1) - A.g k
  -- Expand the DFP inverse update once so the trace only sees the two source scalar ratios.
  rw [A.matrix_update_eq hk]
  simpa [s, y] using
    (dfpInverseUpdate_trace_eq_stepRatio_sub_metricRatio (H := A.matrix k) s y)

/-- Helper for Chapter05 Theorem 5.3.5: tracing the Hessian-side DFP update produces the explicit
source scalar form in terms of the secant denominator and the current Hessian quadratic form. This
keeps the later owner-level recurrence on `A.hessian` at the stable trace-rewrite layer once the
inverse/hessian bridge is available. -/
lemma dfpDualHessianUpdate_trace_eq_explicitBase
    {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ}
    (hB : B.IsSymm) (s y : EuclideanSpace ℝ (Fin n)) :
    Matrix.trace (dfpDualHessianUpdate B s y) =
      Matrix.trace B
        - 2 * dotProduct s (Matrix.toEuclideanLin B y) / dotProduct s y
        + dotProduct s (Matrix.toEuclideanLin B s) * ‖y‖ ^ (2 : ℕ) /
            (dotProduct s y) ^ (2 : ℕ)
        + ‖y‖ ^ (2 : ℕ) / dotProduct s y := by
  -- Expand the canonical Hessian-side DFP owner once so the trace only sees rank-one terms.
  rw [dfpDualHessianUpdate_eq_expandedForm]
  have hVecMul :
      Matrix.vecMul s.ofLp B = (Matrix.toEuclideanLin B s).ofLp := by
    calc
      Matrix.vecMul s.ofLp B = B.mulVec s.ofLp := by
        simpa [hB.eq] using Matrix.vecMul_transpose B s.ofLp
      _ = (Matrix.toEuclideanLin B s).ofLp := by
        rw [Matrix.ofLp_toEuclideanLin_apply]
  have htrace_left :
      Matrix.trace (Matrix.vecMulVec y s * B) =
        dotProduct s (Matrix.toEuclideanLin B y) := by
    calc
      Matrix.trace (Matrix.vecMulVec y s * B)
          = Matrix.trace (Matrix.vecMulVec y (Matrix.vecMul s.ofLp B)) := by
              rw [Matrix.vecMulVec_mul]
      _ = dotProduct y (Matrix.toEuclideanLin B s) := by
            rw [Matrix.trace_vecMulVec, hVecMul]
      _ = dotProduct s (Matrix.toEuclideanLin B y) := by
            calc
              dotProduct y (Matrix.toEuclideanLin B s)
                  = dotProduct (Matrix.toEuclideanLin B s) y := by rw [dotProduct_comm]
              _ = dotProduct s (Matrix.toEuclideanLin B y) :=
                    dotProduct_toEuclideanLin_of_isSymm hB s y
  have htrace_right :
      Matrix.trace (B * Matrix.vecMulVec s y) =
        dotProduct s (Matrix.toEuclideanLin B y) := by
    calc
      Matrix.trace (B * Matrix.vecMulVec s y)
          = Matrix.trace (Matrix.vecMulVec (B.mulVec s.ofLp) y) := by
              rw [Matrix.mul_vecMulVec]
      _ = dotProduct (Matrix.toEuclideanLin B s) y := by
            rw [Matrix.trace_vecMulVec, Matrix.ofLp_toEuclideanLin_apply]
      _ = dotProduct s (Matrix.toEuclideanLin B y) :=
            dotProduct_toEuclideanLin_of_isSymm hB s y
  -- The two mixed trace terms agree by symmetry, so the remaining algebra is scalar.
  rw [EuclideanSpace.real_norm_sq_eq]
  simp [Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_vecMulVec,
    dotProduct, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc]
  have hDotSum :
      ∑ x, B.mulVec y.ofLp x * s.ofLp x = dotProduct s (Matrix.toEuclideanLin B y) := by
    rw [dotProduct_comm]
    rfl
  rw [htrace_left, htrace_right, hDotSum]
  ring_nf

/-- Helper for Chapter05 Theorem 5.3.5: a positive-definite DFP inverse update and the matching
dual Hessian update are exact inverses. This packages the missing owner-level inverse/Hessian
transport so later proofs can stay in the `A.hessian` spelling. -/
lemma dfpInverseUpdate_inv_eq_dfpDualHessianUpdate
    {n : ℕ} {H : Matrix (Fin n) (Fin n) ℝ}
    (hH : H.PosDef) (s y : EuclideanSpace ℝ (Fin n))
    (hcurv : 0 < dotProduct s y) :
    (dfpInverseUpdate H s y)⁻¹ = dfpDualHessianUpdate H⁻¹ s y := by
  have hHsymm : H.IsSymm := by
    simpa using hH.isHermitian
  have hDet : IsUnit H.det :=
    isUnit_iff_ne_zero.mpr (ne_of_gt hH.det_pos)
  have hMul :
      dfpInverseUpdate H s y * dfpDualHessianUpdate H⁻¹ s y =
        (1 : Matrix (Fin n) (Fin n) ℝ) := by
    apply Matrix.toEuclideanLin.injective
    ext z i
    -- Rewrite both DFP owners through the swapped BFGS formulas and then reuse the local
    -- Hessian/inverse composition bridge at the matrix-action layer.
    exact congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v i) <|
      by
        simpa [QuasiNewton.toEuclideanLin_mul_apply, dotProduct_comm,
          bfgsHessianUpdate_eq_dfpInverseUpdate_swapped_local H hHsymm y s,
          dfpDualHessianUpdate_eq_bfgsInverseUpdate] using
          bfgsHessianUpdate_comp_bfgsInverseUpdate_apply_local
            H
            H⁻¹
            y
            s
            z
            hH
            (fun u ↦ toEuclideanLin_inverse_cancel_right H hDet u)
            (by simpa [dotProduct_comm] using hcurv)
  exact Matrix.inv_eq_right_inv hMul

/-- Helper for Chapter05 Theorem 5.3.5: the next Hessian-side matrix of a generated DFP stage is
exactly the dual DFP Hessian update applied to the current Hessian-side matrix. -/
lemma dfpHessianUpdate_eq_dualHessianUpdate
    {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (A : DfpMethod f) {k : ℕ}
    (hGenerated : A.GeneratedThrough (k + 1))
    (hk : A.ε < ‖A.g k‖) :
    A.hessian (k + 1) =
      dfpDualHessianUpdate (A.hessian k) (A (k + 1) - A k) (A.g (k + 1) - A.g k) := by
  let s : EuclideanSpace ℝ (Fin n) := A (k + 1) - A k
  let y : EuclideanSpace ℝ (Fin n) := A.g (k + 1) - A.g k
  have hMatrixPosDef : (A.matrix k).PosDef := by
    simpa using dfpMethod_matrix_posDef_local A (hGenerated.of_le (Nat.le_succ k))
  have hCurv :
      0 < dotProduct s y := by
    simpa [s, y] using
      (satisfiesCurvatureCondition_iff_dotProduct_pos.mp
        (hGenerated.curvature (Nat.lt_succ_self k)))
  -- Rewrite the next Hessian owner as the inverse of the next matrix owner and use the generic
  -- DFP inverse/Hessian duality at the current stage.
  calc
    A.hessian (k + 1) = (A.matrix (k + 1))⁻¹ := by
      rfl
    _ = (dfpInverseUpdate (A.matrix k) s y)⁻¹ := by
          rw [A.matrix_update_eq hk]
    _ = dfpDualHessianUpdate ((A.matrix k)⁻¹) s y :=
          dfpInverseUpdate_inv_eq_dfpDualHessianUpdate hMatrixPosDef s y hCurv
    _ = dfpDualHessianUpdate (A.hessian k) s y := by
          rw [GeneralQuasiNewtonMethod.hessian]

/-- Helper for Chapter05 Theorem 5.3.5: a positive-definite matrix gives a strictly positive
quadratic form on every nonzero vector in the stable `Matrix.toEuclideanLin` spelling. -/
lemma dotProductToEuclideanLin_pos_of_posDef
    {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ}
    (hB : B.PosDef) {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    0 < dotProduct x (Matrix.toEuclideanLin B x) := by
  have hx' : x.1 ≠ 0 := by
    simpa using hx
  have hBx :
      (Matrix.toEuclideanLin B x).ofLp = B.mulVec x.ofLp := by
    rw [Matrix.ofLp_toEuclideanLin_apply]
  -- Rewrite once to the matrix-vector spelling handled by the positive-definite API.
  simpa [dotProduct, hBx] using hB.dotProduct_mulVec_pos hx'

/-- Helper for Chapter05 Theorem 5.3.5: the Hessian-side DFP trace satisfies the source
one-step recurrence once the next gradient is known to be nonzero. This is the owner-level
Hessian recurrence needed for the selected-stage contradiction. -/
lemma dfpHessianTraceStep_eq_sourceScalar
    {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (D : Set (EuclideanSpace ℝ (Fin n)))
    (A : DfpMethod f)
    (hExactLineSearch : A.toGeneralQuasiNewtonMethod.HasExactLineSearchOnNonnegativeRay)
    (hε : A.ε = 0)
    (h_assumption : HasQuasiNewtonGlobalConvergenceAssumptions D f A.x0)
    {k : ℕ}
    (hGenerated : A.GeneratedThrough (k + 1))
    (hk : A.ε < ‖A.g k‖)
    (hNextGradPos : 0 < ‖A.g (k + 1)‖) :
    let s := A (k + 1) - A k
    let y := A.g (k + 1) - A.g k
    let qNext :=
      dotProduct (A.g (k + 1))
        (Matrix.toEuclideanLin (A.matrix (k + 1)) (A.g (k + 1)))
    let qOld :=
      dotProduct (A.g (k + 1))
        (Matrix.toEuclideanLin (A.matrix k) (A.g (k + 1)))
    let qCur :=
      dotProduct (A.g k) (Matrix.toEuclideanLin (A.matrix k) (A.g k))
    Matrix.trace (A.hessian (k + 1)) =
      Matrix.trace (A.hessian k) + ‖y‖ ^ (2 : ℕ) / dotProduct s y +
        ‖A.g (k + 1)‖ ^ (2 : ℕ) / qNext -
        ‖A.g k‖ ^ (2 : ℕ) / qCur -
        ‖A.g (k + 1)‖ ^ (2 : ℕ) / qOld := by
  let s : EuclideanSpace ℝ (Fin n) := A (k + 1) - A k
  let y : EuclideanSpace ℝ (Fin n) := A.g (k + 1) - A.g k
  let qNext : ℝ :=
    dotProduct (A.g (k + 1))
      (Matrix.toEuclideanLin (A.matrix (k + 1)) (A.g (k + 1)))
  let qOld : ℝ :=
    dotProduct (A.g (k + 1))
      (Matrix.toEuclideanLin (A.matrix k) (A.g (k + 1)))
  let qCur : ℝ :=
    dotProduct (A.g k) (Matrix.toEuclideanLin (A.matrix k) (A.g k))
  have hMatrixPosDef : (A.matrix k).PosDef := by
    simpa using dfpMethod_matrix_posDef_local A (hGenerated.of_le (Nat.le_succ k))
  have hNextMatrixPosDef : (A.matrix (k + 1)).PosDef :=
    dfpMethod_matrix_posDef_local A hGenerated
  have hHessianPosDef : (A.hessian k).PosDef := by
    rw [GeneralQuasiNewtonMethod.hessian]
    simpa using hMatrixPosDef.inv
  have hHessianSymm : (A.hessian k).IsSymm := by
    simpa using hHessianPosDef.isHermitian
  have hgCur_ne : A.g k ≠ 0 := by
    intro hgCur
    have hlt : A.ε < 0 := by simpa [hgCur] using hk
    exact (not_lt_of_ge A.epsilon_nonneg) hlt
  have hgNext_ne : A.g (k + 1) ≠ 0 := by
    exact norm_pos_iff.mp hNextGradPos
  have hqCur_pos : 0 < qCur := by
    simpa [qCur] using dotProductToEuclideanLin_pos_of_posDef hMatrixPosDef hgCur_ne
  have hqOld_pos : 0 < qOld := by
    simpa [qOld] using dotProductToEuclideanLin_pos_of_posDef hMatrixPosDef hgNext_ne
  have hqNext_pos : 0 < qNext := by
    simpa [qNext] using dotProductToEuclideanLin_pos_of_posDef hNextMatrixPosDef hgNext_ne
  have hAlphaPos : 0 < A.α k := (A.stepSpec hk).2.1
  have hTraceBase :
      Matrix.trace (A.hessian (k + 1)) =
        Matrix.trace (A.hessian k)
          - 2 * dotProduct s (Matrix.toEuclideanLin (A.hessian k) y) / dotProduct s y
          + dotProduct s (Matrix.toEuclideanLin (A.hessian k) s) * ‖y‖ ^ (2 : ℕ) /
              (dotProduct s y) ^ (2 : ℕ)
          + ‖y‖ ^ (2 : ℕ) / dotProduct s y := by
    -- Rewrite the next Hessian owner through the dual DFP update before doing scalar algebra.
    rw [dfpHessianUpdate_eq_dualHessianUpdate A hGenerated hk]
    simpa [s, y] using dfpDualHessianUpdate_trace_eq_explicitBase hHessianSymm s y
  have hStepApply :
      Matrix.toEuclideanLin (A.hessian k) s = -(A.α k) • A.g k := by
    -- Freeze the Hessian action on the realized step once so every later dot product is scalar.
    simpa [s] using dfpHessian_apply_step_eq_negAlphaGradient A hGenerated hk
  have hOrth : dotProduct (A.g (k + 1)) s = 0 := by
    simpa [s] using
      dfpExactLineSearch_stepOrthogonal f D A hExactLineSearch hε h_assumption hk
  have hsTy_aux : dotProduct s y = -dotProduct s (A.g k) := by
    -- Exact line search kills the `g_{k+1}` term in `sᵀ (g_{k+1} - g_k)`.
    dsimp [y]
    calc
      dotProduct s (A.g (k + 1) - A.g k)
          = dotProduct s (A.g (k + 1)) - dotProduct s (A.g k) := by
              simp [dotProduct_sub]
      _ = -dotProduct s (A.g k) := by
            rw [dotProduct_comm, hOrth]
            ring
  have hsDotg : dotProduct s (A.g k) = -(A.α k) * qCur := by
    -- The realized step is `-α_k H_k g_k`, so pairing it with `g_k` recovers `qCur`.
    dsimp [s]
    calc
      dotProduct (A (k + 1) - A k) (A.g k)
          = dotProduct (-(A.α k) • Matrix.toEuclideanLin (A.matrix k) (A.g k)) (A.g k) := by
              rw [dfpRealizedStep_eq_negAlphaMatrixGradient A hk]
      _ = -(A.α k) * qCur := by
            simp [qCur, dotProduct_smul, smul_eq_mul, dotProduct_comm]
  have hsTy : dotProduct s y = A.α k * qCur := by
    linarith
  have hsHy :
      dotProduct s (Matrix.toEuclideanLin (A.hessian k) y) =
        -(A.α k) * dotProduct (A.g k) y := by
    -- Move the symmetric Hessian action to `s` and then reuse the frozen step image.
    calc
      dotProduct s (Matrix.toEuclideanLin (A.hessian k) y)
          = dotProduct (Matrix.toEuclideanLin (A.hessian k) s) y := by
              rw [← dotProduct_toEuclideanLin_of_isSymm hHessianSymm s y]
      _ = dotProduct (-(A.α k) • A.g k) y := by
            rw [hStepApply]
      _ = -(A.α k) * dotProduct (A.g k) y := by
            simp [dotProduct_smul, smul_eq_mul]
  have hsHs :
      dotProduct s (Matrix.toEuclideanLin (A.hessian k) s) = A.α k * dotProduct s y := by
    -- The same step image turns `sᵀ H_k s` into `α_k (sᵀ y)`.
    calc
      dotProduct s (Matrix.toEuclideanLin (A.hessian k) s)
          = dotProduct (Matrix.toEuclideanLin (A.hessian k) s) s := by
              rw [dotProduct_comm]
      _ = dotProduct (-(A.α k) • A.g k) s := by
            rw [hStepApply]
      _ = -(A.α k) * dotProduct (A.g k) s := by
            simp [dotProduct_smul, smul_eq_mul]
      _ = -(A.α k) * dotProduct s (A.g k) := by
            rw [dotProduct_comm]
      _ = A.α k * dotProduct s y := by
            rw [hsTy_aux]
            ring
  have hNormDiff' :
      ‖A.g (k + 1)‖ ^ (2 : ℕ) - ‖A.g k‖ ^ (2 : ℕ) =
        2 * dotProduct (A.g k) y + ‖y‖ ^ (2 : ℕ) := by
    have hgNext : A.g (k + 1) = A.g k + y := by
      dsimp [y]
      abel
    -- Expanding `‖g_k + y_k‖²` produces the source numerator `2 g_kᵀ y_k + ‖y_k‖²`.
    have hNormAdd :
        ‖A.g k + y‖ ^ (2 : ℕ) =
          ‖A.g k‖ ^ (2 : ℕ) + 2 * dotProduct (A.g k) y + ‖y‖ ^ (2 : ℕ) := by
      simpa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] using
        norm_add_sq_real (A.g k) y
    rw [hgNext, hNormAdd]
    ring
  have hNormDiff :
      2 * dotProduct (A.g k) y + ‖y‖ ^ (2 : ℕ) =
        ‖A.g (k + 1)‖ ^ (2 : ℕ) - ‖A.g k‖ ^ (2 : ℕ) := by
    linarith
  have hRecip :
      1 / qNext = 1 / qOld + 1 / qCur := by
    -- The already-proved reciprocal quadratic update is exactly the `qNext/qOld/qCur` bridge.
    simpa [qNext, qOld, qCur] using
      dfpInverseQuadraticReciprocal_step
        f D A hExactLineSearch hε h_assumption hGenerated hk hNextGradPos
  have hQNextSplit :
      ‖A.g (k + 1)‖ ^ (2 : ℕ) / qNext =
        ‖A.g (k + 1)‖ ^ (2 : ℕ) / qOld + ‖A.g (k + 1)‖ ^ (2 : ℕ) / qCur := by
    -- Multiply the reciprocal identity by `‖g_{k+1}‖²` once instead of reopening denominators.
    have hMulRecip :
        ‖A.g (k + 1)‖ ^ (2 : ℕ) * (1 / qNext) =
          ‖A.g (k + 1)‖ ^ (2 : ℕ) * (1 / qOld + 1 / qCur) := by
      exact congrArg (fun t : ℝ ↦ ‖A.g (k + 1)‖ ^ (2 : ℕ) * t) hRecip
    simpa [div_eq_mul_inv, mul_add, mul_comm, mul_left_comm, mul_assoc] using hMulRecip
  have hQCurRewrite :
      ‖A.g (k + 1)‖ ^ (2 : ℕ) / qCur =
        ‖A.g (k + 1)‖ ^ (2 : ℕ) / qNext - ‖A.g (k + 1)‖ ^ (2 : ℕ) / qOld := by
    linarith
  have hMiddle :
      - 2 * dotProduct s (Matrix.toEuclideanLin (A.hessian k) y) / dotProduct s y +
          dotProduct s (Matrix.toEuclideanLin (A.hessian k) s) * ‖y‖ ^ (2 : ℕ) /
            (dotProduct s y) ^ (2 : ℕ) =
        (‖A.g (k + 1)‖ ^ (2 : ℕ) - ‖A.g k‖ ^ (2 : ℕ)) / qCur := by
    -- After the step/orthogonality rewrites, the middle trace terms are one scalar fraction.
    rw [hsHy, hsHs, hsTy]
    field_simp [hAlphaPos.ne', hqCur_pos.ne']
    simpa [two_mul, mul_comm, mul_left_comm, mul_assoc] using hNormDiff
  have hFinal :
      Matrix.trace (A.hessian (k + 1)) =
        Matrix.trace (A.hessian k) + ‖y‖ ^ (2 : ℕ) / dotProduct s y +
          ‖A.g (k + 1)‖ ^ (2 : ℕ) / qNext -
          ‖A.g k‖ ^ (2 : ℕ) / qCur -
          ‖A.g (k + 1)‖ ^ (2 : ℕ) / qOld := by
    -- Assemble the normalized one-step trace identity and substitute the reciprocal rewrite.
    calc
      Matrix.trace (A.hessian (k + 1))
          = Matrix.trace (A.hessian k) -
              2 * dotProduct s (Matrix.toEuclideanLin (A.hessian k) y) / dotProduct s y +
              dotProduct s (Matrix.toEuclideanLin (A.hessian k) s) * ‖y‖ ^ (2 : ℕ) /
                (dotProduct s y) ^ (2 : ℕ) +
              ‖y‖ ^ (2 : ℕ) / dotProduct s y := hTraceBase
      _ = Matrix.trace (A.hessian k) +
            (- 2 * dotProduct s (Matrix.toEuclideanLin (A.hessian k) y) / dotProduct s y +
              dotProduct s (Matrix.toEuclideanLin (A.hessian k) s) * ‖y‖ ^ (2 : ℕ) /
                (dotProduct s y) ^ (2 : ℕ)) +
            ‖y‖ ^ (2 : ℕ) / dotProduct s y := by
              ring
      _ = Matrix.trace (A.hessian k) +
            (‖A.g (k + 1)‖ ^ (2 : ℕ) - ‖A.g k‖ ^ (2 : ℕ)) / qCur +
            ‖y‖ ^ (2 : ℕ) / dotProduct s y := by
              rw [hMiddle]
      _ = Matrix.trace (A.hessian k) + ‖y‖ ^ (2 : ℕ) / dotProduct s y +
            ‖A.g (k + 1)‖ ^ (2 : ℕ) / qCur -
            ‖A.g k‖ ^ (2 : ℕ) / qCur := by
              ring
      _ = Matrix.trace (A.hessian k) + ‖y‖ ^ (2 : ℕ) / dotProduct s y +
            ‖A.g (k + 1)‖ ^ (2 : ℕ) / qNext -
            ‖A.g k‖ ^ (2 : ℕ) / qCur -
            ‖A.g (k + 1)‖ ^ (2 : ℕ) / qOld := by
              rw [hQCurRewrite]
              ring
  simpa [s, y, qNext, qOld, qCur] using hFinal

/-- Helper for Chapter05 Theorem 5.3.5: a positive-definite matrix satisfies the weighted
Cauchy-Schwarz inequality on the Euclidean `dotProduct` surface. -/
lemma posDefMatrixCauchySchwarzEuclidean
    {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (hB : B.PosDef)
    (x y : EuclideanSpace ℝ (Fin n)) :
    |dotProduct x (Matrix.toEuclideanLin B y)| ≤
      Real.sqrt (dotProduct x (Matrix.toEuclideanLin B x)) *
        Real.sqrt (dotProduct y (Matrix.toEuclideanLin B y)) := by
  have hsymmBilin : B.toBilin'.IsSymm := by
    rw [Matrix.isSymm_toBilin'_iff_isSymm]
    simpa using hB.isHermitian
  have hsq := B.toBilin'.apply_sq_le_of_symm
      (fun z ↦ by
        -- Positive definiteness turns the bilinear form into a nonnegative quadratic form.
        simpa [Matrix.toBilin'_apply', Matrix.toQuadraticForm', Matrix.toLinearMap₂'_apply'] using
          hB.toQuadraticForm'.nonneg z)
      (show LinearMap.IsSymm B.toBilin' from ⟨hsymmBilin.eq⟩)
      x y
  have hxx : 0 ≤ dotProduct x (Matrix.toEuclideanLin B x) := by
    -- The first diagonal quadratic term is nonnegative under positive definiteness.
    simpa [Matrix.toQuadraticForm', Matrix.toLinearMap₂'_apply'] using hB.toQuadraticForm'.nonneg x
  have hyy : 0 ≤ dotProduct y (Matrix.toEuclideanLin B y) := by
    -- The second diagonal quadratic term is handled in the same metric.
    simpa [Matrix.toQuadraticForm', Matrix.toLinearMap₂'_apply'] using hB.toQuadraticForm'.nonneg y
  have habs_sq :
      |dotProduct x (Matrix.toEuclideanLin B y)| ^ (2 : ℕ) ≤
        dotProduct x (Matrix.toEuclideanLin B x) *
          dotProduct y (Matrix.toEuclideanLin B y) := by
    -- Convert the bilinear-form Cauchy-Schwarz inequality back to matrix dot products.
    simpa [Matrix.toBilin'_apply', sq_abs] using hsq
  have hsqrt :
      (Real.sqrt (dotProduct x (Matrix.toEuclideanLin B x)) *
          Real.sqrt (dotProduct y (Matrix.toEuclideanLin B y))) ^ (2 : ℕ) =
        dotProduct x (Matrix.toEuclideanLin B x) *
          dotProduct y (Matrix.toEuclideanLin B y) := by
    -- Squaring the right-hand side removes the square roots because both quadratic terms are
    -- already nonnegative.
    calc
      (Real.sqrt (dotProduct x (Matrix.toEuclideanLin B x)) *
          Real.sqrt (dotProduct y (Matrix.toEuclideanLin B y))) ^ (2 : ℕ) =
          (Real.sqrt (dotProduct x (Matrix.toEuclideanLin B x))) ^ (2 : ℕ) *
            (Real.sqrt (dotProduct y (Matrix.toEuclideanLin B y))) ^ (2 : ℕ) := by
              ring
      _ = dotProduct x (Matrix.toEuclideanLin B x) *
            dotProduct y (Matrix.toEuclideanLin B y) := by
              rw [Real.sq_sqrt hxx, Real.sq_sqrt hyy]
  exact le_of_sq_le_sq (hsqrt.symm ▸ habs_sq) (by positivity)

/-- Helper for Chapter05 Theorem 5.3.5: the finite positive-definite spectral range attains a
greatest eigenvalue as soon as `Fin n` is nonempty. -/
lemma posDefGreatestEigenvalueExistsEuclidean
    {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (hB : B.PosDef)
    (hNonempty : Nonempty (Fin n)) :
    ∃ lambdaMax, IsGreatest (Set.range (posDefEigenvalues B hB)) lambdaMax := by
  classical
  let s : Set ℝ := Set.range (posDefEigenvalues B hB)
  have hFinite : s.Finite := by
    -- The positive-definite eigenvalue family is indexed by a finite type.
    simpa [s] using (Set.finite_range (posDefEigenvalues B hB))
  have hRangeNonempty : s.Nonempty := by
    let i0 : Fin n := Classical.choice hNonempty
    exact ⟨posDefEigenvalues B hB i0, ⟨i0, rfl⟩⟩
  -- Compactness upgrades the finite spectral range to an actual top eigenvalue.
  obtain ⟨lambdaMax, hMax⟩ := hFinite.isCompact.exists_isGreatest hRangeNonempty
  exact ⟨lambdaMax, by simpa [s] using hMax⟩

/-- Helper for Chapter05 Theorem 5.3.5: the quadratic form of a positive-definite matrix is
bounded above by its trace times the Euclidean norm square. -/
lemma quadraticForm_le_trace_mul_normSq_of_posDefEuclidean
    {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (hB : B.PosDef)
    (x : EuclideanSpace ℝ (Fin n)) :
    dotProduct x (Matrix.toEuclideanLin B x) ≤ Matrix.trace B * ‖x‖ ^ (2 : ℕ) := by
  by_cases hx : x = 0
  · -- The zero vector gives the trivial quadratic-form bound.
    simp [hx]
  · have hNonempty : Nonempty (Fin n) := by
      by_contra hEmpty
      apply hx
      ext i
      exact (hEmpty ⟨i⟩).elim
    rcases posDefGreatestEigenvalueExistsEuclidean B hB hNonempty with ⟨lambdaMax, hLambdaMax⟩
    have hRay :=
      euclideanRayleighQuotient_le_greatestPosDefEigenvalue B hB lambdaMax hLambdaMax x hx
    have hxnorm_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hQuad :
        dotProduct x (Matrix.toEuclideanLin B x) ≤ lambdaMax * ‖x‖ ^ (2 : ℕ) := by
      -- Clear the positive Rayleigh denominator to isolate the top-eigenvalue budget.
      exact (div_le_iff₀ (pow_pos hxnorm_pos 2)).mp hRay
    have hTrace : lambdaMax ≤ Matrix.trace B := by
      rcases hLambdaMax.1 with ⟨i, hi⟩
      calc
        lambdaMax = posDefEigenvalues B hB i := hi.symm
        _ ≤ ∑ j : Fin n, posDefEigenvalues B hB j := by
              have hNonneg : ∀ j : Fin n, 0 ≤ posDefEigenvalues B hB j := by
                intro j
                exact (hB.eigenvalues_pos j).le
              -- The trace is the sum of nonnegative eigenvalues, so it dominates any one term.
              simpa using Finset.single_le_sum (fun j _ ↦ hNonneg j) (Finset.mem_univ i)
        _ = Matrix.trace B := by
              rw [hB.isHermitian.trace_eq_sum_eigenvalues]
              simp [posDefEigenvalues_def]
    calc
      dotProduct x (Matrix.toEuclideanLin B x) ≤ lambdaMax * ‖x‖ ^ (2 : ℕ) := hQuad
      _ ≤ Matrix.trace B * ‖x‖ ^ (2 : ℕ) := by
        gcongr

/-- Helper for Chapter05 Theorem 5.3.5: positive definiteness upgrades the trace bound and the
weighted Cauchy-Schwarz inequality to the source comparison `‖x‖² ≤ Tr(B) * xᵀ B⁻¹ x`. -/
lemma normSq_le_trace_mul_inverseQuadratic_of_posDef
    {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (hB : B.PosDef)
    (x : EuclideanSpace ℝ (Fin n)) :
    ‖x‖ ^ (2 : ℕ) ≤
      Matrix.trace B * dotProduct x (Matrix.toEuclideanLin B⁻¹ x) := by
  by_cases hx : x = 0
  · -- The zero vector makes the source comparison trivial.
    simp [hx]
  · let y : EuclideanSpace ℝ (Fin n) := Matrix.toEuclideanLin B⁻¹ x
    have hDet : IsUnit B.det := isUnit_iff_ne_zero.mpr (ne_of_gt hB.det_pos)
    have hBy : Matrix.toEuclideanLin B y = x := by
      -- Collapse the inverse pair once so the weighted Cauchy step sees the original vector.
      simpa [y] using toEuclideanLin_inverse_cancel_right B hDet x
    have hNormSq :
        ‖x‖ ^ (2 : ℕ) = dotProduct x x := by
      calc
        ‖x‖ ^ (2 : ℕ) = ∑ i, x.ofLp i ^ 2 := by
          simpa using EuclideanSpace.real_norm_sq_eq x
        _ = ∑ i, x.ofLp i * x.ofLp i := by
              simp [pow_two]
        _ = dotProduct x x := by
              rfl
    have hQuadraticNonneg :
        0 ≤ dotProduct x (Matrix.toEuclideanLin B x) := by
      exact hB.posSemidef.dotProduct_mulVec_nonneg x
    have hInverseQuadraticNonneg :
        0 ≤ dotProduct x (Matrix.toEuclideanLin B⁻¹ x) := by
      have hInvPos : B⁻¹.PosDef := hB.inv
      simpa [y, dotProduct_comm] using hInvPos.posSemidef.dotProduct_mulVec_nonneg x
    have hWeighted :
        (‖x‖ ^ (2 : ℕ)) ^ (2 : ℕ) ≤
          dotProduct x (Matrix.toEuclideanLin B x) *
            dotProduct x (Matrix.toEuclideanLin B⁻¹ x) := by
      have hCauchy :=
        posDefMatrixCauchySchwarzEuclidean B hB x y
      have hyy : 0 ≤ dotProduct y (Matrix.toEuclideanLin B y) := by
        exact hB.posSemidef.dotProduct_mulVec_nonneg y
      have hsqrt :
          (Real.sqrt (dotProduct x (Matrix.toEuclideanLin B x)) *
              Real.sqrt (dotProduct y (Matrix.toEuclideanLin B y))) ^ (2 : ℕ) =
            dotProduct x (Matrix.toEuclideanLin B x) *
              dotProduct y (Matrix.toEuclideanLin B y) := by
        -- Squaring the right-hand side removes the square roots on the positive-definite metric.
        calc
          (Real.sqrt (dotProduct x (Matrix.toEuclideanLin B x)) *
              Real.sqrt (dotProduct y (Matrix.toEuclideanLin B y))) ^ (2 : ℕ) =
              (Real.sqrt (dotProduct x (Matrix.toEuclideanLin B x))) ^ (2 : ℕ) *
                (Real.sqrt (dotProduct y (Matrix.toEuclideanLin B y))) ^ (2 : ℕ) := by
                  ring
          _ = dotProduct x (Matrix.toEuclideanLin B x) *
                dotProduct y (Matrix.toEuclideanLin B y) := by
                  rw [Real.sq_sqrt hQuadraticNonneg, Real.sq_sqrt hyy]
      have hAbsSq :
          |dotProduct x (Matrix.toEuclideanLin B y)| ^ (2 : ℕ) ≤
            dotProduct x (Matrix.toEuclideanLin B x) *
              dotProduct y (Matrix.toEuclideanLin B y) := by
        have hRightNonneg :
            0 ≤
              Real.sqrt (dotProduct x (Matrix.toEuclideanLin B x)) *
                Real.sqrt (dotProduct y (Matrix.toEuclideanLin B y)) := by
          positivity
        have hSq :
            |dotProduct x (Matrix.toEuclideanLin B y)| ^ (2 : ℕ) ≤
              (Real.sqrt (dotProduct x (Matrix.toEuclideanLin B x)) *
                  Real.sqrt (dotProduct y (Matrix.toEuclideanLin B y))) ^ (2 : ℕ) := by
          nlinarith [hCauchy, abs_nonneg (dotProduct x (Matrix.toEuclideanLin B y)), hRightNonneg]
        calc
          |dotProduct x (Matrix.toEuclideanLin B y)| ^ (2 : ℕ) ≤
              (Real.sqrt (dotProduct x (Matrix.toEuclideanLin B x)) *
                  Real.sqrt (dotProduct y (Matrix.toEuclideanLin B y))) ^ (2 : ℕ) := hSq
          _ = dotProduct x (Matrix.toEuclideanLin B x) *
                dotProduct y (Matrix.toEuclideanLin B y) := hsqrt
      -- Rewrite the weighted pairing through the inverse cancellation to expose `‖x‖⁴`.
      simpa [hBy, y, hNormSq, abs_of_nonneg (by simpa [hNormSq] using sq_nonneg ‖x‖),
        dotProduct_comm] using hAbsSq
    have hTraceUpper :
        dotProduct x (Matrix.toEuclideanLin B x) ≤ Matrix.trace B * ‖x‖ ^ (2 : ℕ) :=
      quadraticForm_le_trace_mul_normSq_of_posDefEuclidean B hB x
    have hCombined :
        (‖x‖ ^ (2 : ℕ)) ^ (2 : ℕ) ≤
          Matrix.trace B * ‖x‖ ^ (2 : ℕ) *
            dotProduct x (Matrix.toEuclideanLin B⁻¹ x) := by
      calc
        (‖x‖ ^ (2 : ℕ)) ^ (2 : ℕ) ≤
            dotProduct x (Matrix.toEuclideanLin B x) *
              dotProduct x (Matrix.toEuclideanLin B⁻¹ x) := hWeighted
        _ ≤ (Matrix.trace B * ‖x‖ ^ (2 : ℕ)) *
              dotProduct x (Matrix.toEuclideanLin B⁻¹ x) := by
              have hMul :=
                mul_le_mul_of_nonneg_right hTraceUpper hInverseQuadraticNonneg
              simpa [mul_assoc, mul_left_comm, mul_comm] using hMul
    have hNormSqPos : 0 < ‖x‖ ^ (2 : ℕ) := by
      have hNormPos : 0 < ‖x‖ := norm_pos_iff.mpr hx
      positivity
    nlinarith

/-- Helper for Chapter05 Theorem 5.3.5: a positive-definite matrix gives a strictly positive
quadratic form on every nonzero vector in the stable `Matrix.toEuclideanLin` spelling. -/
lemma dotProduct_toEuclideanLin_pos_of_posDef
    {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ}
    (hB : B.PosDef) {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    0 < dotProduct x (Matrix.toEuclideanLin B x) := by
  have hx' : x.1 ≠ 0 := by
    simpa using hx
  have hBx :
      (Matrix.toEuclideanLin B x).ofLp = B.mulVec x.ofLp := by
    rw [Matrix.ofLp_toEuclideanLin_apply]
  -- Rewrite once to the matrix-vector spelling handled by the positive-definite API.
  simpa [dotProduct, hBx] using hB.dotProduct_mulVec_pos hx'

/-- Helper for Chapter05 Theorem 5.3.5: the trace of a positive-definite matrix is nonnegative.
This lets the inverse-side prefix telescope discard the terminal trace term safely. -/
lemma matrix_trace_nonneg_of_posDef
    {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.PosDef) :
    0 ≤ Matrix.trace B := by
  -- Rewrite the trace as the finite sum of positive eigenvalues.
  rw [hB.isHermitian.trace_eq_sum_eigenvalues]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  simpa [posDefEigenvalues_def] using (hB.eigenvalues_pos i).le

/-- Helper for Chapter05 Theorem 5.3.5: if a subsequence keeps `‖g_{t i}‖` above `δ` and the
adjacent secant norms along that subsequence tend to `0`, then the next gradients stay above
`δ / 2` eventually. This is the source lower bound needed to make the Hessian-side quadratic
denominators stay nonzero along the contradiction subsequence. -/
lemma dfpNextGradient_norm_eventually_ge_half
    {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (D : Set (EuclideanSpace ℝ (Fin n)))
    (A : DfpMethod f)
    (hExactLineSearch : A.toGeneralQuasiNewtonMethod.HasExactLineSearchOnNonnegativeRay)
    (hε : A.ε = 0)
    (h_assumption : HasQuasiNewtonGlobalConvergenceAssumptions D f A.x0)
    {δ : ℝ} (hδ : 0 < δ) {t : ℕ → ℕ}
    (htLarge : ∀ i : ℕ, δ ≤ ‖A.g (t i)‖)
    (hSecantAlongT :
      Tendsto ((fun k ↦ ‖A.g (k + 1) - A.g k‖) ∘ t) atTop (nhds 0)) :
    ∀ᶠ i in atTop, δ / 2 ≤ ‖A.g (t i + 1)‖ := by
  have hSmall :
      ∀ᶠ i in atTop, ‖A.g (t i + 1) - A.g (t i)‖ < δ / 2 := by
    -- Push the secant-norm limit into the explicit `δ / 2` neighborhood of `0`.
    exact hSecantAlongT.eventually (Iio_mem_nhds (by positivity : (0 : ℝ) < δ / 2))
  filter_upwards [hSmall] with i hi
  have hTriangle :
      ‖A.g (t i)‖ ≤ ‖A.g (t i + 1)‖ + ‖A.g (t i + 1) - A.g (t i)‖ := by
    -- Rewrite `g_{t i}` as the difference of the next gradient and the secant increment.
    calc
      ‖A.g (t i)‖ = ‖A.g (t i + 1) - (A.g (t i + 1) - A.g (t i))‖ := by
          congr 1
          abel
      _ ≤ ‖A.g (t i + 1)‖ + ‖A.g (t i + 1) - A.g (t i)‖ := norm_sub_le _ _
  have hLower :
      δ ≤ ‖A.g (t i + 1)‖ + ‖A.g (t i + 1) - A.g (t i)‖ :=
    le_trans (htLarge i) hTriangle
  linarith

/-- Helper for Chapter05 Theorem 5.3.5: the lower Hessian bound gives the source one-step bound
`‖s_k‖² / ⟪s_k, y_k⟫ ≤ 1 / m` along every generated DFP stage. -/
lemma dfpStepNormSq_div_secantCurvature_le_invLower
    {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (D : Set (EuclideanSpace ℝ (Fin n)))
    (A : DfpMethod f)
    (hExactLineSearch : A.toGeneralQuasiNewtonMethod.HasExactLineSearchOnNonnegativeRay)
    (hε : A.ε = 0)
    (h_assumption : HasQuasiNewtonGlobalConvergenceAssumptions D f A.x0)
    {m : ℝ} (hm : 0 < m)
    {k : ℕ}
    (hGenerated : A.GeneratedThrough (k + 1))
    (hLower : HasLowerLevelHessianLowerBound D f A.x0 m) :
    ‖A (k + 1) - A k‖ ^ (2 : ℕ) /
        dotProduct (A (k + 1) - A k) (A.g (k + 1) - A.g k) ≤
      1 / m := by
  let s : EuclideanSpace ℝ (Fin n) := A (k + 1) - A k
  let y : EuclideanSpace ℝ (Fin n) := A.g (k + 1) - A.g k
  have hk : A.ε < ‖A.g k‖ :=
    hGenerated.notStopped (Nat.lt_succ_self k)
  have hxk : A k ∈ quasiNewtonLevelSet f A.x0 :=
    A.x_mem_levelSet hExactLineSearch hε k
  have hxk1 : A k + s ∈ quasiNewtonLevelSet f A.x0 := by
    dsimp [s]
    simpa using A.x_mem_levelSet hExactLineSearch hε (k + 1)
  have hy : y = gradient f (A k + s) - gradient f (A k) := by
    dsimp [s, y]
    simpa [A.toGeneralQuasiNewtonMethod.gradient_eq]
  have hstep_curv :
      m * ‖s‖ ^ (2 : ℕ) ≤ dotProduct s y := by
    -- The source lower-Hessian bound gives the secant-curvature lower estimate at this stage.
    exact
      secantCurvature_lowerBound_of_lowerLevelHessianLowerBound
        f A.x0 (A k) s y h_assumption hLower hxk hxk1 hy
  have hcurv_pos : 0 < dotProduct s y := by
    exact satisfiesCurvatureCondition_iff_dotProduct_pos.mp <|
      hGenerated.curvature (Nat.lt_succ_self k)
  -- Clear the positive secant denominator once; the resulting inequality is exactly the source
  -- lower-Hessian curvature estimate.
  apply (div_le_iff₀ hcurv_pos).2
  have hm_ne : m ≠ 0 := hm.ne'
  field_simp [hm_ne]
  nlinarith [hstep_curv]

/-- Helper for Chapter05 Theorem 5.3.5: along any generated DFP stage, the inverse-side trace
can increase by at most `1 / m`, where `m` is the lower Hessian constant on the Chapter 5 level
set. This is the source one-step trace budget behind `(5.3.20)`. -/
lemma dfpMatrixTrace_step_le_add_invLower
    {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (D : Set (EuclideanSpace ℝ (Fin n)))
    (A : DfpMethod f)
    (hExactLineSearch : A.toGeneralQuasiNewtonMethod.HasExactLineSearchOnNonnegativeRay)
    (hε : A.ε = 0)
    (h_assumption : HasQuasiNewtonGlobalConvergenceAssumptions D f A.x0)
    {m : ℝ} (hm : 0 < m)
    {k : ℕ}
    (hGenerated : A.GeneratedThrough (k + 1))
    (hLower : HasLowerLevelHessianLowerBound D f A.x0 m) :
    Matrix.trace (A.matrix (k + 1)) ≤ Matrix.trace (A.matrix k) + 1 / m := by
  let s : EuclideanSpace ℝ (Fin n) := A (k + 1) - A k
  let y : EuclideanSpace ℝ (Fin n) := A.g (k + 1) - A.g k
  have hk : A.ε < ‖A.g k‖ := hGenerated.notStopped (Nat.lt_succ_self k)
  have hMatrixPosDef : (A.matrix k).PosDef :=
    dfpMethod_matrix_posDef_local A (hGenerated.of_le (Nat.le_succ k))
  have hs_ne : s ≠ 0 := by
    dsimp [s]
    exact A.step_ne_zero hk
  have hstep_curv :
      m * ‖s‖ ^ (2 : ℕ) ≤ dotProduct s y := by
    have hxk : A k ∈ quasiNewtonLevelSet f A.x0 :=
      A.x_mem_levelSet hExactLineSearch hε k
    have hxk1 : A k + s ∈ quasiNewtonLevelSet f A.x0 := by
      dsimp [s]
      simpa using A.x_mem_levelSet hExactLineSearch hε (k + 1)
    have hy : y = gradient f (A k + s) - gradient f (A k) := by
      dsimp [s, y]
      simpa [A.toGeneralQuasiNewtonMethod.gradient_eq]
    exact
      secantCurvature_lowerBound_of_lowerLevelHessianLowerBound
        f A.x0 (A k) s y h_assumption hLower hxk hxk1 hy
  have hcurv_pos : 0 < dotProduct s y := by
    exact satisfiesCurvatureCondition_iff_dotProduct_pos.mp <|
      hGenerated.curvature (Nat.lt_succ_self k)
  have hstep_ratio :
      ‖s‖ ^ (2 : ℕ) / dotProduct s y ≤ 1 / m := by
    -- Route correction: reuse the dedicated source step-ratio lemma instead of reproving the
    -- reciprocal inequality inside the trace step.
    simpa [s, y] using
      dfpStepNormSq_div_secantCurvature_le_invLower
        f D A hExactLineSearch hε h_assumption hm hGenerated hLower
  have hmetric_pos :
      0 < dotProduct y (Matrix.toEuclideanLin (A.matrix k) y) := by
    have hy_ne : y ≠ 0 := by
      dsimp [y]
      exact A.secant_ne_zero hk
    have hy_ne' : y.1 ≠ 0 := by
      simpa using hy_ne
    have hHy :
        (A.H k y).ofLp = (A.matrix k).mulVec y.ofLp := by
      calc
        (A.H k y).ofLp = (((A.matrix k).toEuclideanLin) y).ofLp := by
          rw [A.matrix_toEuclideanLin k]
        _ = (A.matrix k).mulVec y.ofLp := by
          rw [Matrix.ofLp_toEuclideanLin_apply]
    simpa [dotProduct, hHy] using hMatrixPosDef.dotProduct_mulVec_pos hy_ne'
  have hmetric_nonneg :
      0 ≤
        ‖Matrix.toEuclideanLin (A.matrix k) y‖ ^ (2 : ℕ) /
          dotProduct y (Matrix.toEuclideanLin (A.matrix k) y) := by
    exact div_nonneg (sq_nonneg _) hmetric_pos.le
  have htrace_step :
      Matrix.trace (A.matrix (k + 1)) =
        Matrix.trace (A.matrix k) + ‖s‖ ^ (2 : ℕ) / dotProduct s y -
          ‖Matrix.toEuclideanLin (A.matrix k) y‖ ^ (2 : ℕ) /
            dotProduct y (Matrix.toEuclideanLin (A.matrix k) y) := by
    -- Reuse the owner-level one-step trace identity in the local `s`/`y` spelling.
    simpa [s, y] using dfpMatrixTrace_step_eq_stepRatio_sub_metricRatio A hk
  calc
    Matrix.trace (A.matrix (k + 1))
        ≤ Matrix.trace (A.matrix k) + ‖s‖ ^ (2 : ℕ) / dotProduct s y := by
          rw [htrace_step]
          linarith
    _ ≤ Matrix.trace (A.matrix k) + 1 / m := by
          linarith

/-- Helper for Chapter05 Theorem 5.3.5: along any generated DFP prefix, the inverse-side trace
is controlled by the initial trace plus the affine budget `k / m`. -/
lemma dfpMatrixTrace_le_initial_add_invLower
    {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (D : Set (EuclideanSpace ℝ (Fin n)))
    (A : DfpMethod f)
    (hExactLineSearch : A.toGeneralQuasiNewtonMethod.HasExactLineSearchOnNonnegativeRay)
    (hε : A.ε = 0)
    (h_assumption : HasQuasiNewtonGlobalConvergenceAssumptions D f A.x0)
    {m : ℝ} (hm : 0 < m)
    (hLower : HasLowerLevelHessianLowerBound D f A.x0 m) :
    ∀ {k : ℕ}, A.GeneratedThrough k → Matrix.trace (A.matrix k) ≤ Matrix.trace (A.matrix 0) + k / m := by
  intro k hGenerated
  induction k with
  | zero =>
      -- The empty prefix contributes no affine budget, so the trace bound is tautological.
      simpa using le_rfl
  | succ k ih =>
      have hPrefix : A.GeneratedThrough k :=
        hGenerated.of_le (Nat.le_succ k)
      have hPrev :
          Matrix.trace (A.matrix k) ≤ Matrix.trace (A.matrix 0) + k / m :=
        ih hPrefix
      have hStep :
          Matrix.trace (A.matrix (k + 1)) ≤ Matrix.trace (A.matrix k) + 1 / m := by
        exact
          dfpMatrixTrace_step_le_add_invLower
            f D A hExactLineSearch hε h_assumption hm hGenerated hLower
      have hAffine :
          ((k + 1 : ℕ) : ℝ) / m = (k : ℕ) / m + 1 / m := by
        field_simp [hm.ne']
        norm_num
      -- Combine the previous-prefix bound with the one-step increment and normalize the cast once.
      calc
        Matrix.trace (A.matrix (k + 1))
            ≤ Matrix.trace (A.matrix k) + 1 / m := hStep
        _ ≤ Matrix.trace (A.matrix 0) + (k : ℕ) / m + 1 / m := by
              linarith
        _ = Matrix.trace (A.matrix 0) + (k + 1 : ℕ) / m := by
              rw [hAffine]
              ring

/-- Helper for Chapter05 Theorem 5.3.5: each one-step inverse-side metric ratio is bounded by the
current trace plus the affine `1 / m` budget minus the next trace. This is the sum-friendly
rearrangement of the source inverse trace inequality. -/
lemma dfpMetricRatio_step_le_traceBudget
    {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (D : Set (EuclideanSpace ℝ (Fin n)))
    (A : DfpMethod f)
    (hExactLineSearch : A.toGeneralQuasiNewtonMethod.HasExactLineSearchOnNonnegativeRay)
    (hε : A.ε = 0)
    (h_assumption : HasQuasiNewtonGlobalConvergenceAssumptions D f A.x0)
    {m : ℝ} (hm : 0 < m)
    {k : ℕ}
    (hGenerated : A.GeneratedThrough (k + 1))
    (hLower : HasLowerLevelHessianLowerBound D f A.x0 m) :
    ‖Matrix.toEuclideanLin (A.matrix k) (A.g (k + 1) - A.g k)‖ ^ (2 : ℕ) /
        dotProduct (A.g (k + 1) - A.g k)
          (Matrix.toEuclideanLin (A.matrix k) (A.g (k + 1) - A.g k)) ≤
      Matrix.trace (A.matrix k) + 1 / m - Matrix.trace (A.matrix (k + 1)) := by
  have hk : A.ε < ‖A.g k‖ :=
    hGenerated.notStopped (Nat.lt_succ_self k)
  have hTraceStep :
      Matrix.trace (A.matrix (k + 1)) =
        Matrix.trace (A.matrix k) +
          ‖A (k + 1) - A k‖ ^ (2 : ℕ) /
            dotProduct (A (k + 1) - A k) (A.g (k + 1) - A.g k) -
          ‖Matrix.toEuclideanLin (A.matrix k) (A.g (k + 1) - A.g k)‖ ^ (2 : ℕ) /
            dotProduct (A.g (k + 1) - A.g k)
              (Matrix.toEuclideanLin (A.matrix k) (A.g (k + 1) - A.g k)) := by
    -- Freeze the inverse-side trace step first so the metric ratio appears in a single place.
    simpa using dfpMatrixTrace_step_eq_stepRatio_sub_metricRatio A hk
  have hStepRatio :
      ‖A (k + 1) - A k‖ ^ (2 : ℕ) /
          dotProduct (A (k + 1) - A k) (A.g (k + 1) - A.g k) ≤
        1 / m := by
    -- The lower Hessian bound supplies the source one-step affine budget.
    simpa using
      dfpStepNormSq_div_secantCurvature_le_invLower
        f D A hExactLineSearch hε h_assumption hm hGenerated hLower
  -- Rearrange the trace identity once and substitute the one-step budget.
  linarith

/-- Helper for Chapter05 Theorem 5.3.5: the source old quadratic term at one DFP stage is
bounded by the corresponding metric ratio `‖H_k y_k‖² / (y_kᵀ H_k y_k)` after normalizing by
`‖y_k‖²`. This is the finite-dimensional Cauchy-Schwarz bridge behind source inequality
`(5.3.25)`. -/
lemma dfpOldQuadratic_div_secantNormSq_le_metricRatio
    {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (D : Set (EuclideanSpace ℝ (Fin n)))
    (A : DfpMethod f)
    (hExactLineSearch : A.toGeneralQuasiNewtonMethod.HasExactLineSearchOnNonnegativeRay)
    (hε : A.ε = 0)
    (h_assumption : HasQuasiNewtonGlobalConvergenceAssumptions D f A.x0)
    {k : ℕ}
    (hGenerated : A.GeneratedThrough (k + 1)) :
    let y := A.g (k + 1) - A.g k
    let Hy := Matrix.toEuclideanLin (A.matrix k) y
    dotProduct (A.g (k + 1))
        (Matrix.toEuclideanLin (A.matrix k) (A.g (k + 1))) /
        ‖y‖ ^ (2 : ℕ) ≤
      ‖Hy‖ ^ (2 : ℕ) / dotProduct y Hy := by
  let y : EuclideanSpace ℝ (Fin n) := A.g (k + 1) - A.g k
  let Hy : EuclideanSpace ℝ (Fin n) := Matrix.toEuclideanLin (A.matrix k) y
  have hk : A.ε < ‖A.g k‖ :=
    hGenerated.notStopped (Nat.lt_succ_self k)
  have hMatrixPosDef : (A.matrix k).PosDef := by
    simpa using dfpMethod_matrix_posDef_local A (hGenerated.of_le (Nat.le_succ k))
  have hy_ne : y ≠ 0 := by
    dsimp [y]
    exact A.secant_ne_zero hk
  have hMetricPos : 0 < dotProduct y Hy := by
    -- Positive definiteness makes the metric denominator strictly positive on the nonzero secant.
    exact dotProductToEuclideanLin_pos_of_posDef hMatrixPosDef hy_ne
  have hqCur_pos :
      0 <
        dotProduct (A.g k) (Matrix.toEuclideanLin (A.matrix k) (A.g k)) := by
    have hgCur_ne : A.g k ≠ 0 := by
      intro hgCur
      have hlt : A.ε < 0 := by simpa [hgCur] using hk
      exact (not_lt_of_ge A.epsilon_nonneg) hlt
    exact dotProductToEuclideanLin_pos_of_posDef hMatrixPosDef hgCur_ne
  have hOld_le_metricDen :
      dotProduct (A.g (k + 1))
          (Matrix.toEuclideanLin (A.matrix k) (A.g (k + 1))) ≤
        dotProduct y Hy := by
    have hSplit :
        dotProduct y Hy =
          dotProduct (A.g (k + 1))
              (Matrix.toEuclideanLin (A.matrix k) (A.g (k + 1))) +
            dotProduct (A.g k) (Matrix.toEuclideanLin (A.matrix k) (A.g k)) := by
      -- Exact line search rewrites the secant quadratic form as the sum of the old and current
      -- gradient quadratic terms.
      simpa [y, Hy] using
        dfpSecantQuadraticForm_eq_next_add_current
          f D A hExactLineSearch hε h_assumption hGenerated hk
    linarith
  have hCauchySq :
      (dotProduct y Hy) ^ (2 : ℕ) ≤ ‖y‖ ^ (2 : ℕ) * ‖Hy‖ ^ (2 : ℕ) := by
    -- The Euclidean Cauchy-Schwarz inequality controls the secant quadratic denominator by the
    -- product of the Euclidean secant norm and the metric image norm.
    simpa [PiLp.inner_apply, dotProduct, pow_two, mul_comm, mul_left_comm, mul_assoc] using
      real_inner_mul_inner_self_le y Hy
  have hyNormSq_pos : 0 < ‖y‖ ^ (2 : ℕ) := by
    have hyNormPos : 0 < ‖y‖ := norm_pos_iff.mpr hy_ne
    positivity
  have hMixed :
      dotProduct (A.g (k + 1))
          (Matrix.toEuclideanLin (A.matrix k) (A.g (k + 1))) *
        dotProduct y Hy ≤
      ‖Hy‖ ^ (2 : ℕ) * ‖y‖ ^ (2 : ℕ) := by
    have hMetricSq :
        dotProduct (A.g (k + 1))
            (Matrix.toEuclideanLin (A.matrix k) (A.g (k + 1))) *
          dotProduct y Hy ≤
        (dotProduct y Hy) ^ (2 : ℕ) := by
      nlinarith [hOld_le_metricDen, hMetricPos.le]
    have hCauchySq' :
        (dotProduct y Hy) ^ (2 : ℕ) ≤
          ‖Hy‖ ^ (2 : ℕ) * ‖y‖ ^ (2 : ℕ) := by
      simpa [mul_comm, mul_left_comm, mul_assoc] using hCauchySq
    exact le_trans hMetricSq hCauchySq'
  -- Clear the two positive denominators in the stable order `‖y‖²` then `yᵀH_k y`.
  exact (div_le_div_iff₀ hyNormSq_pos hMetricPos).2 <| by
    simpa [y, Hy, mul_comm, mul_left_comm, mul_assoc] using hMixed

/-- Helper for Chapter05 Theorem 5.3.5: summing the inverse-side metric ratios over a full
generated DFP prefix yields the initial trace plus the affine `1 / m` budget, minus the terminal
trace. This is the source full-prefix telescope underlying `(5.3.22)` and `(5.3.25)`. -/
lemma dfpMetricRatio_sum_le_initialTrace_add_invLower_sub_terminalTrace
    {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (D : Set (EuclideanSpace ℝ (Fin n)))
    (A : DfpMethod f)
    (hExactLineSearch : A.toGeneralQuasiNewtonMethod.HasExactLineSearchOnNonnegativeRay)
    (hε : A.ε = 0)
    (h_assumption : HasQuasiNewtonGlobalConvergenceAssumptions D f A.x0)
    {m : ℝ} (hm : 0 < m)
    (hLower : HasLowerLevelHessianLowerBound D f A.x0 m)
    {N : ℕ}
    (hGenerated : A.GeneratedThrough (N + 1)) :
    Finset.sum (Finset.range (N + 1)) (fun j ↦
        ‖Matrix.toEuclideanLin (A.matrix j) (A.g (j + 1) - A.g j)‖ ^ (2 : ℕ) /
          dotProduct (A.g (j + 1) - A.g j)
            (Matrix.toEuclideanLin (A.matrix j) (A.g (j + 1) - A.g j))) ≤
      Matrix.trace (A.matrix 0) + (N + 1) / m - Matrix.trace (A.matrix (N + 1)) := by
  induction N with
  | zero =>
      -- The base case is exactly the one-step trace-budget inequality at stage `0`.
      simpa using
        dfpMetricRatio_step_le_traceBudget
          f D A hExactLineSearch hε h_assumption hm hGenerated hLower
  | succ N ih =>
      have hPrefix : A.GeneratedThrough (N + 1) := by
        exact hGenerated.of_le (Nat.le_succ (N + 1))
      have hPrev :
          Finset.sum (Finset.range (N + 1)) (fun j ↦
              ‖Matrix.toEuclideanLin (A.matrix j) (A.g (j + 1) - A.g j)‖ ^ (2 : ℕ) /
                dotProduct (A.g (j + 1) - A.g j)
                  (Matrix.toEuclideanLin (A.matrix j) (A.g (j + 1) - A.g j))) ≤
            Matrix.trace (A.matrix 0) + (N + 1) / m - Matrix.trace (A.matrix (N + 1)) :=
        ih hPrefix
      have hLast :
          ‖Matrix.toEuclideanLin (A.matrix (N + 1)) (A.g (N + 2) - A.g (N + 1))‖ ^ (2 : ℕ) /
              dotProduct (A.g (N + 2) - A.g (N + 1))
                (Matrix.toEuclideanLin (A.matrix (N + 1)) (A.g (N + 2) - A.g (N + 1))) ≤
            Matrix.trace (A.matrix (N + 1)) + 1 / m - Matrix.trace (A.matrix (N + 2)) := by
        exact
          dfpMetricRatio_step_le_traceBudget
            f D A hExactLineSearch hε h_assumption hm hGenerated hLower
      have hCombined :
          Finset.sum (Finset.range (N + 1)) (fun j ↦
              ‖Matrix.toEuclideanLin (A.matrix j) (A.g (j + 1) - A.g j)‖ ^ (2 : ℕ) /
                dotProduct (A.g (j + 1) - A.g j)
                  (Matrix.toEuclideanLin (A.matrix j) (A.g (j + 1) - A.g j))) +
            ‖Matrix.toEuclideanLin (A.matrix (N + 1)) (A.g (N + 2) - A.g (N + 1))‖ ^ (2 : ℕ) /
              dotProduct (A.g (N + 2) - A.g (N + 1))
                (Matrix.toEuclideanLin (A.matrix (N + 1)) (A.g (N + 2) - A.g (N + 1))) ≤
          (Matrix.trace (A.matrix 0) + (N + 1) / m - Matrix.trace (A.matrix (N + 1))) +
            (Matrix.trace (A.matrix (N + 1)) + 1 / m - Matrix.trace (A.matrix (N + 2))) := by
        exact add_le_add hPrev hLast
      -- Telescope the last one-step budget onto the prefix estimate and then normalize the cast.
      calc
        Finset.sum (Finset.range (N + 2)) (fun j ↦
            ‖Matrix.toEuclideanLin (A.matrix j) (A.g (j + 1) - A.g j)‖ ^ (2 : ℕ) /
              dotProduct (A.g (j + 1) - A.g j)
                (Matrix.toEuclideanLin (A.matrix j) (A.g (j + 1) - A.g j)))
            =
          Finset.sum (Finset.range (N + 1)) (fun j ↦
              ‖Matrix.toEuclideanLin (A.matrix j) (A.g (j + 1) - A.g j)‖ ^ (2 : ℕ) /
                dotProduct (A.g (j + 1) - A.g j)
                  (Matrix.toEuclideanLin (A.matrix j) (A.g (j + 1) - A.g j))) +
            ‖Matrix.toEuclideanLin (A.matrix (N + 1)) (A.g (N + 2) - A.g (N + 1))‖ ^ (2 : ℕ) /
              dotProduct (A.g (N + 2) - A.g (N + 1))
                (Matrix.toEuclideanLin (A.matrix (N + 1)) (A.g (N + 2) - A.g (N + 1))) := by
              rw [Finset.sum_range_succ]
        _ ≤
          (Matrix.trace (A.matrix 0) + (N + 1) / m - Matrix.trace (A.matrix (N + 1))) +
            (Matrix.trace (A.matrix (N + 1)) + 1 / m - Matrix.trace (A.matrix (N + 2))) := hCombined
        _ = Matrix.trace (A.matrix 0) + (↑(N + 1) + 1) / m -
              Matrix.trace (A.matrix (N + 1 + 1)) := by
              norm_num [Nat.cast_add]
              ring

/-- Helper for Chapter05 Theorem 5.3.5: the full-prefix source budget
`∑ qOld_j / ‖y_j‖² ≤ trace(A.matrix 0) + (N + 1) / m` holds on every generated DFP prefix. This
is the inverse-side denominator estimate needed before the final Hessian contradiction. -/
lemma dfpOldQuadraticPrefixBudget_le_initialTrace_add_invLower
    {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (D : Set (EuclideanSpace ℝ (Fin n)))
    (A : DfpMethod f)
    (hExactLineSearch : A.toGeneralQuasiNewtonMethod.HasExactLineSearchOnNonnegativeRay)
    (hε : A.ε = 0)
    (h_assumption : HasQuasiNewtonGlobalConvergenceAssumptions D f A.x0)
    {m : ℝ} (hm : 0 < m)
    (hLower : HasLowerLevelHessianLowerBound D f A.x0 m)
    {N : ℕ}
    (hGenerated : A.GeneratedThrough (N + 1)) :
    Finset.sum (Finset.range (N + 1)) (fun j ↦
        dotProduct (A.g (j + 1))
            (Matrix.toEuclideanLin (A.matrix j) (A.g (j + 1))) /
          ‖A.g (j + 1) - A.g j‖ ^ (2 : ℕ)) ≤
      Matrix.trace (A.matrix 0) + (N + 1) / m := by
  have hTermwise :
      ∀ j ∈ Finset.range (N + 1),
        dotProduct (A.g (j + 1))
            (Matrix.toEuclideanLin (A.matrix j) (A.g (j + 1))) /
            ‖A.g (j + 1) - A.g j‖ ^ (2 : ℕ) ≤
          ‖Matrix.toEuclideanLin (A.matrix j) (A.g (j + 1) - A.g j)‖ ^ (2 : ℕ) /
            dotProduct (A.g (j + 1) - A.g j)
              (Matrix.toEuclideanLin (A.matrix j) (A.g (j + 1) - A.g j)) := by
    intro j hj
    have hjGenerated : A.GeneratedThrough (j + 1) := by
      exact hGenerated.of_le (Nat.succ_le_succ (Nat.le_of_lt_succ (Finset.mem_range.mp hj)))
    -- Apply the stagewise old-quadratic-to-metric-ratio bridge at the `j`th DFP stage.
    simpa using
      dfpOldQuadratic_div_secantNormSq_le_metricRatio
        f D A hExactLineSearch hε h_assumption hjGenerated
  have hMetricBudget :=
    dfpMetricRatio_sum_le_initialTrace_add_invLower_sub_terminalTrace
      f D A hExactLineSearch hε h_assumption hm hLower hGenerated
  have hTerminalTraceNonneg : 0 ≤ Matrix.trace (A.matrix (N + 1)) := by
    have hMatrixPosDef : (A.matrix (N + 1)).PosDef :=
      dfpMethod_matrix_posDef_local A hGenerated
    exact matrix_trace_nonneg_of_posDef hMatrixPosDef
  -- Sum the stagewise bridge first, then discard the nonnegative terminal trace from the full
  -- prefix telescope.
  calc
    Finset.sum (Finset.range (N + 1)) (fun j ↦
        dotProduct (A.g (j + 1))
            (Matrix.toEuclideanLin (A.matrix j) (A.g (j + 1))) /
          ‖A.g (j + 1) - A.g j‖ ^ (2 : ℕ))
        ≤
      Finset.sum (Finset.range (N + 1)) (fun j ↦
        ‖Matrix.toEuclideanLin (A.matrix j) (A.g (j + 1) - A.g j)‖ ^ (2 : ℕ) /
          dotProduct (A.g (j + 1) - A.g j)
            (Matrix.toEuclideanLin (A.matrix j) (A.g (j + 1) - A.g j))) := by
              exact Finset.sum_le_sum hTermwise
    _ ≤ Matrix.trace (A.matrix 0) + (N + 1) / m - Matrix.trace (A.matrix (N + 1)) :=
          hMetricBudget
    _ ≤ Matrix.trace (A.matrix 0) + (N + 1) / m := by
          linarith

/-- Helper for Chapter05 Theorem 5.3.5: at any generated DFP stage, the old quadratic term in
the source contradiction is bounded by the current inverse-side trace times the secant norm
square. This packages the trace normalization of the denominator in `(5.3.28)`. -/
lemma dfpOldQuadratic_le_matrixTrace_mul_secantNormSq
    {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (D : Set (EuclideanSpace ℝ (Fin n)))
    (A : DfpMethod f)
    (hExactLineSearch : A.toGeneralQuasiNewtonMethod.HasExactLineSearchOnNonnegativeRay)
    (hε : A.ε = 0)
    (h_assumption : HasQuasiNewtonGlobalConvergenceAssumptions D f A.x0)
    {k : ℕ}
    (hGenerated : A.GeneratedThrough (k + 1)) :
    dotProduct (A.g (k + 1)) (Matrix.toEuclideanLin (A.matrix k) (A.g (k + 1))) ≤
      Matrix.trace (A.matrix k) * ‖A.g (k + 1) - A.g k‖ ^ (2 : ℕ) := by
  let y : EuclideanSpace ℝ (Fin n) := A.g (k + 1) - A.g k
  have hk : A.ε < ‖A.g k‖ := hGenerated.notStopped (Nat.lt_succ_self k)
  have hMatrixPosDef : (A.matrix k).PosDef := by
    simpa using dfpMethod_matrix_posDef_local A (hGenerated.of_le (Nat.le_succ k))
  have hgCur_ne : A.g k ≠ 0 := by
    intro hgCur
    have hlt : A.ε < 0 := by simpa [hgCur] using hk
    exact (not_lt_of_ge A.epsilon_nonneg) hlt
  have hqCur_pos :
      0 <
        dotProduct (A.g k) (Matrix.toEuclideanLin (A.matrix k) (A.g k)) := by
    exact dotProductToEuclideanLin_pos_of_posDef hMatrixPosDef hgCur_ne
  have hOld_le_secant :
      dotProduct (A.g (k + 1)) (Matrix.toEuclideanLin (A.matrix k) (A.g (k + 1))) ≤
        dotProduct y (Matrix.toEuclideanLin (A.matrix k) y) := by
    have hSplit :
        dotProduct y (Matrix.toEuclideanLin (A.matrix k) y) =
          dotProduct (A.g (k + 1)) (Matrix.toEuclideanLin (A.matrix k) (A.g (k + 1))) +
            dotProduct (A.g k) (Matrix.toEuclideanLin (A.matrix k) (A.g k)) := by
      simpa [y] using
        dfpSecantQuadraticForm_eq_next_add_current
          f D A hExactLineSearch hε h_assumption hGenerated hk
    linarith
  have hSecant_le_trace :
      dotProduct y (Matrix.toEuclideanLin (A.matrix k) y) ≤
        Matrix.trace (A.matrix k) * ‖y‖ ^ (2 : ℕ) := by
    simpa using
      quadraticForm_le_trace_mul_normSq_of_posDefEuclidean (A.matrix k) hMatrixPosDef y
  -- Bound the old quadratic denominator by the whole secant quadratic form and then by trace.
  exact (le_trans hOld_le_secant hSecant_le_trace).trans_eq (by simp [y])

/-- Helper for Chapter05 Theorem 5.3.5: the Hessian-side source ratio `‖y_k‖² / ⟪s_k, y_k⟫`
is bounded above by the Chapter 5 upper-Hessian constant `M` along every generated DFP stage. -/
lemma dfpSecantNormSq_div_secantCurvature_le_upper
    {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (D : Set (EuclideanSpace ℝ (Fin n)))
    (A : DfpMethod f)
    (hExactLineSearch : A.toGeneralQuasiNewtonMethod.HasExactLineSearchOnNonnegativeRay)
    (hε : A.ε = 0)
    (h_assumption : HasQuasiNewtonGlobalConvergenceAssumptions D f A.x0)
    {m M : ℝ} (hm : 0 < m)
    {k : ℕ}
    (hGenerated : A.GeneratedThrough (k + 1))
    (hLower : HasLowerLevelHessianLowerBound D f A.x0 m)
    (hUpper : HasLowerLevelHessianUpperBound D f A.x0 M) :
    ‖A.g (k + 1) - A.g k‖ ^ (2 : ℕ) /
        dotProduct (A (k + 1) - A k) (A.g (k + 1) - A.g k) ≤
      M := by
  let s : EuclideanSpace ℝ (Fin n) := A (k + 1) - A k
  let y : EuclideanSpace ℝ (Fin n) := A.g (k + 1) - A.g k
  have hk : A.ε < ‖A.g k‖ := hGenerated.notStopped (Nat.lt_succ_self k)
  have hxk : A k ∈ quasiNewtonLevelSet f A.x0 :=
    A.x_mem_levelSet hExactLineSearch hε k
  have hxk1 : A k + s ∈ quasiNewtonLevelSet f A.x0 := by
    dsimp [s]
    simpa using A.x_mem_levelSet hExactLineSearch hε (k + 1)
  have hy : y = gradient f (A k + s) - gradient f (A k) := by
    dsimp [s, y]
    simpa [A.toGeneralQuasiNewtonMethod.gradient_eq]
  have hs_ne : s ≠ 0 := by
    dsimp [s]
    exact A.step_ne_zero hk
  -- Repackage the generated DFP data into the source secant ratio controlled by Lemma 5.3.2.
  simpa [s, y] using
    secantNormSq_div_secantCurvature_le_M_of_lowerLevelHessianBounds
      f A.x0 (A k) s y hm h_assumption hLower hUpper hxk hxk1 hy hs_ne

/-- Helper for Chapter05 Theorem 5.3.5: if the DFP iterates do not converge to `xStar`, then some
positive distance from `xStar` persists along a strictly increasing subsequence. This packages the
metric front-end of the direct minimizer contradiction. -/
lemma extractSubsequenceAwayFromPoint_of_not_tendsto
    {n : ℕ} {x : ℕ → EuclideanSpace ℝ (Fin n)} {xStar : EuclideanSpace ℝ (Fin n)}
    (hNot : ¬ Tendsto x atTop (nhds xStar)) :
    ∃ ε > 0, ∃ t : ℕ → ℕ, StrictMono t ∧ ∀ i : ℕ, ε ≤ ‖x (t i) - xStar‖ := by
  have hNotNorm :
      ¬ Tendsto (fun k : ℕ ↦ ‖x k - xStar‖) atTop (nhds (0 : ℝ)) := by
    simpa [tendsto_iff_norm_sub_tendsto_zero] using hNot
  have hnorm_char :
      Tendsto (fun k : ℕ ↦ ‖x k - xStar‖) atTop (nhds (0 : ℝ)) ↔
        ∀ ε > 0, ∃ N, ∀ n ≥ N, dist (‖x n - xStar‖) 0 < ε := by
    exact Metric.tendsto_atTop
  rw [hnorm_char] at hNotNorm
  push_neg at hNotNorm
  rcases hNotNorm with ⟨ε, hε, hFail⟩
  have hFreq : ∃ᶠ k : ℕ in atTop, ε ≤ ‖x k - xStar‖ := by
    -- Rewrite the negated metric convergence statement into a frequent distance lower bound.
    rw [frequently_atTop]
    intro N
    rcases hFail N with ⟨n, hnN, hn⟩
    refine ⟨n, hnN, ?_⟩
    simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg _)] using hn
  obtain ⟨t, htMono, htFar⟩ := Filter.extraction_of_frequently_atTop hFreq
  exact ⟨ε, hε, t, htMono, htFar⟩

/-- Helper for Chapter05 Theorem 5.3.5: strong convexity on the ambient domain `D` gives a
uniform quadratic lower bound on the objective gap above the minimizer `xStar` throughout the
Chapter 5 level set. -/
lemma suboptimalityControlsDistanceSq
    {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (D : Set (EuclideanSpace ℝ (Fin n)))
    (A : DfpMethod f)
    (h_assumption : HasQuasiNewtonGlobalConvergenceAssumptions D f A.x0)
    (xStar : EuclideanSpace ℝ (Fin n))
    (hxStar : IsMinOn f (quasiNewtonLevelSet f A.x0) xStar) :
    ∃ c > 0, ∀ x ∈ quasiNewtonLevelSet f A.x0,
      c * ‖x - xStar‖ ^ (2 : ℕ) ≤ f x - f xStar := by
  have hxStar_mem_level : xStar ∈ quasiNewtonLevelSet f A.x0 :=
    isMinOn_mem_quasiNewtonLevelSet hxStar
  have hxStar_mem_D : xStar ∈ D := h_assumption.levelSet_subset hxStar_mem_level
  have hGradStarZero :
      gradient f xStar = 0 :=
    gradient_eq_zero_of_isMinOn_quasiNewtonLevelSet f D A h_assumption xStar hxStar
  rcases h_assumption.lower_hessian with ⟨m, hm, hLower⟩
  have hStrongD : StrongConvexOn D m f := by
    exact
      (strongConvexOn_iff_iteratedFDeriv_lower_bound
        h_assumption.open_domain h_assumption.convex_domain h_assumption.contDiffOn m).2 hLower
  have hDiff : DifferentiableOn ℝ f D :=
    h_assumption.contDiffOn.differentiableOn (by norm_num : (2 : WithTop ℕ∞) ≠ 0)
  obtain ⟨c, hc, hSupport⟩ :=
    (exists_strongConvexOn_iff_ge_gradient_inner_sub_add_sq
      (S := D) (f := f) h_assumption.open_domain h_assumption.convex_domain hDiff).1
      ⟨m, hm, hStrongD⟩
  refine ⟨c / 2, by positivity, ?_⟩
  intro x hx
  have hxD : x ∈ D := h_assumption.levelSet_subset hx
  have hSupportAt :
      f xStar + inner ℝ (gradient f xStar) (x - xStar) +
          (c / 2) * ‖x - xStar‖ ^ (2 : ℕ) ≤
        f x := by
    -- Specialize the strong-convexity support inequality at the minimizing point `xStar`.
    simpa [add_assoc, add_left_comm, add_comm] using hSupport xStar hxStar_mem_D x hxD
  rw [hGradStarZero] at hSupportAt
  simp at hSupportAt
  linarith

/-- Helper for Chapter05 Theorem 5.3.5: strong convexity on `D` also gives the Polyak-Lojasiewicz
type lower bound `c * (f x - f xStar) ≤ ‖∇f x‖²` throughout the Chapter 5 level set. This turns
the objective-gap contradiction into a uniform gradient lower bound. -/
lemma gradientNormSqLowerBoundOnLevelSet
    {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (D : Set (EuclideanSpace ℝ (Fin n)))
    (A : DfpMethod f)
    (h_assumption : HasQuasiNewtonGlobalConvergenceAssumptions D f A.x0)
    (xStar : EuclideanSpace ℝ (Fin n))
    (hxStar : IsMinOn f (quasiNewtonLevelSet f A.x0) xStar) :
    ∃ c > 0, ∀ x ∈ quasiNewtonLevelSet f A.x0,
      c * (f x - f xStar) ≤ ‖gradient f x‖ ^ (2 : ℕ) := by
  have hxStar_mem_level : xStar ∈ quasiNewtonLevelSet f A.x0 :=
    isMinOn_mem_quasiNewtonLevelSet hxStar
  have hxStar_mem_D : xStar ∈ D := h_assumption.levelSet_subset hxStar_mem_level
  rcases h_assumption.lower_hessian with ⟨m, hm, hLower⟩
  have hStrongD : StrongConvexOn D m f := by
    exact
      (strongConvexOn_iff_iteratedFDeriv_lower_bound
        h_assumption.open_domain h_assumption.convex_domain h_assumption.contDiffOn m).2 hLower
  have hDiff : DifferentiableOn ℝ f D :=
    h_assumption.contDiffOn.differentiableOn (by norm_num : (2 : WithTop ℕ∞) ≠ 0)
  obtain ⟨c, hc, hSupport⟩ :=
    (exists_strongConvexOn_iff_ge_gradient_inner_sub_add_sq
      (S := D) (f := f) h_assumption.open_domain h_assumption.convex_domain hDiff).1
      ⟨m, hm, hStrongD⟩
  refine ⟨c, hc, ?_⟩
  intro x hx
  have hxD : x ∈ D := h_assumption.levelSet_subset hx
  have hMinValue : f xStar ≤ f x := (isMinOn_iff.mp hxStar) x hx
  have hGapNonneg : 0 ≤ f x - f xStar := sub_nonneg.mpr hMinValue
  have hSupportAt :
      f x + inner ℝ (gradient f x) (xStar - x) +
          (c / 2) * ‖xStar - x‖ ^ (2 : ℕ) ≤
        f xStar := by
    -- Specialize the strong-convexity support inequality at the current point `x`.
    simpa [add_assoc, add_left_comm, add_comm] using hSupport x hxD xStar hxStar_mem_D
  have hSub : xStar - x = -(x - xStar) := by
    abel
  rw [hSub, inner_neg_right, norm_neg] at hSupportAt
  have hGap :
      f x - f xStar ≤
        inner ℝ (gradient f x) (x - xStar) - (c / 2) * ‖x - xStar‖ ^ (2 : ℕ) := by
    linarith
  have hInner :
      inner ℝ (gradient f x) (x - xStar) ≤ ‖gradient f x‖ * ‖x - xStar‖ := by
    -- Cauchy-Schwarz isolates the distance factor from the gradient norm.
    exact real_inner_le_norm _ _
  have hYoung :
      ‖gradient f x‖ * ‖x - xStar‖ - (c / 2) * ‖x - xStar‖ ^ (2 : ℕ) ≤
        (1 / (2 * c)) * ‖gradient f x‖ ^ (2 : ℕ) :=
    youngMulSubHalfMulSq_le_halfInvMulSq
      (a := ‖gradient f x‖) (t := ‖x - xStar‖) hc
  have hEstimate :
      f x - f xStar ≤ (1 / (2 * c)) * ‖gradient f x‖ ^ (2 : ℕ) := by
    -- The gap is bounded by the sharp quadratic envelope in the gradient norm.
    linarith
  have hScaled :
      c * (f x - f xStar) ≤ c * ((1 / (2 * c)) * ‖gradient f x‖ ^ (2 : ℕ)) := by
    exact mul_le_mul_of_nonneg_left hEstimate hc.le
  have hGradSqNonneg : 0 ≤ ‖gradient f x‖ ^ (2 : ℕ) := by
    positivity
  calc
    c * (f x - f xStar) ≤ c * ((1 / (2 * c)) * ‖gradient f x‖ ^ (2 : ℕ)) := hScaled
    _ = (1 / 2 : ℝ) * ‖gradient f x‖ ^ (2 : ℕ) := by
      field_simp [hc.ne']
    _ ≤ ‖gradient f x‖ ^ (2 : ℕ) := by
      nlinarith [hGradSqNonneg, hGapNonneg]

/-- Helper for Chapter05 Theorem 5.3.5: if the iterates do not converge to the level-set
minimizer `xStar`, then exact-line-search objective monotonicity upgrades a far subsequence into a
uniform positive lower bound on all recorded gradient norms. -/
lemma gradientNormLowerBound_of_not_tendsto_to_minimizer
    {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (D : Set (EuclideanSpace ℝ (Fin n)))
    (A : DfpMethod f)
    (hExactLineSearch : A.toGeneralQuasiNewtonMethod.HasExactLineSearchOnNonnegativeRay)
    (hε : A.ε = 0)
    (h_assumption : HasQuasiNewtonGlobalConvergenceAssumptions D f A.x0)
    (xStar : EuclideanSpace ℝ (Fin n))
    (hxStar : IsMinOn f (quasiNewtonLevelSet f A.x0) xStar)
    (hNot : ¬ Tendsto A atTop (nhds xStar)) :
    ∃ δ > 0, ∀ k : ℕ, δ ≤ ‖A.g k‖ := by
  obtain ⟨ε, hεdist, t, htMono, htFar⟩ :=
    extractSubsequenceAwayFromPoint_of_not_tendsto hNot
  obtain ⟨cDist, hcDist, hSubopt⟩ :=
    suboptimalityControlsDistanceSq f D A h_assumption xStar hxStar
  obtain ⟨cGrad, hcGrad, hGradSq⟩ :=
    gradientNormSqLowerBoundOnLevelSet f D A h_assumption xStar hxStar
  have hObjAntitone :
      Antitone (fun k ↦ f (A k)) :=
    dfpObjective_antitone_of_exactLineSearch f A hExactLineSearch
  have hIdLe : ∀ k : ℕ, k ≤ t k := by
    intro k
    induction k with
    | zero =>
        exact Nat.zero_le _
    | succ k ih =>
        exact Nat.succ_le_of_lt (lt_of_le_of_lt ih (htMono (Nat.lt_succ_self k)))
  have hGapAlongSubsequence :
      ∀ i : ℕ, cDist * ε ^ (2 : ℕ) ≤ f (A (t i)) - f xStar := by
    intro i
    have hLevel : A (t i) ∈ quasiNewtonLevelSet f A.x0 :=
      A.x_mem_levelSet hExactLineSearch hε (t i)
    have hGap : cDist * ‖A (t i) - xStar‖ ^ (2 : ℕ) ≤ f (A (t i)) - f xStar :=
      hSubopt (A (t i)) hLevel
    have hFarSq : ε ^ (2 : ℕ) ≤ ‖A (t i) - xStar‖ ^ (2 : ℕ) := by
      nlinarith [htFar i]
    -- The distance lower bound on the extracted subsequence turns into a fixed objective gap.
    nlinarith
  have hGapAll :
      ∀ k : ℕ, cDist * ε ^ (2 : ℕ) ≤ f (A k) - f xStar := by
    intro k
    have hLaterGap := hGapAlongSubsequence k
    have hMono : f (A (t k)) ≤ f (A k) := hObjAntitone (hIdLe k)
    -- Every iterate lies no lower than the later subsequence point because the objective trace
    -- is antitone.
    linarith
  let δ : ℝ := min 1 (cGrad * cDist * ε ^ (2 : ℕ))
  have hδPos : 0 < δ := by
    have hProdPos : 0 < cGrad * cDist * ε ^ (2 : ℕ) := by
      positivity
    dsimp [δ]
    positivity
  refine ⟨δ, hδPos, ?_⟩
  intro k
  have hLevel : A k ∈ quasiNewtonLevelSet f A.x0 :=
    A.x_mem_levelSet hExactLineSearch hε k
  have hGradHere :
      cGrad * (f (A k) - f xStar) ≤ ‖gradient f (A k)‖ ^ (2 : ℕ) :=
    hGradSq (A k) hLevel
  have hConstSq :
      cGrad * cDist * ε ^ (2 : ℕ) ≤ ‖gradient f (A k)‖ ^ (2 : ℕ) := by
    -- Combine the global objective-gap lower bound with the PL-type gradient estimate.
    nlinarith [hGradHere, hGapAll k]
  have hgk : gradient f (A k) = A.g k := by
    exact A.gradient_eq k
  have hδSqLe : δ ^ (2 : ℕ) ≤ ‖A.g k‖ ^ (2 : ℕ) := by
    have hδle : δ ≤ ‖A.g k‖ ^ (2 : ℕ) := by
      exact le_trans (min_le_right _ _) (by simpa [hgk] using hConstSq)
    have hδleOne : δ ≤ (1 : ℝ) := min_le_left _ _
    have hδNonneg : 0 ≤ δ := hδPos.le
    -- The choice `δ ≤ 1` lets one positive copy of `δ` be absorbed into the squared target.
    nlinarith
  -- Both sides are nonnegative, so the squared lower bound already controls the norm itself.
  nlinarith [hδSqLe, hδPos.le, norm_nonneg (A.g k)]

/-- Helper for Chapter05 Theorem 5.3.5: one Hessian-side DFP step is controlled by the upper
Hessian budget once the source scalar recurrence is rewritten in the stable
`qTerminal/qCur/qOld` normal form. -/
lemma dfpHessianTrace_step_le_upper_add_terminalDiff_sub_partial
    {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (D : Set (EuclideanSpace ℝ (Fin n)))
    (A : DfpMethod f)
    (hExactLineSearch : A.toGeneralQuasiNewtonMethod.HasExactLineSearchOnNonnegativeRay)
    (hε : A.ε = 0)
    (h_assumption : HasQuasiNewtonGlobalConvergenceAssumptions D f A.x0)
    {m M : ℝ} (hm : 0 < m)
    (hLower : HasLowerLevelHessianLowerBound D f A.x0 m)
    (hUpper : HasLowerLevelHessianUpperBound D f A.x0 M)
    {k : ℕ}
    (hGenerated : A.GeneratedThrough (k + 1))
    (hNextGradPos : 0 < ‖A.g (k + 1)‖) :
    let qTerminal :=
      dotProduct (A.g (k + 1))
        (Matrix.toEuclideanLin (A.matrix (k + 1)) (A.g (k + 1)))
    let qCur :=
      dotProduct (A.g k) (Matrix.toEuclideanLin (A.matrix k) (A.g k))
    let qOld :=
      dotProduct (A.g (k + 1))
        (Matrix.toEuclideanLin (A.matrix k) (A.g (k + 1)))
    Matrix.trace (A.hessian (k + 1)) ≤
      Matrix.trace (A.hessian k) + M +
        ‖A.g (k + 1)‖ ^ (2 : ℕ) / qTerminal -
        ‖A.g k‖ ^ (2 : ℕ) / qCur -
        ‖A.g (k + 1)‖ ^ (2 : ℕ) / qOld := by
  let qTerminal : ℝ :=
    dotProduct (A.g (k + 1))
      (Matrix.toEuclideanLin (A.matrix (k + 1)) (A.g (k + 1)))
  let qCur : ℝ :=
    dotProduct (A.g k) (Matrix.toEuclideanLin (A.matrix k) (A.g k))
  let qOld : ℝ :=
    dotProduct (A.g (k + 1))
      (Matrix.toEuclideanLin (A.matrix k) (A.g (k + 1)))
  have hk : A.ε < ‖A.g k‖ :=
    hGenerated.notStopped (Nat.lt_succ_self k)
  have hTrace :
      Matrix.trace (A.hessian (k + 1)) =
        Matrix.trace (A.hessian k) +
          ‖A.g (k + 1) - A.g k‖ ^ (2 : ℕ) /
            dotProduct (A (k + 1) - A k) (A.g (k + 1) - A.g k) +
          ‖A.g (k + 1)‖ ^ (2 : ℕ) / qTerminal -
          ‖A.g k‖ ^ (2 : ℕ) / qCur -
          ‖A.g (k + 1)‖ ^ (2 : ℕ) / qOld := by
    -- Freeze the source scalar recurrence before replacing the secant ratio by the upper budget.
    simpa [qTerminal, qCur, qOld] using
      dfpHessianTraceStep_eq_sourceScalar
        f D A hExactLineSearch hε h_assumption hGenerated hk hNextGradPos
  have hSecantUpper :
      ‖A.g (k + 1) - A.g k‖ ^ (2 : ℕ) /
          dotProduct (A (k + 1) - A k) (A.g (k + 1) - A.g k) ≤
        M := by
    -- The Chapter 5 upper Hessian bound controls the source secant-curvature quotient.
    exact
      dfpSecantNormSq_div_secantCurvature_le_upper
        f D A hExactLineSearch hε h_assumption hm hGenerated hLower hUpper
  linarith

/-- Helper for Chapter05 Theorem 5.3.5: clearing the shared secant denominator in the tail
weighted-Cauchy step turns the normalized ratio square into the source old reciprocal term. -/
lemma dfpTailRatioSqDivWeight_eq_prefixTerm
    {a b c : ℝ} (hb : 0 < b) (hc : 0 < c) :
    ((a / b) ^ (2 : ℕ)) / (c / b ^ (2 : ℕ)) = a ^ (2 : ℕ) / c := by
  -- Clear the two positive denominators once so every later tail rewrite is just `rw`.
  field_simp [hb.ne', hc.ne']

/-- Helper for Chapter05 Theorem 5.3.5: a tail weighted-Cauchy estimate turns the old reciprocal
prefix sum into the square of the tail ratio sum divided by the inverse-side trace budget. -/
lemma dfpPartialReciprocal_tail_lower_bound
    {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (D : Set (EuclideanSpace ℝ (Fin n)))
    (A : DfpMethod f)
    (hExactLineSearch : A.toGeneralQuasiNewtonMethod.HasExactLineSearchOnNonnegativeRay)
    (hε : A.ε = 0)
    (h_assumption : HasQuasiNewtonGlobalConvergenceAssumptions D f A.x0)
    {m : ℝ} (hm : 0 < m)
    (hLower : HasLowerLevelHessianLowerBound D f A.x0 m)
    {K N : ℕ}
    (hK : K ≤ N + 1)
    (hGenerated : A.GeneratedThrough (N + 1))
    (hGradPos : ∀ k : ℕ, 0 < ‖A.g k‖) :
    ((Finset.sum (Finset.Ico K (N + 1))
        (fun j ↦ ‖A.g (j + 1)‖ / ‖A.g (j + 1) - A.g j‖)) ^ (2 : ℕ)) /
        (Matrix.trace (A.matrix 0) + (N + 1) / m) ≤
      Finset.sum (Finset.range (N + 1)) (fun j ↦
        ‖A.g (j + 1)‖ ^ (2 : ℕ) /
          dotProduct (A.g (j + 1))
            (Matrix.toEuclideanLin (A.matrix j) (A.g (j + 1)))) := by
  by_cases hTail : K = N + 1
  · -- An empty tail contributes no ratio mass, so the lower bound is immediate.
    subst hTail
    have hReciprocalNonneg :
        ∀ j ∈ Finset.range (N + 1),
          0 ≤
            ‖A.g (j + 1)‖ ^ (2 : ℕ) /
              dotProduct (A.g (j + 1))
                (Matrix.toEuclideanLin (A.matrix j) (A.g (j + 1))) := by
      intro j hj
      have hMatrixPosDef : (A.matrix j).PosDef := by
        have hjGenerated : A.GeneratedThrough (j + 1) := by
          exact hGenerated.of_le (Nat.succ_le_succ (Nat.le_of_lt_succ (Finset.mem_range.mp hj)))
        simpa using dfpMethod_matrix_posDef_local A (hjGenerated.of_le (Nat.le_succ j))
      have hgNext_ne : A.g (j + 1) ≠ 0 := norm_pos_iff.mp (hGradPos (j + 1))
      have hQuadraticPos :
          0 <
            dotProduct (A.g (j + 1))
              (Matrix.toEuclideanLin (A.matrix j) (A.g (j + 1))) := by
        exact dotProductToEuclideanLin_pos_of_posDef hMatrixPosDef hgNext_ne
      -- Even when the tail is empty, the full-prefix reciprocal summands remain nonnegative.
      positivity
    simpa using Finset.sum_nonneg hReciprocalNonneg
  · have hKlt : K < N + 1 := lt_of_le_of_ne hK hTail
    let tail : Finset ℕ := Finset.Ico K (N + 1)
    let ratio : ℕ → ℝ := fun j ↦ ‖A.g (j + 1)‖ / ‖A.g (j + 1) - A.g j‖
    let weight : ℕ → ℝ := fun j ↦
      dotProduct (A.g (j + 1))
          (Matrix.toEuclideanLin (A.matrix j) (A.g (j + 1))) /
        ‖A.g (j + 1) - A.g j‖ ^ (2 : ℕ)
    let reciprocal : ℕ → ℝ := fun j ↦
      ‖A.g (j + 1)‖ ^ (2 : ℕ) /
        dotProduct (A.g (j + 1))
          (Matrix.toEuclideanLin (A.matrix j) (A.g (j + 1)))
    have hGeneratedStage :
        ∀ {j : ℕ}, j < N + 1 → A.GeneratedThrough (j + 1) := by
      intro j hj
      exact hGenerated.of_le (Nat.succ_le_succ (Nat.le_of_lt_succ hj))
    have hWeightPos_tail : ∀ j ∈ tail, 0 < weight j := by
      intro j hj
      have hjlt : j < N + 1 := (Finset.mem_Ico.mp hj).2
      have hjGenerated : A.GeneratedThrough (j + 1) := hGeneratedStage hjlt
      have hkStage : A.ε < ‖A.g j‖ := by
        simpa [hε] using hGradPos j
      have hyPos : 0 < ‖A.g (j + 1) - A.g j‖ := by
        exact norm_pos_iff.mpr (A.secant_ne_zero hkStage)
      have hMatrixPosDef : (A.matrix j).PosDef := by
        simpa using dfpMethod_matrix_posDef_local A (hjGenerated.of_le (Nat.le_succ j))
      have hgNext_ne : A.g (j + 1) ≠ 0 := norm_pos_iff.mp (hGradPos (j + 1))
      have hQuadraticPos :
          0 <
            dotProduct (A.g (j + 1))
              (Matrix.toEuclideanLin (A.matrix j) (A.g (j + 1))) := by
        exact dotProductToEuclideanLin_pos_of_posDef hMatrixPosDef hgNext_ne
      -- Positive definiteness and the nonzero secant make the Titu weights strictly positive.
      dsimp [weight]
      positivity
    have hWeightPos_range : ∀ j ∈ Finset.range (N + 1), 0 < weight j := by
      intro j hj
      have hkStage : A.ε < ‖A.g j‖ := by
        simpa [hε] using hGradPos j
      have hyPos : 0 < ‖A.g (j + 1) - A.g j‖ := by
        exact norm_pos_iff.mpr (A.secant_ne_zero hkStage)
      have hMatrixPosDef : (A.matrix j).PosDef := by
        have hjGenerated : A.GeneratedThrough (j + 1) := hGeneratedStage (Finset.mem_range.mp hj)
        simpa using dfpMethod_matrix_posDef_local A (hjGenerated.of_le (Nat.le_succ j))
      have hgNext_ne : A.g (j + 1) ≠ 0 := norm_pos_iff.mp (hGradPos (j + 1))
      have hQuadraticPos :
          0 <
            dotProduct (A.g (j + 1))
              (Matrix.toEuclideanLin (A.matrix j) (A.g (j + 1))) := by
        exact dotProductToEuclideanLin_pos_of_posDef hMatrixPosDef hgNext_ne
      -- The same stagewise positivity argument works on the full prefix range.
      dsimp [weight]
      positivity
    have hReciprocalNonneg_range :
        ∀ j ∈ Finset.range (N + 1), 0 ≤ reciprocal j := by
      intro j hj
      have hMatrixPosDef : (A.matrix j).PosDef := by
        have hjGenerated : A.GeneratedThrough (j + 1) := hGeneratedStage (Finset.mem_range.mp hj)
        simpa using dfpMethod_matrix_posDef_local A (hjGenerated.of_le (Nat.le_succ j))
      have hgNext_ne : A.g (j + 1) ≠ 0 := norm_pos_iff.mp (hGradPos (j + 1))
      have hQuadraticPos :
          0 <
            dotProduct (A.g (j + 1))
              (Matrix.toEuclideanLin (A.matrix j) (A.g (j + 1))) := by
        exact dotProductToEuclideanLin_pos_of_posDef hMatrixPosDef hgNext_ne
      -- The reciprocal term inherits nonnegativity from the positive denominator.
      dsimp [reciprocal]
      positivity
    have hBudget :
        Finset.sum (Finset.range (N + 1)) weight ≤ Matrix.trace (A.matrix 0) + (N + 1) / m := by
      simpa [weight] using
        dfpOldQuadraticPrefixBudget_le_initialTrace_add_invLower
          f D A hExactLineSearch hε h_assumption hm hLower hGenerated
    have hTailBudget :
        Finset.sum tail weight ≤ Matrix.trace (A.matrix 0) + (N + 1) / m := by
      have hTailLePrefix :
          Finset.sum tail weight ≤ Finset.sum (Finset.range (N + 1)) weight := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
        · intro j hj
          simpa [tail] using (Finset.mem_Ico.mp hj).2
        · intro j hjRange _hjNotTail
          exact (hWeightPos_range j hjRange).le
      exact le_trans hTailLePrefix hBudget
    have hTailDenomPos : 0 < Finset.sum tail weight := by
      have hKmem : K ∈ tail := by
        simp [tail, hKlt]
      have hSingleLe :
          weight K ≤ Finset.sum tail weight := by
        refine Finset.single_le_sum ?_ hKmem
        intro j _hj
        exact (hWeightPos_tail j _hj).le
      exact lt_of_lt_of_le (hWeightPos_tail K hKmem) hSingleLe
    have hBudgetPos : 0 < Matrix.trace (A.matrix 0) + (N + 1) / m := by
      have hTrace0Nonneg : 0 ≤ Matrix.trace (A.matrix 0) := by
        exact matrix_trace_nonneg_of_posDef A.matrix0_posDef
      have hAffinePos : 0 < (N + 1 : ℕ) / m := by
        positivity
      linarith
    have hTitu :
        (Finset.sum tail ratio) ^ (2 : ℕ) / Finset.sum tail weight ≤
          Finset.sum tail (fun j ↦ ratio j ^ (2 : ℕ) / weight j) := by
      -- Spend Titu's lemma only on the tail; the global inverse-side budget enters afterwards.
      exact Finset.sq_sum_div_le_sum_sq_div tail ratio hWeightPos_tail
    have hRewriteTail :
        Finset.sum tail (fun j ↦ ratio j ^ (2 : ℕ) / weight j) =
          Finset.sum tail reciprocal := by
      refine Finset.sum_congr rfl ?_
      intro j hj
      have hkStage : A.ε < ‖A.g j‖ := by
        simpa [hε] using hGradPos j
      have hyPos : 0 < ‖A.g (j + 1) - A.g j‖ := by
        exact norm_pos_iff.mpr (A.secant_ne_zero hkStage)
      have hMatrixPosDef : (A.matrix j).PosDef := by
        have hjGenerated : A.GeneratedThrough (j + 1) := hGeneratedStage (Finset.mem_Ico.mp hj).2
        simpa using dfpMethod_matrix_posDef_local A (hjGenerated.of_le (Nat.le_succ j))
      have hgNext_ne : A.g (j + 1) ≠ 0 := norm_pos_iff.mp (hGradPos (j + 1))
      have hQuadraticPos :
          0 <
            dotProduct (A.g (j + 1))
              (Matrix.toEuclideanLin (A.matrix j) (A.g (j + 1))) := by
        exact dotProductToEuclideanLin_pos_of_posDef hMatrixPosDef hgNext_ne
      have hMatrixApplyEq :
          ((A.H j) (A.g (j + 1))).ofLp =
            (A.matrix j).mulVec (A.g (j + 1)).ofLp := by
        calc
          ((A.H j) (A.g (j + 1))).ofLp =
              ((Matrix.toEuclideanLin (A.matrix j)) (A.g (j + 1))).ofLp := by
                rw [A.matrix_toEuclideanLin j]
          _ = (A.matrix j).mulVec (A.g (j + 1)).ofLp := by
                rw [Matrix.ofLp_toEuclideanLin_apply]
      have hQuadraticPos' :
          0 <
            (A.g (j + 1)).ofLp ⬝ᵥ
              (A.matrix j).mulVec (A.g (j + 1)).ofLp := by
        simpa [dotProduct, hMatrixApplyEq] using hQuadraticPos
      -- Normalize one tail summand once so the final inequality uses the source reciprocal term.
      dsimp [ratio, weight, reciprocal]
      simpa [dotProduct, hMatrixApplyEq] using
        (dfpTailRatioSqDivWeight_eq_prefixTerm
          (a := ‖A.g (j + 1)‖)
          (b := ‖A.g (j + 1) - A.g j‖)
          (c := (A.g (j + 1)).ofLp ⬝ᵥ (A.matrix j).mulVec (A.g (j + 1)).ofLp)
          hyPos hQuadraticPos')
    have hTailReciprocalLePrefix :
        Finset.sum tail reciprocal ≤ Finset.sum (Finset.range (N + 1)) reciprocal := by
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
      · intro j hj
        simpa [tail] using (Finset.mem_Ico.mp hj).2
      · intro j hjRange _hjNotTail
        exact hReciprocalNonneg_range j hjRange
    -- First weaken the denominator to the full prefix budget, then rewrite the tail Titu bound.
    calc
      (Finset.sum tail ratio) ^ (2 : ℕ) / (Matrix.trace (A.matrix 0) + (N + 1) / m)
          ≤
        (Finset.sum tail ratio) ^ (2 : ℕ) / Finset.sum tail weight := by
            exact div_le_div_of_nonneg_left (sq_nonneg _) hTailDenomPos hTailBudget
      _ ≤ Finset.sum tail (fun j ↦ ratio j ^ (2 : ℕ) / weight j) := hTitu
      _ = Finset.sum tail reciprocal := hRewriteTail
      _ ≤ Finset.sum (Finset.range (N + 1)) reciprocal := hTailReciprocalLePrefix

/-- Helper for Chapter05 Theorem 5.3.5: once the realized secants tend to `0`, any uniform lower
bound on the gradients forces the tail ratios `‖g_{j+1}‖ / ‖y_j‖` to dominate every fixed
constant eventually. -/
lemma eventually_large_gradient_to_secant_ratio
    {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (D : Set (EuclideanSpace ℝ (Fin n)))
    (A : DfpMethod f)
    (hExactLineSearch : A.toGeneralQuasiNewtonMethod.HasExactLineSearchOnNonnegativeRay)
    (hε : A.ε = 0)
    (h_assumption : HasQuasiNewtonGlobalConvergenceAssumptions D f A.x0)
    {δ R : ℝ} (hδ : 0 < δ) (hR : 0 < R)
    (hGradLower : ∀ k : ℕ, δ ≤ ‖A.g k‖) :
    ∀ᶠ j in atTop, R * ‖A.g (j + 1) - A.g j‖ ≤ ‖A.g (j + 1)‖ := by
  obtain ⟨_, hSecantZero⟩ :=
    dfpRealizedNorms_tendsto_zero f D A hExactLineSearch hε h_assumption
  have hSmall :
      ∀ᶠ j in atTop, ‖A.g (j + 1) - A.g j‖ < δ / R := by
    -- Push the secant norm limit into the explicit `δ / R` neighborhood of `0`.
    exact hSecantZero.eventually (Iio_mem_nhds (by positivity : (0 : ℝ) < δ / R))
  filter_upwards [hSmall] with j hj
  have hLower : δ ≤ ‖A.g (j + 1)‖ := hGradLower (j + 1)
  have hScaled : R * ‖A.g (j + 1) - A.g j‖ < δ := by
    have hMul := mul_lt_mul_of_pos_left hj hR
    have hRight : R * (δ / R) = δ := by
      field_simp [hR.ne']
    rwa [hRight] at hMul
  linarith

/-- Helper for Chapter05 Theorem 5.3.5: summing the one-step Hessian inequality first on the
stronger `- term 0` frontier lets the initial reciprocal term be dropped only at the end. -/
lemma dfpHessianTrace_prefixStrong_le_initial_add_upperBudget_sub_initialTerm_sub_partial
    {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (D : Set (EuclideanSpace ℝ (Fin n)))
    (A : DfpMethod f)
    (hExactLineSearch : A.toGeneralQuasiNewtonMethod.HasExactLineSearchOnNonnegativeRay)
    (hε : A.ε = 0)
    (h_assumption : HasQuasiNewtonGlobalConvergenceAssumptions D f A.x0)
    {m M : ℝ} (hm : 0 < m)
    (hLower : HasLowerLevelHessianLowerBound D f A.x0 m)
    (hUpper : HasLowerLevelHessianUpperBound D f A.x0 M)
    {N : ℕ}
    (hGenerated : A.GeneratedThrough (N + 1))
    (hNextGradPos : 0 < ‖A.g (N + 1)‖) :
    Matrix.trace (A.hessian (N + 1)) ≤
      Matrix.trace (A.hessian 0) + M * (N + 1) +
        ‖A.g (N + 1)‖ ^ (2 : ℕ) /
          dotProduct (A.g (N + 1))
            (Matrix.toEuclideanLin (A.matrix (N + 1)) (A.g (N + 1))) -
        ‖A.g 0‖ ^ (2 : ℕ) /
          dotProduct (A.g 0) (Matrix.toEuclideanLin (A.matrix 0) (A.g 0)) -
        Finset.sum (Finset.range (N + 1)) (fun j ↦
          ‖A.g (j + 1)‖ ^ (2 : ℕ) /
            dotProduct (A.g (j + 1))
              (Matrix.toEuclideanLin (A.matrix j) (A.g (j + 1)))) := by
  set term : ℕ → ℝ := fun j ↦
    ‖A.g j‖ ^ (2 : ℕ) /
      dotProduct (A.g j) (Matrix.toEuclideanLin (A.matrix j) (A.g j))
  set partialTerm : ℕ → ℝ := fun j ↦
    ‖A.g (j + 1)‖ ^ (2 : ℕ) /
      dotProduct (A.g (j + 1))
        (Matrix.toEuclideanLin (A.matrix j) (A.g (j + 1)))
  induction N with
  | zero =>
      -- The strong prefix frontier is exactly the one-step Hessian trace estimate at stage `0`.
      simpa [term, partialTerm] using
        dfpHessianTrace_step_le_upper_add_terminalDiff_sub_partial
          f D A hExactLineSearch hε h_assumption hm hLower hUpper hGenerated hNextGradPos
  | succ N ih =>
      have hPrefix : A.GeneratedThrough (N + 1) := by
        exact hGenerated.of_le (Nat.le_succ (N + 1))
      have hMidGradPos : 0 < ‖A.g (N + 1)‖ := by
        have hkMid : A.ε < ‖A.g (N + 1)‖ :=
          hGenerated.notStopped (Nat.lt_succ_self (N + 1))
        simpa [hε] using hkMid
      have hPrefixBound :
          Matrix.trace (A.hessian (N + 1)) ≤
              Matrix.trace (A.hessian 0) + M * (N + 1) +
                term (N + 1) - term 0 -
              Finset.sum (Finset.range (N + 1)) partialTerm := by
        simpa [term, partialTerm] using ih hPrefix hMidGradPos
      have hLastStep :
          Matrix.trace (A.hessian (N + 2)) ≤
            Matrix.trace (A.hessian (N + 1)) + M +
              term (N + 2) - term (N + 1) - partialTerm (N + 1) := by
        simpa [term, partialTerm] using
          dfpHessianTrace_step_le_upper_add_terminalDiff_sub_partial
            f D A hExactLineSearch hε h_assumption hm hLower hUpper hGenerated hNextGradPos
      -- Add the last one-step inequality to the strong prefix bound, then telescope the middle
      -- reciprocal term with `sum_range_succ`.
      have hCombined :
          Matrix.trace (A.hessian (N + 2)) ≤
            (Matrix.trace (A.hessian 0) + M * (N + 1) +
                term (N + 1) - term 0 -
                Finset.sum (Finset.range (N + 1)) partialTerm) +
              (M + term (N + 2) - term (N + 1) - partialTerm (N + 1)) := by
        linarith
      have hGoalEq :
          Matrix.trace (A.hessian 0) + M * (N + 2) +
              term (N + 2) - term 0 -
              Finset.sum (Finset.range (N + 2)) partialTerm =
            (Matrix.trace (A.hessian 0) + M * (N + 1) +
                term (N + 1) - term 0 -
                Finset.sum (Finset.range (N + 1)) partialTerm) +
              (M + term (N + 2) - term (N + 1) - partialTerm (N + 1)) := by
        rw [Finset.sum_range_succ]
        ring
      have hFinal :
          Matrix.trace (A.hessian (N + 2)) ≤
            Matrix.trace (A.hessian 0) + M * (N + 2) +
              term (N + 2) - term 0 -
              Finset.sum (Finset.range (N + 2)) partialTerm := by
        calc
          Matrix.trace (A.hessian (N + 2))
              ≤
            (Matrix.trace (A.hessian 0) + M * (N + 1) +
                term (N + 1) - term 0 -
                Finset.sum (Finset.range (N + 1)) partialTerm) +
              (M + term (N + 2) - term (N + 1) - partialTerm (N + 1)) := hCombined
          _ = Matrix.trace (A.hessian 0) + M * (N + 2) +
                term (N + 2) - term 0 -
                Finset.sum (Finset.range (N + 2)) partialTerm := by
                  symm
                  exact hGoalEq
      have hFinal' :
          Matrix.trace (A.hessian (N + 1 + 1)) ≤
            Matrix.trace (A.hessian 0) + M * (↑(N + 1) + 1) +
              term (N + 1 + 1) - term 0 -
              Finset.sum (Finset.range (N + 1 + 1)) partialTerm := by
        have hCastEq : M * (↑N + 2 : ℝ) = M * (↑N + 1 + 1) := by
          ring
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm, Nat.cast_add, hCastEq] using hFinal
      exact hFinal'

/-- Helper for Chapter05 Theorem 5.3.5: along any generated DFP prefix, the Hessian-side trace
telescopes to the initial trace plus the affine upper-Hessian budget, the terminal reciprocal
term, and the negative prefix sum from the source proof. -/
lemma dfpHessianTrace_prefix_le_initial_add_upperBudget_sub_partialReciprocal
    {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (D : Set (EuclideanSpace ℝ (Fin n)))
    (A : DfpMethod f)
    (hExactLineSearch : A.toGeneralQuasiNewtonMethod.HasExactLineSearchOnNonnegativeRay)
    (hε : A.ε = 0)
    (h_assumption : HasQuasiNewtonGlobalConvergenceAssumptions D f A.x0)
    {m M : ℝ} (hm : 0 < m) (hM : 0 < M)
    (hLower : HasLowerLevelHessianLowerBound D f A.x0 m)
    (hUpper : HasLowerLevelHessianUpperBound D f A.x0 M)
    {N : ℕ}
    (hGenerated : A.GeneratedThrough (N + 1))
    (hNextGradPos : 0 < ‖A.g (N + 1)‖) :
    let qTerminal :=
      dotProduct (A.g (N + 1))
        (Matrix.toEuclideanLin (A.matrix (N + 1)) (A.g (N + 1)))
    Matrix.trace (A.hessian (N + 1)) ≤
      Matrix.trace (A.hessian 0) + M * (N + 1) +
        ‖A.g (N + 1)‖ ^ (2 : ℕ) / qTerminal -
        Finset.sum (Finset.range (N + 1)) (fun j ↦
          ‖A.g (j + 1)‖ ^ (2 : ℕ) /
            dotProduct (A.g (j + 1))
              (Matrix.toEuclideanLin (A.matrix j) (A.g (j + 1)))) := by
  let qTerminal : ℝ :=
    dotProduct (A.g (N + 1))
      (Matrix.toEuclideanLin (A.matrix (N + 1)) (A.g (N + 1)))
  let q0 : ℝ :=
    dotProduct (A.g 0) (Matrix.toEuclideanLin (A.matrix 0) (A.g 0))
  have hStrong :
      Matrix.trace (A.hessian (N + 1)) ≤
        Matrix.trace (A.hessian 0) + M * (N + 1) +
          ‖A.g (N + 1)‖ ^ (2 : ℕ) / qTerminal -
          ‖A.g 0‖ ^ (2 : ℕ) / q0 -
          Finset.sum (Finset.range (N + 1)) (fun j ↦
            ‖A.g (j + 1)‖ ^ (2 : ℕ) /
              dotProduct (A.g (j + 1))
                (Matrix.toEuclideanLin (A.matrix j) (A.g (j + 1)))) := by
    -- Keep the stronger `- term 0` telescope intact until the final scalar sign check.
    simpa [qTerminal, q0] using
      dfpHessianTrace_prefixStrong_le_initial_add_upperBudget_sub_initialTerm_sub_partial
        f D A hExactLineSearch hε h_assumption hm hLower hUpper hGenerated hNextGradPos
  have hStartGradPos : 0 < ‖A.g 0‖ := by
    have hk0 : A.ε < ‖A.g 0‖ := hGenerated.notStopped (by simpa using (Nat.succ_pos 0))
    simpa [hε] using hk0
  have hq0Pos : 0 < q0 := by
    exact dotProductToEuclideanLin_pos_of_posDef A.matrix0_posDef (norm_pos_iff.mp hStartGradPos)
  have hInitialNonneg : 0 ≤ ‖A.g 0‖ ^ (2 : ℕ) / q0 := by
    -- The initial reciprocal correction is nonnegative, so it can be discarded safely.
    dsimp [q0]
    positivity
  linarith

/-- Helper for Chapter05 Theorem 5.3.5: a uniform positive lower bound on all gradient norms
forces the source reciprocal prefix sum to dominate every affine budget. This is the corrected
full-prefix replacement for the earlier selected-endpoint route. -/
lemma dfpPartialReciprocalSum_dominatesAffineBudget_of_gradientLowerBound
    {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (D : Set (EuclideanSpace ℝ (Fin n)))
    (A : DfpMethod f)
    (hExactLineSearch : A.toGeneralQuasiNewtonMethod.HasExactLineSearchOnNonnegativeRay)
    (hε : A.ε = 0)
    (h_assumption : HasQuasiNewtonGlobalConvergenceAssumptions D f A.x0)
    {m M δ : ℝ} (hm : 0 < m) (hM : 0 < M) (hδ : 0 < δ)
    (hLower : HasLowerLevelHessianLowerBound D f A.x0 m)
    (hGradLower : ∀ k : ℕ, δ ≤ ‖A.g k‖) :
    ∀ C : ℝ, ∀ᶠ N in atTop,
      C + M * (N + 1) <
        Finset.sum (Finset.range (N + 1)) (fun j ↦
          ‖A.g (j + 1)‖ ^ (2 : ℕ) /
            dotProduct (A.g (j + 1))
              (Matrix.toEuclideanLin (A.matrix j) (A.g (j + 1)))) := by
  intro C
  let trace0 : ℝ := Matrix.trace (A.matrix 0)
  let budgetSlope : ℝ := trace0 + 1 / m
  let R : ℝ := 2 * budgetSlope * (M + 1) + 1
  have hTrace0Nonneg : 0 ≤ trace0 := by
    exact matrix_trace_nonneg_of_posDef A.matrix0_posDef
  have hBudgetSlopePos : 0 < budgetSlope := by
    dsimp [budgetSlope]
    positivity
  have hR : 0 < R := by
    dsimp [R]
    positivity
  have hRatioTail :
      ∀ᶠ j in atTop, R * ‖A.g (j + 1) - A.g j‖ ≤ ‖A.g (j + 1)‖ := by
    -- Use the fixed positive gradient floor to make the tail ratios eventually exceed `R`.
    exact
      eventually_large_gradient_to_secant_ratio
        f D A hExactLineSearch hε h_assumption hδ hR hGradLower
  rcases (eventually_atTop.1 hRatioTail) with ⟨K, hKtail⟩
  obtain ⟨NC, hNC⟩ := exists_nat_gt C
  refine (eventually_atTop.2 ⟨max (2 * K) (max K NC), ?_⟩)
  intro N hN
  have hTailThreshold : max K NC ≤ N := le_of_max_le_right hN
  have hNK : K ≤ N := le_trans (le_max_left K NC) hTailThreshold
  have hN2K : 2 * K ≤ N := le_trans (le_max_left _ _) hN
  have hKprefix : K ≤ N + 1 := le_trans hNK (Nat.le_succ _)
  have hGradPos : ∀ k : ℕ, 0 < ‖A.g k‖ := fun k ↦ lt_of_lt_of_le hδ (hGradLower k)
  have hkGenerated : A.ε < ‖A.g N‖ := by
    simpa [hε] using hGradPos N
  have hGenerated : A.GeneratedThrough (N + 1) :=
    A.generatedThrough hExactLineSearch hε h_assumption hkGenerated
  set ratio : ℕ → ℝ := fun j ↦ ‖A.g (j + 1)‖ / ‖A.g (j + 1) - A.g j‖
  set prefixTerm : ℕ → ℝ := fun j ↦
    ‖A.g (j + 1)‖ ^ (2 : ℕ) /
      dotProduct (A.g (j + 1))
        (Matrix.toEuclideanLin (A.matrix j) (A.g (j + 1)))
  set tail : Finset ℕ := Finset.Ico K (N + 1)
  have hTailPoint :
      ∀ j ∈ tail, R ≤ ratio j := by
    intro j hj
    have hj_ge : K ≤ j := (Finset.mem_Ico.mp hj).1
    have hRatioPoint : R * ‖A.g (j + 1) - A.g j‖ ≤ ‖A.g (j + 1)‖ := hKtail j hj_ge
    have hkStage : A.ε < ‖A.g j‖ := by
      simpa [hε] using hGradPos j
    have hyPos : 0 < ‖A.g (j + 1) - A.g j‖ := by
      exact norm_pos_iff.mpr (A.secant_ne_zero hkStage)
    -- Divide the eventual pointwise tail inequality by the positive secant norm.
    exact (le_div_iff₀ hyPos).2 hRatioPoint
  have hTailRatioLower :
      R * ((N + 1 - K : ℕ) : ℝ) ≤ Finset.sum tail ratio := by
    have hConstLe :
        Finset.sum tail (fun _ ↦ R) ≤ Finset.sum tail ratio := by
      exact Finset.sum_le_sum fun j hj ↦ hTailPoint j hj
    -- Repackage the constant tail lower bound using the cardinality of `Ico`.
    simpa [tail, Nat.card_Ico, hKprefix, mul_comm, mul_left_comm, mul_assoc] using hConstLe
  have hBudgetGrowth :
      Matrix.trace (A.matrix 0) + (N + 1) / m ≤ budgetSlope * (N + 1) := by
    have hOneLe : (1 : ℝ) ≤ (N + 1 : ℕ) := by
      exact_mod_cast Nat.succ_le_succ (Nat.zero_le N)
    have hTraceScale : trace0 ≤ trace0 * (N + 1 : ℕ) := by
      dsimp [trace0]
      nlinarith
    -- Replace the fixed trace term by a linear envelope so the remaining arithmetic is affine.
    calc
      Matrix.trace (A.matrix 0) + (N + 1) / m
          ≤ trace0 * (N + 1 : ℕ) + (N + 1) / m := by
              dsimp [trace0]
              linarith
      _ = budgetSlope * (N + 1) := by
            dsimp [budgetSlope, trace0]
            norm_num [Nat.cast_add]
            ring
  have hTailLowerBound :
      (R * ((N + 1 - K : ℕ) : ℝ)) ^ (2 : ℕ) /
          (Matrix.trace (A.matrix 0) + (N + 1) / m) ≤
        Finset.sum (Finset.range (N + 1)) prefixTerm := by
    have hTailSumNonneg : 0 ≤ Finset.sum tail ratio := by
      refine Finset.sum_nonneg ?_
      intro j hj
      exact div_nonneg (norm_nonneg _) (norm_nonneg _)
    have hTailSq :
        (R * ((N + 1 - K : ℕ) : ℝ)) ^ (2 : ℕ) ≤
          (Finset.sum tail ratio) ^ (2 : ℕ) := by
      have hTailConstNonneg : 0 ≤ R * ((N + 1 - K : ℕ) : ℝ) := by
        positivity
      nlinarith [hTailRatioLower, hTailSumNonneg, hTailConstNonneg]
    have hTailDiv :
        (R * ((N + 1 - K : ℕ) : ℝ)) ^ (2 : ℕ) /
            (Matrix.trace (A.matrix 0) + (N + 1) / m) ≤
          (Finset.sum tail ratio) ^ (2 : ℕ) /
            (Matrix.trace (A.matrix 0) + (N + 1) / m) := by
      exact div_le_div_of_nonneg_right hTailSq (by positivity)
    exact hTailDiv.trans <|
      dfpPartialReciprocal_tail_lower_bound
        f D A hExactLineSearch hε h_assumption hm hLower hKprefix hGenerated hGradPos
  have hHalfTail :
      ((N + 1 - K : ℕ) : ℝ) ≥ (N + 1 : ℝ) / 2 := by
    have hKhalf : (K : ℝ) ≤ (N + 1 : ℝ) / 2 := by
      have hCast : (2 * K : ℕ) ≤ N + 1 := le_trans hN2K (Nat.le_succ _)
      have hCastReal : (2 * K : ℝ) ≤ (N + 1 : ℝ) := by
        exact_mod_cast hCast
      nlinarith
    have hSub :
        ((N + 1 - K : ℕ) : ℝ) = (N + 1 : ℝ) - K := by
      rw [Nat.cast_sub hKprefix]
      norm_num [Nat.cast_add]
    nlinarith
  have hModelLower :
      ((R * ((N + 1 : ℝ) / 2)) ^ (2 : ℕ)) / (budgetSlope * (N + 1)) ≤
        (R * ((N + 1 - K : ℕ) : ℝ)) ^ (2 : ℕ) /
          (Matrix.trace (A.matrix 0) + (N + 1) / m) := by
    have hNum :
        (R * ((N + 1 : ℝ) / 2)) ^ (2 : ℕ) ≤
          (R * ((N + 1 - K : ℕ) : ℝ)) ^ (2 : ℕ) := by
      have hMul :
          R * ((N + 1 : ℝ) / 2) ≤ R * ((N + 1 - K : ℕ) : ℝ) := by
        exact mul_le_mul_of_nonneg_left hHalfTail hR.le
      have hHalfNonneg : 0 ≤ R * ((N + 1 : ℝ) / 2) := by positivity
      have hTailNonneg : 0 ≤ R * ((N + 1 - K : ℕ) : ℝ) := by positivity
      nlinarith
    have hLeft :
        ((R * ((N + 1 : ℝ) / 2)) ^ (2 : ℕ)) / (budgetSlope * (N + 1)) ≤
          ((R * ((N + 1 - K : ℕ) : ℝ)) ^ (2 : ℕ)) / (budgetSlope * (N + 1)) := by
      exact div_le_div_of_nonneg_right hNum (by positivity)
    have hRight :
        ((R * ((N + 1 - K : ℕ) : ℝ)) ^ (2 : ℕ)) / (budgetSlope * (N + 1)) ≤
          ((R * ((N + 1 - K : ℕ) : ℝ)) ^ (2 : ℕ)) /
            (Matrix.trace (A.matrix 0) + (N + 1) / m) := by
      exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hBudgetGrowth
    exact hLeft.trans hRight
  let coeff : ℝ := R ^ (2 : ℕ) / (4 * budgetSlope)
  have hCoeffEq :
      coeff * (N + 1 : ℝ) =
        ((R * ((N + 1 : ℝ) / 2)) ^ (2 : ℕ)) / (budgetSlope * (N + 1)) := by
    have hN1Pos : 0 < (N + 1 : ℕ) := by positivity
    have hBudgetSlopeNe : budgetSlope ≠ 0 := hBudgetSlopePos.ne'
    dsimp [coeff]
    field_simp [hBudgetSlopeNe, hN1Pos.ne']
    ring
  have hCoeffGt : M + 1 < coeff := by
    have hBudgetSlopeNe : budgetSlope ≠ 0 := hBudgetSlopePos.ne'
    dsimp [coeff, R]
    field_simp [hBudgetSlopeNe]
    nlinarith
  have hC_lt : C < (N + 1 : ℝ) := by
    have hNCle : NC ≤ N := le_trans (le_max_right K NC) hTailThreshold
    have hNCle' : (NC : ℝ) ≤ N + 1 := by
      exact_mod_cast (Nat.le_trans hNCle (Nat.le_succ N))
    linarith
  have hAffine :
      C + M * (N + 1) < coeff * (N + 1 : ℝ) := by
    have hCoeffMul :
        (M + 1) * (N + 1 : ℝ) < coeff * (N + 1 : ℝ) := by
      exact mul_lt_mul_of_pos_right hCoeffGt (by positivity)
    have hBudgetLinear :
        C + M * (N + 1 : ℝ) < (M + 1) * (N + 1 : ℝ) := by
      calc
        C + M * (N + 1 : ℝ) < (N + 1 : ℝ) + M * (N + 1 : ℝ) := by
            linarith
        _ = (M + 1) * (N + 1 : ℝ) := by
            ring
    -- Once the coefficient beats `M + 1`, it absorbs both the affine budget and the fixed `C`.
    exact lt_trans hBudgetLinear hCoeffMul
  -- The tail lower bound grows faster than the affine budget, so the full reciprocal prefix sum
  -- eventually dominates `C + M * (N + 1)`.
  calc
    C + M * (N + 1) < coeff * (N + 1 : ℝ) := hAffine
    _ = ((R * ((N + 1 : ℝ) / 2)) ^ (2 : ℕ)) / (budgetSlope * (N + 1)) := hCoeffEq
    _ ≤ (R * ((N + 1 - K : ℕ) : ℝ)) ^ (2 : ℕ) /
          (Matrix.trace (A.matrix 0) + (N + 1) / m) := hModelLower
    _ ≤ Finset.sum (Finset.range (N + 1)) prefixTerm := hTailLowerBound

/-- Helper for Chapter05 Theorem 5.3.5: once `‖A.g k‖ → 0`, strong monotonicity of `gradient f`
on the Chapter 5 level set forces the DFP iterates `A k` to converge to the minimizer `xStar`. -/
lemma tendsto_to_minimizer_of_gradientNorm_tendsto_zero
    {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (D : Set (EuclideanSpace ℝ (Fin n)))
    (A : DfpMethod f)
    (hExactLineSearch : A.toGeneralQuasiNewtonMethod.HasExactLineSearchOnNonnegativeRay)
    (hε : A.ε = 0)
    (h_assumption : HasQuasiNewtonGlobalConvergenceAssumptions D f A.x0)
    (xStar : EuclideanSpace ℝ (Fin n))
    (hxStar : IsMinOn f (quasiNewtonLevelSet f A.x0) xStar)
    (hGradNorm : Tendsto (fun k ↦ ‖A.g k‖) atTop (nhds 0)) :
    Tendsto A atTop (nhds xStar) := by
  obtain ⟨cDist, hcDist, hSubopt⟩ :=
    suboptimalityControlsDistanceSq f D A h_assumption xStar hxStar
  obtain ⟨cGrad, hcGrad, hGradSq⟩ :=
    gradientNormSqLowerBoundOnLevelSet f D A h_assumption xStar hxStar
  have hGradSqZero : Tendsto (fun k ↦ ‖A.g k‖ ^ (2 : ℕ)) atTop (nhds 0) := by
    -- Squaring is continuous at `0`, so the gradient-norm limit upgrades to the squared limit.
    simpa using hGradNorm.pow 2
  have hDistZero :
      Tendsto (fun k ↦ ‖A k - xStar‖) atTop (nhds 0) := by
    have hBound :
        ∀ k : ℕ, (cGrad * cDist) * ‖A k - xStar‖ ^ (2 : ℕ) ≤ ‖A.g k‖ ^ (2 : ℕ) := by
      intro k
      have hLevel : A k ∈ quasiNewtonLevelSet f A.x0 :=
        A.x_mem_levelSet hExactLineSearch hε k
      have hGap : cDist * ‖A k - xStar‖ ^ (2 : ℕ) ≤ f (A k) - f xStar :=
        hSubopt (A k) hLevel
      have hGrad : cGrad * (f (A k) - f xStar) ≤ ‖gradient f (A k)‖ ^ (2 : ℕ) :=
        hGradSq (A k) hLevel
      have hgk : gradient f (A k) = A.g k := by
        exact A.gradient_eq k
      -- Combine the objective-gap lower bound and the PL inequality before rewriting the ambient
      -- gradient to the stored DFP gradient.
      have hBoth : cGrad * cDist * ‖A k - xStar‖ ^ (2 : ℕ) ≤ ‖gradient f (A k)‖ ^ (2 : ℕ) := by
        nlinarith [hGap, hGrad]
      simpa [hgk, mul_assoc] using hBoth
    exact
      tendsto_zero_of_mul_sq_le_of_tendsto_zero
        (a := cGrad * cDist)
        (by positivity)
        hBound
        hGradSqZero
  -- Vanishing distance to `xStar` is exactly convergence of the iterate sequence.
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa using hDistZero

/-- Chapter05 Theorem 5.3.5: suppose `f` satisfies Chapter05 Assumption 5.3.1. Then, for a
source-facing DFP method `A` with exact line search on the nonnegative ray and zero stopping
tolerance, the iterate sequence converges to the given minimizer `xStar` of `f` on the Chapter 5
level set `quasiNewtonLevelSet f A.x0`. The exact-line-search property is carried by the
canonical owner `A.toGeneralQuasiNewtonMethod.HasExactLineSearchOnNonnegativeRay`, and the
post-termination frozen-tail convention is already primitive owner data on
`GeneralQuasiNewtonMethod`, so no extra theorem-local bridge hypothesis is needed. The
secant-curvature facts needed by the DFP positivity machinery are still derived from the Chapter 5
assumption package rather than stored as extra run data. -/
theorem dfpWithExactLineSearch_tendsto_to_minimizer
    {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (D : Set (EuclideanSpace ℝ (Fin n)))
    (A : DfpMethod f)
    (hExactLineSearch : A.toGeneralQuasiNewtonMethod.HasExactLineSearchOnNonnegativeRay)
    (hε : A.ε = 0)
    (h_assumption : HasQuasiNewtonGlobalConvergenceAssumptions D f A.x0)
    (xStar : EuclideanSpace ℝ (Fin n))
    (hxStar : IsMinOn f (quasiNewtonLevelSet f A.x0) xStar) :
    Tendsto A atTop (nhds xStar) := by
  by_contra hNot
  obtain ⟨δ, hδ, hGradLower⟩ :=
    gradientNormLowerBound_of_not_tendsto_to_minimizer
      f D A hExactLineSearch hε h_assumption xStar hxStar hNot
  rcases h_assumption.lower_hessianOn_levelSet with ⟨m, hm, hLower⟩
  rcases h_assumption.upper_hessianOn_levelSet with ⟨M, hM, hUpper⟩
  have hReciprocalDominates :
      ∀ᶠ N in atTop,
        Matrix.trace (A.hessian 0) + M * (N + 1) <
          Finset.sum (Finset.range (N + 1)) (fun j ↦
            ‖A.g (j + 1)‖ ^ (2 : ℕ) /
              dotProduct (A.g (j + 1))
                (Matrix.toEuclideanLin (A.matrix j) (A.g (j + 1)))) := by
    -- Route correction: spend the reciprocal-growth lemma directly at `C = trace(H₀)`.
    exact
      dfpPartialReciprocalSum_dominatesAffineBudget_of_gradientLowerBound
        f D A hExactLineSearch hε h_assumption hm hM hδ hLower hGradLower
        (Matrix.trace (A.hessian 0))
  rcases (eventually_atTop.1 hReciprocalDominates) with ⟨N, hTailDominates⟩
  have hGradPos : ∀ k : ℕ, 0 < ‖A.g k‖ := fun k ↦ lt_of_lt_of_le hδ (hGradLower k)
  have hkGenerated : A.ε < ‖A.g N‖ := by
    simpa [hε] using hGradPos N
  have hGenerated : A.GeneratedThrough (N + 1) :=
    A.generatedThrough hExactLineSearch hε h_assumption hkGenerated
  let qTerminal : ℝ :=
    dotProduct (A.g (N + 1))
      (Matrix.toEuclideanLin (A.matrix (N + 1)) (A.g (N + 1)))
  have hTraceUpper :
      Matrix.trace (A.hessian (N + 1)) ≤
        Matrix.trace (A.hessian 0) + M * (N + 1) +
          ‖A.g (N + 1)‖ ^ (2 : ℕ) / qTerminal -
          Finset.sum (Finset.range (N + 1)) (fun j ↦
            ‖A.g (j + 1)‖ ^ (2 : ℕ) /
              dotProduct (A.g (j + 1))
                (Matrix.toEuclideanLin (A.matrix j) (A.g (j + 1)))) := by
    -- Telescope the Hessian-side trace only after freezing the generated prefix and the terminal
    -- gradient positivity.
    simpa [qTerminal] using
      dfpHessianTrace_prefix_le_initial_add_upperBudget_sub_partialReciprocal
        f D A hExactLineSearch hε h_assumption hm hM hLower hUpper hGenerated (hGradPos (N + 1))
  have hTraceLt :
      Matrix.trace (A.hessian (N + 1)) <
        ‖A.g (N + 1)‖ ^ (2 : ℕ) / qTerminal := by
    linarith [hTraceUpper, hTailDominates N (le_rfl)]
  have hMatrixPosDef : (A.matrix (N + 1)).PosDef :=
    dfpMethod_matrix_posDef_local A hGenerated
  have hHessianPosDef : (A.hessian (N + 1)).PosDef := by
    rw [GeneralQuasiNewtonMethod.hessian]
    simpa using hMatrixPosDef.inv
  have hDet : IsUnit (A.matrix (N + 1)).det := by
    exact isUnit_iff_ne_zero.mpr (ne_of_gt hMatrixPosDef.det_pos)
  have hqTerminalPos : 0 < qTerminal := by
    exact dotProductToEuclideanLin_pos_of_posDef hMatrixPosDef (norm_pos_iff.mp (hGradPos (N + 1)))
  have hRayleigh :
      ‖A.g (N + 1)‖ ^ (2 : ℕ) ≤ Matrix.trace (A.hessian (N + 1)) * qTerminal := by
    -- The positive-definite trace-vs-quadratic estimate supplies the opposite inequality.
    simpa [qTerminal, GeneralQuasiNewtonMethod.hessian, Matrix.nonsing_inv_nonsing_inv _ hDet] using
      normSq_le_trace_mul_inverseQuadratic_of_posDef
        (B := A.hessian (N + 1)) hHessianPosDef (A.g (N + 1))
  have hTermLeTrace :
      ‖A.g (N + 1)‖ ^ (2 : ℕ) / qTerminal ≤ Matrix.trace (A.hessian (N + 1)) := by
    exact (div_le_iff₀ hqTerminalPos).2 (by simpa [mul_comm, mul_left_comm, mul_assoc] using hRayleigh)
  linarith

/-- If the comparison point `xStar` is already a global minimizer of `f`, then it is in
particular a minimizer on the Chapter 5 level set `quasiNewtonLevelSet f A.x0`, so the
exact-line-search DFP iterate sequence `A` converges to `xStar` as well. -/
theorem dfpWithExactLineSearch_tendsto_to_globalMinimizer
    {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (D : Set (EuclideanSpace ℝ (Fin n)))
    (A : DfpMethod f)
    (hExactLineSearch : A.toGeneralQuasiNewtonMethod.HasExactLineSearchOnNonnegativeRay)
    (hε : A.ε = 0)
    (h_assumption : HasQuasiNewtonGlobalConvergenceAssumptions D f A.x0)
    (xStar : EuclideanSpace ℝ (Fin n)) (hxStar : IsMinOn f Set.univ xStar) :
    Tendsto A atTop (nhds xStar) := by
  exact dfpWithExactLineSearch_tendsto_to_minimizer
    f D A hExactLineSearch hε h_assumption xStar <|
    hxStar.on_subset (Set.subset_univ _)

end Chapter05Theorem535
