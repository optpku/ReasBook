/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter04.Theorem_4_1_3
import SunYuanOptimizationTheoryMethods.Chapter05.Algorithm_5_5_3
import SunYuanOptimizationTheoryMethods.Chapter05.Exercise_5_9
import SunYuanOptimizationTheoryMethods.Chapter05.Theorem_5_1_2
import SunYuanOptimizationTheoryMethods.Chapter05.Theorem_5_2_2
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.LinearAlgebra.Matrix.PosDef

open scoped BigOperators

noncomputable section

-- Domain sampling for this file:
-- * primary domain: exact-line-search self-scaling variable-metric runs on Euclidean quadratic
--   objectives;
-- * sampled same-domain owners in the minimal closure:
--   `GeneralQuasiNewtonMethod`,
--   `quadraticObjective`,
--   `ssvmInverseUpdate`, and
--   `DfpMethod.IsExactLineSearchOnQuadratic`;
-- * best owner abstraction: direct source-facing SSVM theorem hypotheses over the canonical
--   quasi-Newton run owner;
-- * primitive data already owned upstream: the quasi-Newton run data and the concrete SSVM
--   inverse update;
-- * derived API kept here: only the three source-facing theorems, while the
--   eigenvalue product in `(5.5.22)` is stated directly through the canonical finite interval
--   product on `Finset.Icc`.

section

variable {n : ℕ}

/-- Helper for Theorem 5.5.4: scaling the current inverse matrix and then setting
`γ = 1` reproduces the unscaled SSVM update with scaling parameter `γ`. -/
lemma ssvmInverseUpdate_one_eq_scaled
    (H : Matrix (Fin n) (Fin n) ℝ)
    (s y : EuclideanSpace ℝ (Fin n)) (φ γ : ℝ) :
    ssvmInverseUpdate (γ • H) s y φ 1 = ssvmInverseUpdate H s y φ γ := by
  -- Route correction: normalize the general `γ` update to the already packaged `γ = 1` case.
  by_cases hγ : γ = 0
  · subst hγ
    ext i j
    simp [ssvmInverseUpdate_eq, ssvmCorrectionVector, Broyden.selfScalingCorrection]
  · ext i j
    simp [ssvmInverseUpdate_eq, ssvmCorrectionVector, Broyden.selfScalingCorrection, Matrix.smul_mulVec, smul_smul, hγ]
    field_simp [hγ]

/-- Positive-definiteness clause for Chapter05 Theorem 5.5.4:
if `H` is positive definite, `dotProduct s y > 0`, `φ ≥ 0`,
and `γ > 0`, then the SSVM update `ssvmInverseUpdate H s y φ γ` is positive definite. -/
theorem ssvmInverseUpdate_posDef
    (H : Matrix (Fin n) (Fin n) ℝ) (hH : H.PosDef)
    (s y : EuclideanSpace ℝ (Fin n)) (φ γ : ℝ)
    (hφ : 0 ≤ φ) (hγ : 0 < γ) (hsy : 0 < dotProduct s y) :
    (ssvmInverseUpdate H s y φ γ).PosDef := by
  have hScaledPos : (γ • H).PosDef := hH.smul hγ
  have hsy_ne : dotProduct s y ≠ 0 := ne_of_gt hsy
  have hy : y ≠ 0 := right_ne_zero_of_dotProduct_ne_zero hsy_ne
  have hyLp : y.ofLp ≠ 0 := by
    simpa using hy
  have hyHyPos : 0 < dotProduct y ((γ • H).mulVec y) := by
    -- Positive definiteness of the scaled matrix supplies the Broyden denominator.
    simpa using hScaledPos.dotProduct_mulVec_pos hyLp
  have hScaledSymm : (γ • H).IsSymm := by
    simpa [Matrix.isHermitian_iff_isSymm] using hScaledPos.isHermitian
  -- Reduce the general `γ` case to the already-packaged `γ = 1` Broyden update.
  rw [← ssvmInverseUpdate_one_eq_scaled H s y φ γ]
  rw [ssvmInverseUpdate_gamma_one_eq_broydenClassInverseUpdate
    (H := γ • H) hScaledSymm s y φ hyHyPos.ne']
  exact
    broydenClassInverseUpdate_posDef_of_nonnegativeParameter
      (γ • H) hScaledPos s y φ hφ hsy

/-- Helper for Theorem 5.5.4: exact line search along the recorded quasi-Newton
direction reparameterizes to exact line search along the realized displacement with step
length `1`. -/
lemma realizedStepExactLineSearchOnRay
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (A : GeneralQuasiNewtonMethod f)
    (hLineSearch : A.HasExactLineSearchOnNonnegativeRay)
    (k : ℕ) :
    IsExactLineSearchStepOnNonnegativeRay f (A k) (A (k + 1) - A k) 1 := by
  by_cases hTerm : A.terminatedAt k
  · rw [isExactLineSearchStepOnNonnegativeRay_iff]
    constructor
    · norm_num
    -- After termination the iterate is frozen, so the realized-step profile is constant.
    intro α hα
    have hx : A (k + 1) = A k := A.x_eq_succ_of_terminatedAt hTerm
    simp [hx, LineSearch.profile_apply]
  · have hNotStopped : A.ε < ‖A.g k‖ := lt_of_not_ge hTerm
    have hAlphaPos : 0 < A.α k := (A.stepSpec hNotStopped).2.1
    have hStep : A (k + 1) - A k = A.α k • A.d k := by
      have hUpdate : A (k + 1) = A k + A.α k • A.d k := (A.stepSpec hNotStopped).2.2.1
      -- Rewrite the realized displacement through the accepted step once.
      calc
        A (k + 1) - A k = (A k + A.α k • A.d k) - A k := by
          rw [hUpdate]
        _ = A.α k • A.d k := by
          abel
    rw [isExactLineSearchStepOnNonnegativeRay_iff]
    constructor
    · norm_num
    -- Positive rescaling identifies the source exact minimizer with the unit realized step.
    intro α hα
    have hOpt :
        LineSearch.profile f (A k) (A.d k) (A.α k) ≤
          LineSearch.profile f (A k) (A.d k) (A.α k * α) := by
      exact (isMinOn_iff.mp (hLineSearch.isMinOn k)) _ (mul_nonneg hAlphaPos.le hα)
    simpa [hStep, LineSearch.profile_apply, one_smul, smul_smul, mul_assoc, mul_left_comm,
      mul_comm] using hOpt

/-- Helper for Theorem 5.5.4: exact line search makes the next gradient orthogonal
to the realized displacement `A (k + 1) - A k`. -/
lemma realizedStepGradientOrthogonal
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (A : GeneralQuasiNewtonMethod f)
    (hLineSearch : A.HasExactLineSearchOnNonnegativeRay)
    (k : ℕ) :
    dotProduct (A.g (k + 1)) (A (k + 1) - A k) = 0 := by
  have hDerivZero :
      deriv (LineSearch.profile f (A k) (A (k + 1) - A k)) 1 = 0 := by
    have hRealized :
        IsExactLineSearchStepOnNonnegativeRay f (A k) (A (k + 1) - A k) 1 :=
      realizedStepExactLineSearchOnRay A hLineSearch k
    have hLocalMin :
        IsLocalMin (LineSearch.profile f (A k) (A (k + 1) - A k)) 1 :=
      hRealized.isMinOn.isLocalMin (Ici_mem_nhds (by norm_num : (0 : ℝ) < 1))
    -- The realized step length `1` lies in the interior of the nonnegative ray.
    exact hLocalMin.deriv_eq_zero
  have hGradAt :
      HasGradientAt f (A.g (k + 1)) (A k + (1 : ℝ) • (A (k + 1) - A k)) := by
    -- Rewrite the trace point of the realized-step profile as the next iterate.
    simpa [one_smul, sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using
      A.hasGradientAt (k + 1)
  have hDeriv :
      deriv (LineSearch.profile f (A k) (A (k + 1) - A k)) 1 =
        dotProduct (A.g (k + 1)) (A (k + 1) - A k) := by
    -- The profile derivative is the gradient pairing with the realized displacement.
    simpa [PiLp.inner_apply, dotProduct, mul_comm] using
      hGradAt.deriv_lineSearchObjective_apply
        (x := A k) (d := A (k + 1) - A k) (t := (1 : ℝ))
  rw [hDeriv] at hDerivZero
  exact hDerivZero

section QuadraticSsvmMethod

variable {G : Matrix (Fin n) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin n)} {c : ℝ}

/-- Helper for Theorem 5.5.4: along a quadratic objective, each recorded SSVM secant
is the Hessian action on the corresponding realized step. -/
lemma ssvmQuadraticSecant_eq_hessianStep
    (A : SelfScalingVariableMetricMethod (quadraticObjective G b c))
    (hGsymm : G.IsSymm) (k : ℕ) :
    A.g (k + 1) - A.g k = Matrix.toEuclideanLin G (A (k + 1) - A k) := by
  have hgk1 : A.g (k + 1) = Matrix.toEuclideanLin G (A (k + 1)) + b := by
    -- Identify the recorded gradient at stage `k + 1` with the quadratic gradient formula.
    calc
      A.g (k + 1) = gradient (quadraticObjective G b c) (A (k + 1)) := by
        symm
        exact A.gradient_eq (k + 1)
      _ = Matrix.toEuclideanLin G (A (k + 1)) + b := by
        exact gradient_quadraticObjective G b c hGsymm (A (k + 1))
  have hgk : A.g k = Matrix.toEuclideanLin G (A k) + b := by
    -- The same quadratic gradient identification holds at stage `k`.
    calc
      A.g k = gradient (quadraticObjective G b c) (A k) := by
        symm
        exact A.gradient_eq k
      _ = Matrix.toEuclideanLin G (A k) + b := by
        exact gradient_quadraticObjective G b c hGsymm (A k)
  -- Subtract the two explicit quadratic gradients.
  calc
    A.g (k + 1) - A.g k
        = (Matrix.toEuclideanLin G (A (k + 1)) + b) - (Matrix.toEuclideanLin G (A k) + b) := by
            rw [hgk1, hgk]
    _ = Matrix.toEuclideanLin G (A (k + 1) - A k) := by
          simp

/-- Helper for Theorem 5.5.4: every nonterminal SSVM step is the negative step size
times the current inverse matrix applied to the current gradient. -/
lemma ssvmRealizedStep_eq_negAlpha_matrixGradient
    (A : SelfScalingVariableMetricMethod (quadraticObjective G b c))
    {k : ℕ} (hk : A.ε < ‖A.g k‖) :
    A (k + 1) - A k = -(A.α k) • Matrix.toEuclideanLin (A.matrix k) (A.g k) := by
  rcases A.stepSpec hk with ⟨_, _, hx, _, _, _, _, _, _⟩
  -- Rewrite the realized displacement through the accepted SSVM step once.
  calc
    A (k + 1) - A k = A.α k • A.d k := by
      rw [hx]
      abel
    _ = A.α k • (-(Matrix.toEuclideanLin (A.matrix k) (A.g k))) := by
      rw [A.toGeneralQuasiNewtonMethod.direction_eq_matrix hk]
    _ = -(A.α k) • Matrix.toEuclideanLin (A.matrix k) (A.g k) := by
      simp [smul_neg]

/-- Helper for Theorem 5.5.4: if the fresh SSVM step and curvature correction are both
orthogonal to `z`, then the SSVM update acts on `z` by the scaled old matrix alone. -/
lemma ssvmInverseUpdate_apply_of_crossOrthogonal
    (H : Matrix (Fin n) (Fin n) ℝ) (hH : H.IsSymm)
    (s y z : EuclideanSpace ℝ (Fin n)) (φ γ : ℝ)
    (hsz : dotProduct s z = 0)
    (hyHz : dotProduct y (Matrix.toEuclideanLin H z) = 0) :
    Matrix.toEuclideanLin (ssvmInverseUpdate H s y φ γ) z =
      γ • Matrix.toEuclideanLin H z := by
  have hyHz' : dotProduct y (H.mulVec z) = 0 := by
    simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply] using hyHz
  have hHyz :
      dotProduct (Matrix.toEuclideanLin H y) z = 0 := by
    -- Move the symmetric matrix action to the opposite slot once before expanding the
    -- correction vector.
    rw [dotProduct_toEuclideanLin_of_isSymm hH y z]
    exact hyHz
  have hCorrectionDot :
      dotProduct (ssvmCorrectionVector H s y) z = 0 := by
    -- The correction direction is orthogonal to `z` because both of its two summands are.
    have hsTerm : dotProduct ((dotProduct s y)⁻¹ • s) z = 0 := by
      have hsTerm' :
          dotProduct ((dotProduct s y)⁻¹ • s) z =
            (dotProduct s y)⁻¹ * dotProduct s z := by
        simpa [dotProduct] using
          smul_dotProduct ((dotProduct s y)⁻¹) s.ofLp z.ofLp
      rw [hsTerm', hsz]
      ring
    have hyTerm :
        dotProduct
          ((dotProduct y (H.mulVec y))⁻¹ • Matrix.toEuclideanLin H y)
          z = 0 := by
      have hyTerm' :
          dotProduct (((dotProduct y (H.mulVec y))⁻¹ • Matrix.toEuclideanLin H y)) z =
            (dotProduct y (H.mulVec y))⁻¹ *
              dotProduct (Matrix.toEuclideanLin H y) z := by
        simpa [dotProduct] using
          smul_dotProduct
            ((dotProduct y (H.mulVec y))⁻¹)
            ((Matrix.toEuclideanLin H y).ofLp)
            z.ofLp
      rw [hyTerm', hHyz]
      ring
    have hSplit :
        dotProduct (ssvmCorrectionVector H s y) z
          =
            dotProduct ((dotProduct s y)⁻¹ • s) z
              - dotProduct (((dotProduct y (H.mulVec y))⁻¹ • Matrix.toEuclideanLin H y)) z := by
      simpa [ssvmCorrectionVector_eq, dotProduct] using
        sub_dotProduct
          (((dotProduct s y)⁻¹ • s).ofLp)
          ((((dotProduct y (H.mulVec y))⁻¹) • Matrix.toEuclideanLin H y).ofLp)
          z.ofLp
    calc
      dotProduct (ssvmCorrectionVector H s y) z
          =
            dotProduct ((dotProduct s y)⁻¹ • s) z
              - dotProduct (((dotProduct y (H.mulVec y))⁻¹ • Matrix.toEuclideanLin H y)) z := hSplit
      _ = 0 - 0 := by
            rw [hsTerm, hyTerm]
      _ = 0 := by
            ring
  have hDfp :
      (dfpInverseUpdate H s y).mulVec z = H.mulVec z := by
    have hHy :
        dotProduct (H.mulVec y) z = dotProduct y (H.mulVec z) := by
      simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply] using
        dotProduct_toEuclideanLin_of_isSymm hH y z
    have hSecantTerm :
        (((dotProduct s y)⁻¹ • Matrix.vecMulVec s s).mulVec z) = 0 := by
      ext i
      simp [Matrix.smul_mulVec, Matrix.vecMulVec_mulVec, hsz]
    have hCurvatureTerm :
        (((dotProduct y (H.mulVec y))⁻¹ •
            Matrix.vecMulVec (H.mulVec y) (H.mulVec y)).mulVec z) = 0 := by
      ext i
      simp [Matrix.smul_mulVec, Matrix.vecMulVec_mulVec, hyHz', hHy]
    -- Expand the DFP update once and kill both rank-one corrections with the cross-orthogonality
    -- hypotheses.
    calc
      (dfpInverseUpdate H s y).mulVec z
          = H.mulVec z
              + ((dotProduct s y)⁻¹ • Matrix.vecMulVec s s).mulVec z
              - ((dotProduct y (H.mulVec y))⁻¹ •
                  Matrix.vecMulVec (H.mulVec y) (H.mulVec y)).mulVec z := by
                    simp [dfpInverseUpdate, sub_eq_add_neg, Matrix.add_mulVec, Matrix.neg_mulVec]
      _ = H.mulVec z + 0 - 0 := by
            rw [hSecantTerm, hCurvatureTerm]
      _ = H.mulVec z := by
            abel
  have hMul :
      (ssvmInverseUpdate H s y φ γ).mulVec z = γ • H.mulVec z := by
    -- Expand the SSVM update once and kill the two rank-one corrections by the orthogonality
    -- facts proved above.
    calc
      (ssvmInverseUpdate H s y φ γ).mulVec z
          =
            (γ •
              (dfpInverseUpdate H s y
                + (φ * dotProduct y (H.mulVec y)) •
                    Matrix.vecMulVec
                      (ssvmCorrectionVector H s y)
                      (ssvmCorrectionVector H s y))
              + ((1 - γ) * (dotProduct s y)⁻¹) • Matrix.vecMulVec s s).mulVec z := by
                rw [ssvmInverseUpdate_eq_dfpInverseUpdate_add]
      _ =
          γ •
            ((dfpInverseUpdate H s y).mulVec z
              + ((φ * dotProduct y (H.mulVec y)) •
                  Matrix.vecMulVec
                    (ssvmCorrectionVector H s y)
                    (ssvmCorrectionVector H s y)).mulVec z)
            + (((1 - γ) * (dotProduct s y)⁻¹) • Matrix.vecMulVec s s).mulVec z := by
              simp [Matrix.add_mulVec, Matrix.smul_mulVec]
      _ = γ • (H.mulVec z + 0) + 0 := by
            simp [hDfp, Matrix.smul_mulVec, Matrix.vecMulVec_mulVec, hCorrectionDot, hsz]
      _ = γ • H.mulVec z := by
            abel
  -- Return from the `mulVec` layer to the Euclidean-linear-map spelling only at the boundary.
  simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply] using congrArg (WithLp.toLp 2) hMul

/-- Helper for Theorem 5.5.4: every generated SSVM matrix remains positive definite. -/
lemma ssvmMethod_matrixPosDef
    (A : SelfScalingVariableMetricMethod (quadraticObjective G b c))
    (hMatrix0PosDef : A.matrix0.PosDef)
    (hExactLineSearch : A.toGeneralQuasiNewtonMethod.HasExactLineSearchOnNonnegativeRay)
    {N k : ℕ}
    (hGenerated : A.toGeneralQuasiNewtonMethod.GeneratedThrough N)
    (hk : k ≤ N) :
    (A.matrix k).PosDef := by
  induction k with
  | zero =>
      simpa using hMatrix0PosDef
  | succ k ih =>
      have hPrev : (A.matrix k).PosDef := ih (Nat.le_of_succ_le hk)
      have hNotStopped : A.ε < ‖A.g k‖ := by
        exact hGenerated k (Nat.lt_of_lt_of_le (Nat.lt_succ_self k) hk)
      have hStepOrth :
          dotProduct (A.g (k + 1)) (A (k + 1) - A k) = 0 :=
        realizedStepGradientOrthogonal
          A.toGeneralQuasiNewtonMethod hExactLineSearch k
      have hStepOrth' :
          dotProduct (A (k + 1) - A k) (A.g (k + 1)) = 0 := by
        simpa [dotProduct_comm] using hStepOrth
      have hStep :
          A (k + 1) - A k = -(A.α k) • Matrix.toEuclideanLin (A.matrix k) (A.g k) :=
        ssvmRealizedStep_eq_negAlpha_matrixGradient (A := A) hNotStopped
      have hSmul :
          dotProduct
              (-(A.α k) • Matrix.toEuclideanLin (A.matrix k) (A.g k))
              (A.g k) =
            -(A.α k) *
              dotProduct (Matrix.toEuclideanLin (A.matrix k) (A.g k)) (A.g k) := by
        simpa [dotProduct] using
          smul_dotProduct
            (-(A.α k))
            ((Matrix.toEuclideanLin (A.matrix k) (A.g k)).ofLp)
            (A.g k).ofLp
      have hNormPos : 0 < ‖A.g k‖ := by
        exact lt_of_le_of_lt A.toGeneralQuasiNewtonMethod.epsilon_nonneg hNotStopped
      have hg_ne : A.g k ≠ 0 := by
        exact norm_ne_zero_iff.mp (ne_of_gt hNormPos)
      have hg_ofLp_ne : (A.g k).ofLp ≠ 0 := by
        simpa using hg_ne
      have hMatrixQuadPos :
          0 < dotProduct (A.g k) ((A.matrix k).mulVec (A.g k)) := by
        simpa using hPrev.dotProduct_mulVec_pos hg_ofLp_ne
      have hMulVec :
          ((A.H k) (A.g k)).ofLp =
            (A.matrix k).mulVec (A.g k).ofLp := by
        have hOfLp :
            ((Matrix.toEuclideanLin (A.matrix k)) (A.g k)).ofLp =
              (A.matrix k).mulVec (A.g k).ofLp := by
          simpa [Matrix.toEuclideanLin, Matrix.toLin'_apply] using
            (Matrix.ofLp_toLpLin (p := (2 : ENNReal)) (q := (2 : ENNReal))
              (A.matrix k) (A.g k))
        rw [GeneralQuasiNewtonMethod.matrix_toEuclideanLin A.toGeneralQuasiNewtonMethod k] at hOfLp
        exact hOfLp
      have hCurvEq :
          dotProduct (A (k + 1) - A k) (A.g (k + 1) - A.g k) =
            A.α k * dotProduct (A.g k) ((A.matrix k).mulVec (A.g k)) := by
        calc
          dotProduct (A (k + 1) - A k) (A.g (k + 1) - A.g k)
              = dotProduct (A (k + 1) - A k) (A.g (k + 1)) -
                  dotProduct (A (k + 1) - A k) (A.g k) := by
                    simpa [dotProduct] using
                      dotProduct_sub
                        (A (k + 1) - A k).ofLp
                        (A.g (k + 1)).ofLp
                        (A.g k).ofLp
          _ = 0 - dotProduct (A (k + 1) - A k) (A.g k) := by
                rw [hStepOrth']
          _ =
              0 -
                dotProduct
                  (-(A.α k) • Matrix.toEuclideanLin (A.matrix k) (A.g k))
                  (A.g k) := by
                    rw [hStep]
          _ =
              0 -
                (-(A.α k) *
                  dotProduct (Matrix.toEuclideanLin (A.matrix k) (A.g k)) (A.g k)) := by
                    rw [hSmul]
          _ = A.α k * dotProduct (A.g k) ((A.matrix k).mulVec (A.g k)) := by
                rw [GeneralQuasiNewtonMethod.matrix_toEuclideanLin A.toGeneralQuasiNewtonMethod k,
                  hMulVec]
                simp [dotProduct_comm]
      have hAlphaPos : 0 < A.α k := (A.stepSpec hNotStopped).2.1
      have hCurv :
          0 < dotProduct (A (k + 1) - A k) (A.g (k + 1) - A.g k) := by
        rw [hCurvEq]
        positivity
      have hStoredStep : A.α k • A.d k = A (k + 1) - A k := by
        have hx : A (k + 1) = A k + A.α k • A.d k := (A.stepSpec hNotStopped).2.2.1
        calc
          A.α k • A.d k = (A k + A.α k • A.d k) - A k := by
            abel
          _ = A (k + 1) - A k := by
            rw [hx]
      rw [A.matrix_update_eq hNotStopped, hStoredStep]
      exact
        ssvmInverseUpdate_posDef
          (A.matrix k) hPrev
          (A (k + 1) - A k) (A.g (k + 1) - A.g k)
          A.phi (A.gamma k)
          A.phi_nonneg (A.gamma_pos k hNotStopped) hCurv

/-- Helper for Theorem 5.5.4: every generated SSVM matrix is symmetric because the
preceding helper upgrades it to positive definiteness. -/
lemma ssvmMethod_matrixIsSymm
    (A : SelfScalingVariableMetricMethod (quadraticObjective G b c))
    (hMatrix0PosDef : A.matrix0.PosDef)
    (hExactLineSearch : A.toGeneralQuasiNewtonMethod.HasExactLineSearchOnNonnegativeRay)
    {N k : ℕ}
    (hGenerated : A.toGeneralQuasiNewtonMethod.GeneratedThrough N)
    (hk : k ≤ N) :
    (A.matrix k).IsSymm := by
  have hPos :=
    ssvmMethod_matrixPosDef (A := A) hMatrix0PosDef hExactLineSearch hGenerated hk
  simpa [Matrix.isHermitian_iff_isSymm] using hPos.isHermitian

/-- Helper for Theorem 5.5.4: once the current SSVM matrix is exact on an earlier
secant and the current gradient is orthogonal to the corresponding earlier step, the fresh
realized SSVM step is orthogonal to that earlier secant. -/
lemma ssvmNextStepDotOldSecant_eq_zero
    (A : SelfScalingVariableMetricMethod (quadraticObjective G b c))
    (hMatrix0PosDef : A.matrix0.PosDef)
    (hExactLineSearch : A.toGeneralQuasiNewtonMethod.HasExactLineSearchOnNonnegativeRay)
    {i j : ℕ}
    (hGenerated : A.toGeneralQuasiNewtonMethod.GeneratedThrough (i + 2))
    (_hj : j ≤ i)
    (hHer :
      Matrix.toEuclideanLin (A.matrix (i + 1)) (A.g (j + 1) - A.g j) =
        (Finset.Icc (j + 1) i).prod A.gamma • (A (j + 1) - A j))
    (hOrth : dotProduct (A.g (i + 1)) (A (j + 1) - A j) = 0) :
    dotProduct (A (i + 2) - A (i + 1)) (A.g (j + 1) - A.g j) = 0 := by
  have hk : A.ε < ‖A.g (i + 1)‖ := hGenerated (i + 1) (Nat.lt_succ_self (i + 1))
  have hHsymm : (A.matrix (i + 1)).IsSymm :=
    ssvmMethod_matrixIsSymm
      (A := A) hMatrix0PosDef hExactLineSearch hGenerated (Nat.le_succ (i + 1))
  have hSmul :
      dotProduct (-(A.α (i + 1)) • Matrix.toEuclideanLin (A.matrix (i + 1)) (A.g (i + 1)))
        (A.g (j + 1) - A.g j)
        =
          -(A.α (i + 1)) *
            dotProduct (Matrix.toEuclideanLin (A.matrix (i + 1)) (A.g (i + 1)))
              (A.g (j + 1) - A.g j) := by
    simpa [dotProduct] using
      smul_dotProduct
        (-(A.α (i + 1)))
        ((Matrix.toEuclideanLin (A.matrix (i + 1)) (A.g (i + 1))).ofLp)
        ((A.g (j + 1) - A.g j).ofLp)
  have hSymmDot :
      dotProduct (Matrix.toEuclideanLin (A.matrix (i + 1)) (A.g (i + 1)))
        (A.g (j + 1) - A.g j)
        =
          dotProduct (A.g (i + 1))
            (Matrix.toEuclideanLin (A.matrix (i + 1)) (A.g (j + 1) - A.g j)) :=
    dotProduct_toEuclideanLin_of_isSymm hHsymm (A.g (i + 1)) (A.g (j + 1) - A.g j)
  have hHerDot :
      dotProduct (A.g (i + 1))
        (Matrix.toEuclideanLin (A.matrix (i + 1)) (A.g (j + 1) - A.g j))
        =
          dotProduct (A.g (i + 1))
            ((Finset.Icc (j + 1) i).prod A.gamma • (A (j + 1) - A j)) := by
    simpa [dotProduct] using
      congrArg
        (fun v : Fin n → ℝ ↦ (A.g (i + 1)).ofLp ⬝ᵥ v)
        (congrArg WithLp.ofLp hHer)
  -- Rewrite the fresh step through the current inverse matrix and then move that matrix action
  -- onto the old secant, where the hereditary clause and gradient orthogonality kill the term.
  calc
    dotProduct (A (i + 2) - A (i + 1)) (A.g (j + 1) - A.g j)
        =
          dotProduct (-(A.α (i + 1)) • Matrix.toEuclideanLin (A.matrix (i + 1)) (A.g (i + 1)))
            (A.g (j + 1) - A.g j) := by
              rw [ssvmRealizedStep_eq_negAlpha_matrixGradient (A := A) hk]
    _ =
        -(A.α (i + 1)) *
          dotProduct (Matrix.toEuclideanLin (A.matrix (i + 1)) (A.g (i + 1)))
            (A.g (j + 1) - A.g j) := by
              exact hSmul
    _ =
        -(A.α (i + 1)) *
          dotProduct (A.g (i + 1))
            (Matrix.toEuclideanLin (A.matrix (i + 1)) (A.g (j + 1) - A.g j)) := by
              rw [hSymmDot]
    _ =
        -(A.α (i + 1)) *
          dotProduct (A.g (i + 1))
            ((Finset.Icc (j + 1) i).prod A.gamma • (A (j + 1) - A j)) := by
              rw [hHerDot]
    _ =
        -(A.α (i + 1)) *
          ((Finset.Icc (j + 1) i).prod A.gamma *
            dotProduct (A.g (i + 1)) (A (j + 1) - A j)) := by
              simp [dotProduct_smul, smul_eq_mul]
    _ = -(A.α (i + 1)) * ((Finset.Icc (j + 1) i).prod A.gamma * 0) := by
          rw [hOrth]
    _ = 0 := by
          ring

/-- Helper for Theorem 5.5.4: once the current SSVM matrix is exact on an earlier
secant and the current gradient is orthogonal to the corresponding earlier step, the next step
is `G`-conjugate to that earlier step. -/
lemma ssvmNextStepConjugateOfPrefix
    (A : SelfScalingVariableMetricMethod (quadraticObjective G b c))
    (hGsymm : G.IsSymm)
    (hMatrix0PosDef : A.matrix0.PosDef)
    (hExactLineSearch : A.toGeneralQuasiNewtonMethod.HasExactLineSearchOnNonnegativeRay)
    {i j : ℕ}
    (hGenerated : A.toGeneralQuasiNewtonMethod.GeneratedThrough (i + 2))
    (hj : j ≤ i)
    (hHer :
      Matrix.toEuclideanLin (A.matrix (i + 1)) (A.g (j + 1) - A.g j) =
        (Finset.Icc (j + 1) i).prod A.gamma • (A (j + 1) - A j))
    (hOrth : dotProduct (A.g (i + 1)) (A (j + 1) - A j) = 0) :
    dotProduct (A (i + 2) - A (i + 1))
      (Matrix.toEuclideanLin G (A (j + 1) - A j)) = 0 := by
  have hOldSecantDot :
      dotProduct (A (i + 2) - A (i + 1))
        (Matrix.toEuclideanLin G (A (j + 1) - A j))
        =
          dotProduct (A (i + 2) - A (i + 1)) (A.g (j + 1) - A.g j) := by
    -- Rewrite the older secant once through the quadratic Hessian action before applying the
    -- source-shaped orthogonality lemma.
    simpa [dotProduct] using
      congrArg
        (fun v : Fin n → ℝ ↦ (A (i + 2) - A (i + 1)).ofLp ⬝ᵥ v)
        (congrArg WithLp.ofLp (ssvmQuadraticSecant_eq_hessianStep (A := A) hGsymm j)).symm
  calc
    dotProduct (A (i + 2) - A (i + 1))
      (Matrix.toEuclideanLin G (A (j + 1) - A j))
        = dotProduct (A (i + 2) - A (i + 1)) (A.g (j + 1) - A.g j) := hOldSecantDot
    _ = 0 :=
      ssvmNextStepDotOldSecant_eq_zero
        (A := A) hMatrix0PosDef hExactLineSearch hGenerated hj hHer hOrth

/-- Helper for Theorem 5.5.4: once the fresh SSVM step is `G`-conjugate to an older
step, the fresh secant is orthogonal to that older step as well. -/
lemma ssvmNextSecantDotOldStep_eq_zero
    (A : SelfScalingVariableMetricMethod (quadraticObjective G b c))
    (hGsymm : G.IsSymm)
    {i j : ℕ}
    (hConj :
      dotProduct (A (i + 2) - A (i + 1))
        (Matrix.toEuclideanLin G (A (j + 1) - A j)) = 0) :
    dotProduct (A.g (i + 2) - A.g (i + 1)) (A (j + 1) - A j) = 0 := by
  -- Rewrite the fresh secant through the quadratic Hessian action and then swap `G` across the
  -- Euclidean pairing.
  calc
    dotProduct (A.g (i + 2) - A.g (i + 1)) (A (j + 1) - A j)
        =
          dotProduct (Matrix.toEuclideanLin G (A (i + 2) - A (i + 1))) (A (j + 1) - A j) := by
            rw [ssvmQuadraticSecant_eq_hessianStep (A := A) hGsymm (i + 1)]
    _ =
        dotProduct (A (i + 2) - A (i + 1))
          (Matrix.toEuclideanLin G (A (j + 1) - A j)) := by
            simpa [dotProduct, sub_eq_add_neg] using
              dotProduct_toEuclideanLin_of_isSymm
                hGsymm (A (i + 2) - A (i + 1)) (A (j + 1) - A j)
    _ = 0 := hConj

/-- Helper for Theorem 5.5.4: once the current SSVM matrix is exact on an older
secant and the fresh cross terms against that older secant and step vanish, the next SSVM
matrix acts on the old secant by multiplying the current action by `γ_(i+1)`. -/
lemma ssvmUpdate_apply_of_oldSecantData
    (A : SelfScalingVariableMetricMethod (quadraticObjective G b c))
    {i j : ℕ}
    (hk : A.ε < ‖A.g (i + 1)‖)
    (hHsymm : (A.matrix (i + 1)).IsSymm)
    (hHer :
      Matrix.toEuclideanLin (A.matrix (i + 1)) (A.g (j + 1) - A.g j) =
        (Finset.Icc (j + 1) i).prod A.gamma • (A (j + 1) - A j))
    (hCrossStep :
      dotProduct (A (i + 2) - A (i + 1)) (A.g (j + 1) - A.g j) = 0)
    (hCrossSecant :
      dotProduct (A.g (i + 2) - A.g (i + 1)) (A (j + 1) - A j) = 0) :
    Matrix.toEuclideanLin (A.matrix (i + 2)) (A.g (j + 1) - A.g j) =
      A.gamma (i + 1) • Matrix.toEuclideanLin (A.matrix (i + 1)) (A.g (j + 1) - A.g j) := by
  have hyHz :
      dotProduct (A.g (i + 2) - A.g (i + 1))
        (Matrix.toEuclideanLin (A.matrix (i + 1)) (A.g (j + 1) - A.g j)) = 0 := by
    rw [hHer]
    calc
      dotProduct (A.g (i + 2) - A.g (i + 1))
          ((Finset.Icc (j + 1) i).prod A.gamma • (A (j + 1) - A j))
          =
            (Finset.Icc (j + 1) i).prod A.gamma *
              dotProduct (A.g (i + 2) - A.g (i + 1)) (A (j + 1) - A j) := by
                rw [dotProduct_smul, smul_eq_mul]
      _ = (Finset.Icc (j + 1) i).prod A.gamma * 0 := by
            rw [hCrossSecant]
      _ = 0 := by
            ring
  have hUpdate :
      A.matrix (i + 2) =
        ssvmInverseUpdate
          (A.matrix (i + 1))
          (A (i + 2) - A (i + 1))
          (A.g (i + 2) - A.g (i + 1))
          A.phi (A.gamma (i + 1)) := by
    rw [A.matrix_update_eq hk]
    have hx : A (i + 2) = A (i + 1) + A.α (i + 1) • A.d (i + 1) := (A.stepSpec hk).2.2.1
    congr
    calc
      A.α (i + 1) • A.d (i + 1) = (A (i + 1) + A.α (i + 1) • A.d (i + 1)) - A (i + 1) := by
        abel
      _ = A (i + 2) - A (i + 1) := by
        rw [hx]
  rw [hUpdate]
  exact
    ssvmInverseUpdate_apply_of_crossOrthogonal
      (A.matrix (i + 1)) hHsymm
      (A (i + 2) - A (i + 1))
      (A.g (i + 2) - A.g (i + 1))
      (A.g (j + 1) - A.g j)
      A.phi (A.gamma (i + 1))
      hCrossStep hyHz

/-- Helper for Theorem 5.5.4: if the current SSVM matrix is exact on an older secant
and the current gradient is orthogonal to the corresponding older step, then the next SSVM
matrix is exact on that same secant with the additional scaling factor `γ_(i+1)`. -/
lemma ssvmNextHereditaryOfPrefix
    (A : SelfScalingVariableMetricMethod (quadraticObjective G b c))
    (hGsymm : G.IsSymm)
    (hMatrix0PosDef : A.matrix0.PosDef)
    (hExactLineSearch : A.toGeneralQuasiNewtonMethod.HasExactLineSearchOnNonnegativeRay)
    {i j : ℕ}
    (hGenerated : A.toGeneralQuasiNewtonMethod.GeneratedThrough (i + 2))
    (hj : j ≤ i)
    (hHer :
      Matrix.toEuclideanLin (A.matrix (i + 1)) (A.g (j + 1) - A.g j) =
        (Finset.Icc (j + 1) i).prod A.gamma • (A (j + 1) - A j))
    (hOrth : dotProduct (A.g (i + 1)) (A (j + 1) - A j) = 0) :
    Matrix.toEuclideanLin (A.matrix (i + 2)) (A.g (j + 1) - A.g j) =
      (Finset.Icc (j + 1) (i + 1)).prod A.gamma • (A (j + 1) - A j) := by
  have hk : A.ε < ‖A.g (i + 1)‖ := hGenerated (i + 1) (Nat.lt_succ_self (i + 1))
  have hHsymm : (A.matrix (i + 1)).IsSymm :=
    ssvmMethod_matrixIsSymm
      (A := A) hMatrix0PosDef hExactLineSearch hGenerated (Nat.le_succ (i + 1))
  have hCrossStep :
      dotProduct (A (i + 2) - A (i + 1)) (A.g (j + 1) - A.g j) = 0 :=
    ssvmNextStepDotOldSecant_eq_zero
      (A := A) hMatrix0PosDef hExactLineSearch hGenerated hj hHer hOrth
  have hConj :
      dotProduct (A (i + 2) - A (i + 1))
        (Matrix.toEuclideanLin G (A (j + 1) - A j)) = 0 :=
    ssvmNextStepConjugateOfPrefix
      (A := A) hGsymm hMatrix0PosDef hExactLineSearch hGenerated hj hHer hOrth
  have hCrossSecant :
      dotProduct (A.g (i + 2) - A.g (i + 1)) (A (j + 1) - A j) = 0 :=
    ssvmNextSecantDotOldStep_eq_zero (A := A) hGsymm (i := i) (j := j) hConj
  have hScaled :
      Matrix.toEuclideanLin (A.matrix (i + 2)) (A.g (j + 1) - A.g j) =
        A.gamma (i + 1) • Matrix.toEuclideanLin (A.matrix (i + 1)) (A.g (j + 1) - A.g j) := by
    exact ssvmUpdate_apply_of_oldSecantData (A := A) hk hHsymm hHer hCrossStep hCrossSecant
  calc
    Matrix.toEuclideanLin (A.matrix (i + 2)) (A.g (j + 1) - A.g j)
        = A.gamma (i + 1) • Matrix.toEuclideanLin (A.matrix (i + 1)) (A.g (j + 1) - A.g j) :=
            hScaled
    _ = A.gamma (i + 1) • ((Finset.Icc (j + 1) i).prod A.gamma • (A (j + 1) - A j)) := by
          rw [hHer]
    _ =
        ((Finset.Icc (j + 1) i).prod A.gamma * A.gamma (i + 1)) • (A (j + 1) - A j) := by
          simp [smul_smul, mul_comm]
    _ = (Finset.Icc (j + 1) (i + 1)).prod A.gamma • (A (j + 1) - A j) := by
          rw [Finset.prod_Icc_succ_top (Nat.succ_le_succ hj) A.gamma]

/-- Helper for Theorem 5.5.4: if the current SSVM matrix is exact on an older secant
and the current gradient is orthogonal to the corresponding older step, then the next gradient
is orthogonal to that older step as well. -/
lemma ssvmNextGradientOrthogonal_oldStep
    (A : SelfScalingVariableMetricMethod (quadraticObjective G b c))
    (hGsymm : G.IsSymm)
    (hMatrix0PosDef : A.matrix0.PosDef)
    (hExactLineSearch : A.toGeneralQuasiNewtonMethod.HasExactLineSearchOnNonnegativeRay)
    {i j : ℕ}
    (hGenerated : A.toGeneralQuasiNewtonMethod.GeneratedThrough (i + 2))
    (hj : j ≤ i)
    (hHer :
      Matrix.toEuclideanLin (A.matrix (i + 1)) (A.g (j + 1) - A.g j) =
        (Finset.Icc (j + 1) i).prod A.gamma • (A (j + 1) - A j))
    (hOrth : dotProduct (A.g (i + 1)) (A (j + 1) - A j) = 0) :
    dotProduct (A.g (i + 2)) (A (j + 1) - A j) = 0 := by
  have hConj :
      dotProduct (A (i + 2) - A (i + 1))
        (Matrix.toEuclideanLin G (A (j + 1) - A j)) = 0 :=
    ssvmNextStepConjugateOfPrefix
      (A := A) hGsymm hMatrix0PosDef hExactLineSearch hGenerated hj hHer hOrth
  have hCrossSecant :
      dotProduct (A.g (i + 2) - A.g (i + 1)) (A (j + 1) - A j) = 0 :=
    ssvmNextSecantDotOldStep_eq_zero (A := A) hGsymm (i := i) (j := j) hConj
  have hSecantSplit :
      dotProduct (A.g (i + 2) - A.g (i + 1)) (A (j + 1) - A j)
        =
          dotProduct (A.g (i + 2)) (A (j + 1) - A j) -
            dotProduct (A.g (i + 1)) (A (j + 1) - A j) := by
    simpa [dotProduct] using
      sub_dotProduct
        (A.g (i + 2)).ofLp
        (A.g (i + 1)).ofLp
        (A (j + 1) - A j).ofLp
  rw [hSecantSplit, hOrth] at hCrossSecant
  simpa using hCrossSecant

/-- Chapter05 Theorem 5.5.4: the generated SSVM prefix carries the coupled textbook
invariants consisting of hereditary secant exactness, pairwise `G`-conjugacy of the steps, and
orthogonality of each current gradient to every earlier realized step. -/
lemma ssvmPrefixInvariants
    (A : SelfScalingVariableMetricMethod (quadraticObjective G b c))
    (hGsymm : G.IsSymm)
    (hMatrix0PosDef : A.matrix0.PosDef)
    (hExactLineSearch : A.toGeneralQuasiNewtonMethod.HasExactLineSearchOnNonnegativeRay)
    {m : ℕ}
    (hGenerated : A.toGeneralQuasiNewtonMethod.GeneratedThrough (m + 1)) :
    (∀ ⦃i j : ℕ⦄, i ≤ m → j ≤ i →
      Matrix.toEuclideanLin (A.matrix (i + 1)) (A.g (j + 1) - A.g j) =
        (Finset.Icc (j + 1) i).prod A.gamma • (A (j + 1) - A j)) ∧
    (∀ ⦃i j : ℕ⦄, i ≤ m → j < i →
      dotProduct (A (i + 1) - A i)
        (Matrix.toEuclideanLin G (A (j + 1) - A j)) = 0) ∧
    (∀ ⦃i j : ℕ⦄, i ≤ m → j ≤ i →
      dotProduct (A.g (i + 1)) (A (j + 1) - A j) = 0) := by
  induction m with
  | zero =>
      have hk : A.ε < ‖A.g 0‖ := hGenerated 0 (Nat.lt_succ_self 0)
      refine ⟨?_, ?_, ?_⟩
      · intro i j hi hj
        have hi0 : i = 0 := Nat.eq_zero_of_le_zero hi
        have hj0 : j = 0 := Nat.eq_zero_of_le_zero (hi0 ▸ hj)
        subst i
        subst j
        have hStepQN :
            satisfiesQuasiNewtonEquation
              (A.H 1)
              (A.g 1 - A.g 0)
              (A 1 - A 0) :=
          (A.stepSpec hk).2.2.2.1
        have hQN :
            satisfiesQuasiNewtonEquation
              (A.matrix 1).toEuclideanLin
              (A.g 1 - A.g 0)
              (A 1 - A 0) := by
          simpa using hStepQN
        simpa [satisfiesQuasiNewtonEquation] using hQN
      · intro i j hi hj
        have hi0 : i = 0 := Nat.eq_zero_of_le_zero hi
        subst i
        exact (Nat.not_lt_zero _ hj).elim
      · intro i j hi hj
        have hi0 : i = 0 := Nat.eq_zero_of_le_zero hi
        have hj0 : j = 0 := Nat.eq_zero_of_le_zero (hi0 ▸ hj)
        subst i
        subst j
        simpa using
          realizedStepGradientOrthogonal
            A.toGeneralQuasiNewtonMethod hExactLineSearch 0
  | succ m ih =>
      have hPrefixGen : A.toGeneralQuasiNewtonMethod.GeneratedThrough (m + 1) := by
        intro i hi
        exact hGenerated i (lt_trans hi (Nat.lt_succ_self (m + 1)))
      have hPrefix := ih hPrefixGen
      have hk : A.ε < ‖A.g (m + 1)‖ := hGenerated (m + 1) (Nat.lt_succ_self (m + 1))
      refine ⟨?_, ?_, ?_⟩
      · intro i j hi hj
        rcases Nat.eq_or_lt_of_le hi with rfl | hi'
        · rcases Nat.eq_or_lt_of_le hj with rfl | hj'
          · have hStepQN :
                satisfiesQuasiNewtonEquation
                  (A.H (m + 2))
                  (A.g (m + 2) - A.g (m + 1))
                  (A (m + 2) - A (m + 1)) :=
              (A.stepSpec hk).2.2.2.1
            have hQN :
                satisfiesQuasiNewtonEquation
                  (A.matrix (m + 2)).toEuclideanLin
                  (A.g (m + 2) - A.g (m + 1))
                  (A (m + 2) - A (m + 1)) := by
              simpa using hStepQN
            simpa [satisfiesQuasiNewtonEquation] using hQN
          · have hjm : j ≤ m := Nat.le_of_lt_succ hj'
            have hHerOld :
                Matrix.toEuclideanLin (A.matrix (m + 1)) (A.g (j + 1) - A.g j) =
                  (Finset.Icc (j + 1) m).prod A.gamma • (A (j + 1) - A j) :=
              hPrefix.1 (i := m) (j := j) le_rfl hjm
            have hOrthOld :
                dotProduct (A.g (m + 1)) (A (j + 1) - A j) = 0 :=
              hPrefix.2.2 (i := m) (j := j) le_rfl hjm
            exact
              ssvmNextHereditaryOfPrefix
                (A := A) hGsymm hMatrix0PosDef hExactLineSearch hGenerated hjm hHerOld hOrthOld
        · exact hPrefix.1 (i := i) (j := j) (Nat.le_of_lt_succ hi') hj
      · intro i j hi hj
        rcases Nat.eq_or_lt_of_le hi with rfl | hi'
        · have hjm : j ≤ m := Nat.le_of_lt_succ hj
          exact
            ssvmNextStepConjugateOfPrefix
              (A := A) hGsymm hMatrix0PosDef hExactLineSearch hGenerated hjm
              (hPrefix.1 (i := m) (j := j) le_rfl hjm)
              (hPrefix.2.2 (i := m) (j := j) le_rfl hjm)
        · exact hPrefix.2.1 (i := i) (j := j) (Nat.le_of_lt_succ hi') hj
      · intro i j hi hj
        rcases Nat.eq_or_lt_of_le hi with rfl | hi'
        · rcases Nat.eq_or_lt_of_le hj with rfl | hj'
          · simpa using
              realizedStepGradientOrthogonal
                A.toGeneralQuasiNewtonMethod hExactLineSearch (m + 1)
          · have hjm : j ≤ m := Nat.le_of_lt_succ hj'
            have hOrthOld :
                dotProduct (A.g (m + 1)) (A (j + 1) - A j) = 0 :=
              hPrefix.2.2 (i := m) (j := j) le_rfl hjm
            exact
              ssvmNextGradientOrthogonal_oldStep
                (A := A) hGsymm hMatrix0PosDef hExactLineSearch hGenerated hjm
                (hPrefix.1 (i := m) (j := j) le_rfl hjm) hOrthOld
        · exact hPrefix.2.2 (i := i) (j := j) (Nat.le_of_lt_succ hi') hj

/-- Conjugacy clause for Chapter05 Theorem 5.5.4:
for a quadratic objective with symmetric Hessian matrix `G`
and positive-definite initial inverse matrix `A.matrix0`, the first `n` step displacements
`A (k + 1) - A k` produced by an SSVM method with exact line search are pairwise `G`-conjugate,
namely
`dotProduct (A (i + 1) - A i) (G.mulVec (A (j + 1) - A j)) = 0`
whenever `i ≠ j`. -/
theorem ssvmMethod_conjugateSteps
    (A : SelfScalingVariableMetricMethod (quadraticObjective G b c))
    (hGsymm : G.IsSymm)
    (hMatrix0PosDef : A.matrix0.PosDef)
    (hExactLineSearch : A.toGeneralQuasiNewtonMethod.HasExactLineSearchOnNonnegativeRay)
    (hGenerated : A.toGeneralQuasiNewtonMethod.GeneratedThrough n)
    (i j : ℕ) (hi : i < n) (hj : j < n) (hij : i ≠ j) :
    dotProduct (A (i + 1) - A i) (G.mulVec (A (j + 1) - A j)) = 0 := by
  have hSwap :
      dotProduct (A (i + 1) - A i) (G.mulVec (A (j + 1) - A j)) =
        dotProduct (A (j + 1) - A j) (G.mulVec (A (i + 1) - A i)) := by
    simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply, dotProduct_comm] using
      dotProduct_toEuclideanLin_of_isSymm
        hGsymm (A (j + 1) - A j) (A (i + 1) - A i)
  rcases lt_or_gt_of_ne hij with hij' | hij'
  · rw [hSwap]
    have hGeneratedJ : A.toGeneralQuasiNewtonMethod.GeneratedThrough (j + 1) := by
      intro t ht
      exact hGenerated t (lt_of_lt_of_le ht (Nat.succ_le_of_lt hj))
    have hPair :
        dotProduct (A (j + 1) - A j)
          (Matrix.toEuclideanLin G (A (i + 1) - A i)) = 0 :=
      (ssvmPrefixInvariants
          (A := A) hGsymm hMatrix0PosDef hExactLineSearch hGeneratedJ).2.1
        (i := j) (j := i) le_rfl hij'
    simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply] using hPair
  · have hGeneratedI : A.toGeneralQuasiNewtonMethod.GeneratedThrough (i + 1) := by
      intro t ht
      exact hGenerated t (lt_of_lt_of_le ht (Nat.succ_le_of_lt hi))
    have hPair :
        dotProduct (A (i + 1) - A i)
          (Matrix.toEuclideanLin G (A (j + 1) - A j)) = 0 :=
      (ssvmPrefixInvariants
          (A := A) hGsymm hMatrix0PosDef hExactLineSearch hGeneratedI).2.1
        (i := i) (j := j) le_rfl hij'
    simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply] using hPair

/-- Eigenvector clause for Chapter05 Theorem 5.5.4:
for a quadratic objective with symmetric Hessian matrix `G`
and positive-definite initial inverse matrix `A.matrix0`, each generated stage `k` has every
step displacement `A (i + 1) - A i` with `i ≤ k` as an eigenvector of
`(A.matrix (k + 1)) * G` with eigenvalue
`(Finset.Icc (i + 1) k).prod A.gamma`. -/
theorem ssvmMethod_step_eigenvector
    (A : SelfScalingVariableMetricMethod (quadraticObjective G b c))
    (hGsymm : G.IsSymm)
    (hMatrix0PosDef : A.matrix0.PosDef)
    (hExactLineSearch : A.toGeneralQuasiNewtonMethod.HasExactLineSearchOnNonnegativeRay)
    (hGenerated : A.toGeneralQuasiNewtonMethod.GeneratedThrough n)
    (i k : ℕ) (hik : i ≤ k) (hk : k < n) :
    (A.matrix (k + 1)).mulVec (G.mulVec (A (i + 1) - A i)) =
      (Finset.Icc (i + 1) k).prod A.gamma • (A (i + 1) - A i) := by
  have hGeneratedK : A.toGeneralQuasiNewtonMethod.GeneratedThrough (k + 1) := by
    intro t ht
    exact hGenerated t (lt_of_lt_of_le ht (Nat.succ_le_of_lt hk))
  have hHer :
      Matrix.toEuclideanLin (A.matrix (k + 1)) (A.g (i + 1) - A.g i) =
        (Finset.Icc (i + 1) k).prod A.gamma • (A (i + 1) - A i) :=
    (ssvmPrefixInvariants
        (A := A) hGsymm hMatrix0PosDef hExactLineSearch hGeneratedK).1
      (i := k) (j := i) le_rfl hik
  have hQN :
      satisfiesQuasiNewtonEquation
        (A.matrix (k + 1)).toEuclideanLin
        (A.g (i + 1) - A.g i)
        ((Finset.Icc (i + 1) k).prod A.gamma • (A (i + 1) - A i)) := by
    simpa [satisfiesQuasiNewtonEquation] using hHer
  have hMul :
      (A.matrix (k + 1)).mulVec (A.g (i + 1) - A.g i) =
        ((Finset.Icc (i + 1) k).prod A.gamma • (A (i + 1) - A i)).ofLp :=
    satisfiesQuasiNewtonEquation_toEuclideanLin_iff.mp hQN
  have hSecant :
      G.mulVec (A (i + 1) - A i) = (A.g (i + 1) - A.g i).ofLp := by
    simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply] using
      congrArg WithLp.ofLp (ssvmQuadraticSecant_eq_hessianStep (A := A) hGsymm i).symm
  rw [hSecant]
  simpa using hMul

end QuadraticSsvmMethod

end
