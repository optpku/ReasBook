/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.Calculus.MeanValue
import SunYuanOptimizationTheoryMethods.Chapter03.Theorem_3_4_3
import SunYuanOptimizationTheoryMethods.Chapter03.Theorem_3_5_7
import SunYuanOptimizationTheoryMethods.Chapter03.Theorem_3_5_10

noncomputable section

open Filter
open Module.End

section

variable {n : ℕ}

local notation "Point" => EuclideanSpace ℝ (Fin n)

/-- Helper for Chapter03 Theorem 3.5.11: every second-order-step-rule iterate stays in the
compact level set `negativeCurvatureLevelSet D f x₀`. -/
lemma secondOrderStepRule_iterates_memLevelSet
    {D : Set Point} {f : Point → ℝ} {x s d : ℕ → Point} {α : ℕ → ℝ} {x₀ : Point} {ρ σ : ℝ}
    (hSeq : IsBoundedNegativeCurvatureDirectionSequenceOn f D x₀ x s d α ρ σ) :
    ∀ k, x k ∈ negativeCurvatureLevelSet D f x₀ := by
  intro k
  induction k with
  | zero =>
      -- The initial iterate is exactly `x₀`, so it lies in its own level set.
      exact ⟨hSeq.mem_domain 0, by simp [hSeq.start_eq]⟩
  | succ k hk =>
      refine ⟨hSeq.mem_domain (k + 1), ?_⟩
      -- The sufficient-decrease inequality keeps the objective from increasing.
      have hInitial_nonpos :
          negativeCurvatureInitialCurvature f (x k) (s k) (d k) ≤ 0 := by
        have hLeft_nonpos :
            inner ℝ (s k) (gradient f (x k)) ≤ 0 :=
          IsDescentPairAt.inner_left_nonpos (hSeq.descent_pair k)
        have hCurvature_nonpos :
            hessianQuadraticAt f (x k) (d k) ≤ 0 :=
          IsDescentPairAt.hessianQuadratic_nonpos (hSeq.descent_pair k)
        -- Expand the owner once and combine the two nonpositive pieces.
        dsimp [negativeCurvatureInitialCurvature]
        linarith
      have hStep_le : f (x (k + 1)) ≤ f (x k) := by
        have hScale_nonneg : 0 ≤ (ρ / 2) * (α k) ^ (2 : ℕ) := by
          have hρ_nonneg : 0 ≤ ρ := hSeq.rho_mem_Ioo.1.le
          positivity
        have hDrop_nonpos :
            (ρ / 2) * (α k) ^ (2 : ℕ) *
                negativeCurvatureInitialCurvature f (x k) (s k) (d k) ≤
              0 := by
          exact mul_nonpos_of_nonneg_of_nonpos hScale_nonneg hInitial_nonpos
        linarith [hSeq.sufficient_decrease k]
      exact le_trans hStep_le hk.2

/-- Helper for Chapter03 Theorem 3.5.11: a convergent second-order-step-rule sequence keeps its
limit point inside the compact level set `negativeCurvatureLevelSet D f x₀`. -/
lemma secondOrderStepRule_limit_memLevelSet_of_tendsto
    {D : Set Point} {f : Point → ℝ} {x s d : ℕ → Point} {α : ℕ → ℝ} {x₀ xStar : Point}
    {ρ σ : ℝ}
    (hLevelCompact : IsCompact (negativeCurvatureLevelSet D f x₀))
    (hSeq : IsBoundedNegativeCurvatureDirectionSequenceOn f D x₀ x s d α ρ σ)
    (hx : Tendsto x atTop (nhds xStar)) :
    xStar ∈ negativeCurvatureLevelSet D f x₀ := by
  have hLevelEventually :
      ∀ᶠ k in atTop, x k ∈ negativeCurvatureLevelSet D f x₀ :=
    Filter.Eventually.of_forall fun k ↦ secondOrderStepRule_iterates_memLevelSet hSeq k
  -- Closedness of the compact level set keeps the sequence limit inside the same set.
  exact hLevelCompact.isClosed.mem_of_tendsto hx hLevelEventually

/-- Helper for Chapter03 Theorem 3.5.11: rewriting the first-order pairing limit through
`s k = -gradient f (x k)` yields `‖gradient f (x k)‖ → 0`. -/
lemma gradientNorm_tendsto_zero_of_secondOrderStepRule
    {D : Set Point} {f : Point → ℝ} {x s d : ℕ → Point} {α : ℕ → ℝ} {x₀ : Point} {ρ σ : ℝ}
    (hD : IsOpen D)
    (hC2 : ContDiffOn ℝ 2 f D)
    (hLevelCompact : IsCompact (negativeCurvatureLevelSet D f x₀))
    (hSeq : IsBoundedNegativeCurvatureDirectionSequenceOn f D x₀ x s d α ρ σ) :
    Tendsto (fun k ↦ ‖gradient f (x k)‖) atTop (nhds 0) := by
  have hPairing :
      Tendsto (fun k ↦ inner ℝ (s k) (gradient f (x k))) atTop (nhds 0) :=
    negativeCurvatureDirection_firstOrderPairing_tendsto_zero hD hC2 hLevelCompact hSeq
  have hNormSqEq :
      (fun k ↦ ‖gradient f (x k)‖ ^ (2 : ℕ)) =
        fun k ↦ -inner ℝ (s k) (gradient f (x k)) := by
    funext k
    have hGradPair :
        -inner ℝ (-gradient f (x k)) (gradient f (x k)) =
          ‖gradient f (x k)‖ ^ (2 : ℕ) := by
      simp [gradient]
    calc
      ‖gradient f (x k)‖ ^ (2 : ℕ) =
          -inner ℝ (-gradient f (x k)) (gradient f (x k)) := by
            exact hGradPair.symm
      _ = -inner ℝ (s k) (gradient f (x k)) := by
            rw [hSeq.gradient_step k]
  have hNormSq :
      Tendsto (fun k ↦ ‖gradient f (x k)‖ ^ (2 : ℕ)) atTop (nhds 0) := by
    -- Negating the pairing turns it into the squared gradient norm.
    simpa [hNormSqEq] using hPairing.neg
  -- Taking square roots turns the vanishing squares into vanishing norms.
  simpa [Real.sqrt_sq_eq_abs] using Filter.Tendsto.sqrt hNormSq

/-- Helper for Chapter03 Theorem 3.5.11: the unit-direction pairing
`⟪d k, ∇f (x k)⟫` converges to `0` because the gradient norm vanishes and `‖d k‖ = 1`. -/
lemma secondOrderStepRule_directionGradientPairing_tendsto_zero
    {D : Set Point} {f : Point → ℝ} {x s d : ℕ → Point} {α : ℕ → ℝ} {x₀ : Point} {ρ σ : ℝ}
    (hD : IsOpen D)
    (hC2 : ContDiffOn ℝ 2 f D)
    (hLevelCompact : IsCompact (negativeCurvatureLevelSet D f x₀))
    (hSeq : IsNegativeCurvatureDirectionSequenceOn f D x₀ x s d α ρ σ) :
    Tendsto (fun k ↦ inner ℝ (d k) (gradient f (x k))) atTop (nhds 0) := by
  have hGradNorm :
      Tendsto (fun k ↦ ‖gradient f (x k)‖) atTop (nhds 0) :=
    gradientNorm_tendsto_zero_of_secondOrderStepRule hD hC2 hLevelCompact hSeq.toIsBoundedNegativeCurvatureDirectionSequenceOn
  have hAbsBound :
      ∀ k, |inner ℝ (d k) (gradient f (x k))| ≤ ‖gradient f (x k)‖ := by
    intro k
    -- The unit-length normalization of `d k` turns Cauchy's inequality into the desired bound.
    calc
      |inner ℝ (d k) (gradient f (x k))|
          ≤ ‖d k‖ * ‖gradient f (x k)‖ := by
              simpa [Real.norm_eq_abs] using
                norm_inner_le_norm (𝕜 := ℝ) (d k) (gradient f (x k))
      _ = ‖gradient f (x k)‖ := by
            simp [hSeq.direction_unit k]
  have hAbs :
      Tendsto (fun k ↦ |inner ℝ (d k) (gradient f (x k))|) atTop (nhds 0) := by
    -- Squeeze the absolute pairings under the already-vanishing gradient norm.
    exact squeeze_zero (fun k ↦ abs_nonneg _) hAbsBound hGradNorm
  exact (tendsto_zero_iff_abs_tendsto_zero _).2 hAbs

/-- Helper for Chapter03 Theorem 3.5.11: at a limit point in `D`, positive semidefiniteness of
`hessianAt f xStar` implies matrix positive semidefiniteness of `hessianMatrixAt f xStar`. -/
lemma hessianMatrix_posSemidef_of_limitHessian
    {D : Set Point} {f : Point → ℝ} {xStar : Point}
    (hD : IsOpen D)
    (hC2 : ContDiffOn ℝ 2 f D)
    (hxStar_mem : xStar ∈ D)
    (hpsd : HasPositiveSemidefiniteHessianAt f xStar) :
    (hessianMatrixAt f xStar).PosSemidef := by
  have hC2xStar : ContDiffAt ℝ 2 f xStar :=
    hC2.contDiffAt (hD.mem_nhds hxStar_mem)
  have hSymm :
      ((hessianAt f xStar).toLinearMap).IsSymmetric :=
    NegativeCurvature.hessianAt_toLinearMap_isSymmetric_of_contDiffAt f hC2xStar
  have hToLin :
      Matrix.toEuclideanLin (hessianMatrixAt f xStar) =
        (hessianAt f xStar).toLinearMap := by
    -- Normalize the matrix-side operator to the intrinsic Hessian operator once.
    ext z
    rw [← Matrix.coe_toEuclideanCLM_eq_toEuclideanLin]
    simp
  have hMatrixSymm :
      (Matrix.toEuclideanLin (hessianMatrixAt f xStar)).IsSymmetric := by
    rw [hToLin]
    exact hSymm
  have hMatrixHermitian : (hessianMatrixAt f xStar).IsHermitian :=
    Matrix.isSymmetric_toEuclideanLin_iff.mp hMatrixSymm
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hMatrixHermitian ?_
  intro u
  let y : Point := WithLp.toLp 2 u
  have hQuadratic_nonneg : 0 ≤ hessianQuadraticAt f xStar y := hpsd.2 y
  have hQuadratic_eq :
      hessianQuadraticAt f xStar y =
        inner ℝ ((Matrix.toEuclideanLin (hessianMatrixAt f xStar)) y) y := by
    -- Move the quadratic form to the matrix-side Euclidean operator and use symmetry once.
    calc
      hessianQuadraticAt f xStar y = inner ℝ y ((hessianAt f xStar) y) := rfl
      _ = inner ℝ (((hessianAt f xStar).toLinearMap) y) y := by
        exact (hSymm y y).symm
      _ = inner ℝ ((Matrix.toEuclideanLin (hessianMatrixAt f xStar)) y) y := by
        rw [hToLin]
  have hInner_nonneg :
      0 ≤ inner ℝ ((Matrix.toEuclideanLin (hessianMatrixAt f xStar)) y) y := by
    simpa [hQuadratic_eq] using hQuadratic_nonneg
  have hInner_eq :
      inner ℝ ((Matrix.toEuclideanLin (hessianMatrixAt f xStar)) y) y =
        star u ⬝ᵥ (hessianMatrixAt f xStar).mulVec u := by
    simpa [y] using
      toEuclideanLin_inner_eq_dotProduct_mulVec
        (hessianMatrixAt f xStar) (star u)
  simpa [hInner_eq] using hInner_nonneg

/-- Helper for Chapter03 Theorem 3.5.11: the matrix-side least-eigenvalue hypothesis is
equivalent to the intrinsic least-eigenvalue statement for `(hessianAt f (x k)).toLinearMap`. -/
lemma secondOrderStepRuleLeastEigenvalueIsLeastHessianAt
    {f : Point → ℝ} {x : ℕ → Point} {leastEigenvalueSeq : ℕ → ℝ}
    (hLeastEigenvalue :
      ∀ k,
        IsLeast
          {μ : ℝ |
            Module.End.HasEigenvalue (Matrix.toEuclideanLin (hessianMatrixAt f (x k))) μ}
          (leastEigenvalueSeq k))
    (k : ℕ) :
    IsLeast
      {μ : ℝ | Module.End.HasEigenvalue (hessianAt f (x k)).toLinearMap μ}
      (leastEigenvalueSeq k) := by
  have hEq :
      Matrix.toEuclideanLin (hessianMatrixAt f (x k)) =
        (hessianAt f (x k)).toLinearMap := by
    -- Normalize the Euclidean matrix owner to the intrinsic Hessian operator once.
    ext y
    rw [← Matrix.coe_toEuclideanCLM_eq_toEuclideanLin]
    simp
  simpa [hEq] using hLeastEigenvalue k

/-- Helper for Chapter03 Theorem 3.5.11: the chosen unit least-eigenvalue direction realizes the
least eigenvalue as the corresponding Hessian quadratic form. -/
lemma secondOrderStepRuleLeastEigenvalueEqHessianQuadratic
    {f : Point → ℝ} {x d : ℕ → Point} {leastEigenvalueSeq : ℕ → ℝ}
    (hLeastEigenDirection :
      ∀ k, hessianAt f (x k) (d k) = leastEigenvalueSeq k • d k)
    (hDirectionUnit : ∀ k, ‖d k‖ = 1)
    (k : ℕ) :
    leastEigenvalueSeq k = hessianQuadraticAt f (x k) (d k) := by
  -- Combine the eigenvector identity with the unit-length normalization of `d k`.
  calc
    leastEigenvalueSeq k = leastEigenvalueSeq k * ‖d k‖ ^ (2 : ℕ) := by
      simp [hDirectionUnit k]
    _ = hessianQuadraticAt f (x k) (d k) := by
      rw [hessianQuadraticAt_eq_mul_normSq_of_eigenvector (hLeastEigenDirection k)]

/-- Helper for Chapter03 Theorem 3.5.11: the least-eigenvalue sequence converges to `0` because
it is the Hessian quadratic form along the chosen unit least-eigenvalue directions. -/
lemma leastEigenvalue_tendsto_zero_of_secondOrderStepRule
    {D : Set Point} {f : Point → ℝ} {x s d : ℕ → Point} {α : ℕ → ℝ}
    {leastEigenvalueSeq : ℕ → ℝ} {x₀ : Point} {ρ σ : ℝ}
    (hD : IsOpen D)
    (hC2 : ContDiffOn ℝ 2 f D)
    (hLevelCompact : IsCompact (negativeCurvatureLevelSet D f x₀))
    (hSeq : IsNegativeCurvatureDirectionSequenceOn f D x₀ x s d α ρ σ)
    (hLeastEigenDirection :
      ∀ k, hessianAt f (x k) (d k) = leastEigenvalueSeq k • d k) :
    Tendsto leastEigenvalueSeq atTop (nhds 0) := by
  have hCurvature :
      Tendsto (fun k ↦ hessianQuadraticAt f (x k) (d k)) atTop (nhds 0) :=
    negativeCurvatureDirection_hessianQuadratic_tendsto_zero hD hC2 hLevelCompact hSeq.toIsBoundedNegativeCurvatureDirectionSequenceOn
  have hEq :
      (fun k ↦ leastEigenvalueSeq k) =ᶠ[atTop]
        fun k ↦ hessianQuadraticAt f (x k) (d k) := by
    -- Rewrite the least-eigenvalue sequence through the chosen eigen-directions.
    exact Filter.Eventually.of_forall fun k ↦
      secondOrderStepRuleLeastEigenvalueEqHessianQuadratic
        hLeastEigenDirection hSeq.direction_unit k
  exact Tendsto.congr' hEq.symm hCurvature

/-- Helper for Chapter03 Theorem 3.5.11: every accumulation point of a second-order-step-rule
subsequence lies in `negativeCurvatureStationaryPointsInLevelSet D f x₀`. -/
lemma accumulationPoint_stationaryPointsInLevelSet_of_secondOrderStepRule
    {D : Set Point} {f : Point → ℝ} {x s d : ℕ → Point} {α : ℕ → ℝ}
    {x₀ y : Point} {ρ σ : ℝ} {φ : ℕ → ℕ}
    (hD : IsOpen D)
    (hC2 : ContDiffOn ℝ 2 f D)
    (hLevelCompact : IsCompact (negativeCurvatureLevelSet D f x₀))
    (hSeq : IsBoundedNegativeCurvatureDirectionSequenceOn f D x₀ x s d α ρ σ)
    (hφ : StrictMono φ)
    (hφTendsto : Tendsto (x ∘ φ) atTop (nhds y)) :
    y ∈ negativeCurvatureStationaryPointsInLevelSet D f x₀ := by
  have hyLevel :
      y ∈ negativeCurvatureLevelSet D f x₀ := by
    have hLevelEventually :
        ∀ᶠ k in atTop, (x ∘ φ) k ∈ negativeCurvatureLevelSet D f x₀ :=
      Filter.Eventually.of_forall fun k ↦
        secondOrderStepRule_iterates_memLevelSet hSeq (φ k)
    -- Closedness of the compact level set keeps each subsequential limit in the same set.
    exact hLevelCompact.isClosed.mem_of_tendsto hφTendsto hLevelEventually
  have hy_mem : y ∈ D := hyLevel.1
  have hGradientNorm :
      Tendsto (fun k ↦ ‖gradient f (x k)‖) atTop (nhds 0) :=
    gradientNorm_tendsto_zero_of_secondOrderStepRule hD hC2 hLevelCompact hSeq
  have hSubseqGradientNorm :
      Tendsto (fun k ↦ ‖gradient f (x (φ k))‖) atTop (nhds 0) :=
    hGradientNorm.comp hφ.tendsto_atTop
  have hGradCont : ContinuousAt (gradient f) y := by
    -- The `C²` hypothesis makes `gradient f` continuous at the cluster point.
    exact
      continuousAt_gradient_of_contDiffOn
        f hD (hC2.of_le (by norm_num)) hy_mem
  have hGradTendsto :
      Tendsto (fun k ↦ gradient f (x (φ k))) atTop (nhds (gradient f y)) :=
    hGradCont.tendsto.comp hφTendsto
  have hNormToLimit :
      Tendsto (fun k ↦ ‖gradient f (x (φ k))‖) atTop (nhds ‖gradient f y‖) :=
    hGradTendsto.norm
  have hNormEq : ‖gradient f y‖ = 0 :=
    tendsto_nhds_unique hNormToLimit hSubseqGradientNorm
  have hGradientZero : gradient f y = 0 := norm_eq_zero.mp hNormEq
  have hDifferentiable :
      DifferentiableAt ℝ f y := by
    -- The same open-domain `C²` hypothesis gives first-order differentiability at the cluster
    -- point.
    exact
      ((show ContDiffOn ℝ 1 f D from hC2.of_le (by norm_num)).contDiffAt
        (hD.mem_nhds hy_mem)).differentiableAt_one
  have hyStationary : IsStationaryPoint f y := by
    -- Stationarity is exactly the vanishing gradient together with differentiability.
    rw [isStationaryPoint_iff]
    refine ⟨hGradientZero, hDifferentiable⟩
  exact ⟨hyLevel, hyStationary⟩

/-- Helper for Chapter03 Theorem 3.5.11: if a trial-point sequence converges to `r`, its
objective values converge to the base level `f p`, and its gradients converge to `0`, then `r`
lies in `negativeCurvatureStationaryPointsInLevelSet D f x₀`. -/
lemma normalizedBadBranch_limitPoint_memStationaryPointsInLevelSet
    {D : Set Point} {f : Point → ℝ} {x₀ p r : Point} {z : ℕ → Point}
    (hD : IsOpen D)
    (hC2 : ContDiffOn ℝ 2 f D)
    (hpLevel : p ∈ negativeCurvatureLevelSet D f x₀)
    (hr_mem : r ∈ D)
    (hzTendsto : Tendsto z atTop (nhds r))
    (hfTendsto : Tendsto (fun n ↦ f (z n)) atTop (nhds (f p)))
    (hGradTendsto : Tendsto (fun n ↦ gradient f (z n)) atTop (nhds 0)) :
    r ∈ negativeCurvatureStationaryPointsInLevelSet D f x₀ := by
  have hContF : ContinuousAt f r := by
    -- The open-domain `C²` hypothesis keeps the objective continuous at the limit point `r`.
    exact hC2.continuousOn.continuousAt (hD.mem_nhds hr_mem)
  have hValueAlong :
      Tendsto (fun n ↦ f (z n)) atTop (nhds (f r)) :=
    hContF.tendsto.comp hzTendsto
  have hValueEq : f r = f p :=
    tendsto_nhds_unique hValueAlong hfTendsto
  have hGradCont : ContinuousAt (gradient f) r := by
    -- The same `C²` hypothesis makes the gradient continuous at `r`.
    exact
      continuousAt_gradient_of_contDiffOn
        f hD (hC2.of_le (by norm_num)) hr_mem
  have hGradientAlong :
      Tendsto (fun n ↦ gradient f (z n)) atTop (nhds (gradient f r)) :=
    hGradCont.tendsto.comp hzTendsto
  have hGradientEq : gradient f r = 0 :=
    tendsto_nhds_unique hGradientAlong hGradTendsto
  have hDifferentiable : DifferentiableAt ℝ f r := by
    -- First-order differentiability at `r` comes from restricting the `C²` hypothesis.
    exact
      ((show ContDiffOn ℝ 1 f D from hC2.of_le (by norm_num)).contDiffAt
        (hD.mem_nhds hr_mem)).differentiableAt_one
  have hrStationary : IsStationaryPoint f r := by
    -- Stationarity is exactly differentiability together with vanishing gradient.
    rw [isStationaryPoint_iff]
    exact ⟨hGradientEq, hDifferentiable⟩
  refine ⟨⟨hr_mem, ?_⟩, hrStationary⟩
  -- The limit objective matches the stationary base value `f p`, so `r` stays in the same level
  -- set.
  simpa [hValueEq] using hpLevel.2

/-- Helper for Chapter03 Theorem 3.5.11: if a sequence in `D` converges to `y`, then the
objective values converge to `f y`. -/
lemma secondOrderStepRule_objectiveAlong_tendsto
    {D : Set Point} {f : Point → ℝ} {y : Point} {z : ℕ → Point}
    (hD : IsOpen D)
    (hC2 : ContDiffOn ℝ 2 f D)
    (hy_mem : y ∈ D)
    (hzTendsto : Tendsto z atTop (nhds y)) :
    Tendsto (fun n ↦ f (z n)) atTop (nhds (f y)) := by
  have hContY : ContinuousAt f y := by
    -- The open-domain `C²` hypothesis makes the objective continuous at the limit point.
    exact hC2.continuousOn.continuousAt (hD.mem_nhds hy_mem)
  exact hContY.tendsto.comp hzTendsto

/-- Helper for Chapter03 Theorem 3.5.11: if a sequence in `D` converges to `y`, then the
gradients converge to `gradient f y`. -/
lemma secondOrderStepRule_gradientAlong_tendsto
    {D : Set Point} {f : Point → ℝ} {y : Point} {z : ℕ → Point}
    (hD : IsOpen D)
    (hC2 : ContDiffOn ℝ 2 f D)
    (hy_mem : y ∈ D)
    (hzTendsto : Tendsto z atTop (nhds y)) :
    Tendsto (fun n ↦ gradient f (z n)) atTop (nhds (gradient f y)) := by
  have hGradCont : ContinuousAt (gradient f) y := by
    -- The same `C²` hypothesis makes the gradient continuous at the limit point.
    exact
      continuousAt_gradient_of_contDiffOn
        f hD (hC2.of_le (by norm_num)) hy_mem
  exact hGradCont.tendsto.comp hzTendsto

/-- Helper for Chapter03 Theorem 3.5.11: if the limit point is stationary, then the gradients
along any convergent sequence in `D` converge to `0`. -/
lemma secondOrderStepRule_gradientAlong_tendsto_zero_of_stationary
    {D : Set Point} {f : Point → ℝ} {y : Point} {z : ℕ → Point}
    (hD : IsOpen D)
    (hC2 : ContDiffOn ℝ 2 f D)
    (hy_mem : y ∈ D)
    (hyStationary : IsStationaryPoint f y)
    (hzTendsto : Tendsto z atTop (nhds y)) :
    Tendsto (fun n ↦ gradient f (z n)) atTop (nhds 0) := by
  rw [isStationaryPoint_iff] at hyStationary
  -- Route correction: factor the continuity transport through `gradient f y` first, then use
  -- the stationary identity `gradient f y = 0`.
  simpa [hyStationary.1] using
    secondOrderStepRule_gradientAlong_tendsto
      (D := D) (f := f) (y := y) (z := z) hD hC2 hy_mem hzTendsto

/-- A lower bound on the least eigenvalue that approaches zero suffices for
positive semidefiniteness at every accumulation point. -/
lemma secondOrderStepRule_clusterPoint_hasPositiveSemidefiniteHessian_of_eventually_gt
    {D : Set Point} {f : Point → ℝ} {x s d : ℕ → Point} {α : ℕ → ℝ}
    {leastEigenvalueSeq : ℕ → ℝ} {x₀ y : Point} {ρ σ : ℝ} {φ : ℕ → ℕ}
    (hD : IsOpen D)
    (hC2 : ContDiffOn ℝ 2 f D)
    (hLevelCompact : IsCompact (negativeCurvatureLevelSet D f x₀))
    (hSeq : IsBoundedNegativeCurvatureDirectionSequenceOn f D x₀ x s d α ρ σ)
    (hLeastEigenvalue :
      ∀ k,
        IsLeast
          {μ : ℝ |
            Module.End.HasEigenvalue (Matrix.toEuclideanLin (hessianMatrixAt f (x k))) μ}
          (leastEigenvalueSeq k))
    (hLower : ∀ b : ℝ, b < 0 → ∀ᶠ k in atTop, b < leastEigenvalueSeq k)
    (hφ : StrictMono φ)
    (hφTendsto : Tendsto (x ∘ φ) atTop (nhds y)) :
    HasPositiveSemidefiniteHessianAt f y := by
  have hyLevel :
      y ∈ negativeCurvatureLevelSet D f x₀ := by
    have hLevelEventually :
        ∀ᶠ k in atTop, (x ∘ φ) k ∈ negativeCurvatureLevelSet D f x₀ :=
      Filter.Eventually.of_forall fun k ↦
        secondOrderStepRule_iterates_memLevelSet hSeq (φ k)
    -- Closedness of the compact level set keeps the subsequential limit in the same level set.
    exact hLevelCompact.isClosed.mem_of_tendsto hφTendsto hLevelEventually
  have hy_mem : y ∈ D := hyLevel.1
  have hC2y : ContDiffAt ℝ 2 f y :=
    hC2.contDiffAt (hD.mem_nhds hy_mem)
  have hHessianExists :
      DifferentiableAt ℝ (gradient f) y := by
    have hGradC1 : ContDiffAt ℝ 1 (gradient f) y := by
      -- Differentiate the `C²` objective once and transport through the Riesz isomorphism.
      change ContDiffAt ℝ 1
        (((InnerProductSpace.toDual ℝ Point).symm) ∘ (fderiv ℝ f)) y
      exact
        (LinearIsometryEquiv.contDiff
          ((InnerProductSpace.toDual ℝ Point).symm)).contDiffAt.comp
          y hC2y.fderiv_right_succ
    exact hGradC1.differentiableAt_one
  refine hasPositiveSemidefiniteHessianAt_of_not_isIndefinitePoint hHessianExists ?_
  -- Route correction: contradict a fixed negative quadratic direction against the least
  -- eigenvalues along the convergent subsequence, rather than rebuilding a separate endpoint
  -- spectral theorem.
  intro hIndef
  rcases (isIndefinitePoint_iff f y).1 hIndef with ⟨z, hzNeg⟩
  have hz : z ≠ 0 := by
    intro hz0
    subst hz0
    simp [hessianQuadraticAt] at hzNeg
  have hz_sq_pos : 0 < ‖z‖ ^ (2 : ℕ) := by
    exact pow_pos (norm_pos_iff.mpr hz) 2
  have hHessianCont :
      ContinuousAt (fun z' : Point ↦ hessianAt f z') y := by
    -- The Hessian operator is the derivative of `gradient f` at this `C²` point.
    simpa [hessianAt] using
      continuousAt_gradientFDeriv_of_contDiffOn f hD hC2 hy_mem
  have hQuadraticSubseq :
      Tendsto (fun k ↦ hessianQuadraticAt f (x (φ k)) z) atTop
        (nhds (hessianQuadraticAt f y z)) := by
    have hApply :
        ContinuousAt (fun z' : Point ↦ hessianAt f z' z) y :=
      hHessianCont.clm_apply continuousAt_const
    have hQuadraticCont :
        ContinuousAt (fun z' : Point ↦ hessianQuadraticAt f z' z) y := by
      -- Evaluate the continuous Hessian field against the fixed test direction `z`.
      simpa [hessianQuadraticAt] using continuousAt_const.inner hApply
    exact hQuadraticCont.tendsto.comp hφTendsto
  have hHalfNeg :
      hessianQuadraticAt f y z < hessianQuadraticAt f y z / 2 := by
    nlinarith [hzNeg]
  have hEventuallyNeg :
      ∀ᶠ k in atTop, hessianQuadraticAt f (x (φ k)) z < hessianQuadraticAt f y z / 2 := by
    exact hQuadraticSubseq.eventually (Iio_mem_nhds hHalfNeg)
  let lambdaBarrier : ℝ := (hessianQuadraticAt f y z / 2) / ‖z‖ ^ (2 : ℕ)
  have hlambdaBarrier_neg : lambdaBarrier < 0 := by
    dsimp [lambdaBarrier]
    have hHalfNeg' : hessianQuadraticAt f y z / 2 < 0 := by
      nlinarith [hzNeg]
    exact div_neg_of_neg_of_pos hHalfNeg' hz_sq_pos
  have hEventuallyLe :
      ∀ᶠ k in atTop, leastEigenvalueSeq (φ k) ≤ lambdaBarrier := by
    filter_upwards [hEventuallyNeg] with k hk
    have hRayleighLower :
        leastEigenvalueSeq (φ k) * ‖z‖ ^ (2 : ℕ) ≤
          hessianQuadraticAt f (x (φ k)) z :=
      leastEigenvalue_le_hessianQuadraticFixedDirection
        f
        hz
        (hC2.contDiffAt (hD.mem_nhds (hSeq.mem_domain (φ k))))
        (secondOrderStepRuleLeastEigenvalueIsLeastHessianAt hLeastEigenvalue (φ k))
    exact (le_div_iff₀ hz_sq_pos).2 (le_trans hRayleighLower (le_of_lt hk))
  have hEventuallyGt :
      ∀ᶠ k in atTop, lambdaBarrier / 2 < leastEigenvalueSeq (φ k) := by
    have hHalfBarrier : lambdaBarrier / 2 < 0 := by
      nlinarith [hlambdaBarrier_neg]
    exact hφ.tendsto_atTop.eventually (hLower _ hHalfBarrier)
  rcases hEventuallyLe.exists_forall_of_atTop with ⟨Nle, hNle⟩
  rcases hEventuallyGt.exists_forall_of_atTop with ⟨Ngt, hNgt⟩
  let N : ℕ := max Nle Ngt
  have hLe : leastEigenvalueSeq (φ N) ≤ lambdaBarrier := hNle N (le_max_left _ _)
  have hGt : lambdaBarrier / 2 < leastEigenvalueSeq (φ N) := hNgt N (le_max_right _ _)
  have hBarrierOrder : lambdaBarrier < lambdaBarrier / 2 := by
    nlinarith [hlambdaBarrier_neg]
  have hLt : leastEigenvalueSeq (φ N) < lambdaBarrier / 2 := by
    exact lt_of_le_of_lt hLe hBarrierOrder
  exact not_lt_of_ge (le_of_lt hGt) hLt

/-- Helper for Chapter03 Theorem 3.5.11: every convergent subsequence limit of the iterates has
positive semidefinite Hessian. -/
lemma secondOrderStepRule_clusterPoint_hasPositiveSemidefiniteHessian
    {D : Set Point} {f : Point → ℝ} {x s d : ℕ → Point} {α : ℕ → ℝ}
    {leastEigenvalueSeq : ℕ → ℝ} {x₀ y : Point} {ρ σ : ℝ} {φ : ℕ → ℕ}
    (hD : IsOpen D)
    (hC2 : ContDiffOn ℝ 2 f D)
    (hLevelCompact : IsCompact (negativeCurvatureLevelSet D f x₀))
    (hSeq : IsNegativeCurvatureDirectionSequenceOn f D x₀ x s d α ρ σ)
    (hLeastEigenvalue :
      ∀ k,
        IsLeast
          {μ : ℝ |
            Module.End.HasEigenvalue (Matrix.toEuclideanLin (hessianMatrixAt f (x k))) μ}
          (leastEigenvalueSeq k))
    (hLeastEigenDirection :
      ∀ k, hessianAt f (x k) (d k) = leastEigenvalueSeq k • d k)
    (hφ : StrictMono φ)
    (hφTendsto : Tendsto (x ∘ φ) atTop (nhds y)) :
    HasPositiveSemidefiniteHessianAt f y := by
  apply secondOrderStepRule_clusterPoint_hasPositiveSemidefiniteHessian_of_eventually_gt
    hD hC2 hLevelCompact hSeq.toIsBoundedNegativeCurvatureDirectionSequenceOn hLeastEigenvalue _ hφ hφTendsto
  intro b hb
  exact (leastEigenvalue_tendsto_zero_of_secondOrderStepRule
    hD hC2 hLevelCompact hSeq hLeastEigenDirection).eventually (Ioi_mem_nhds hb)

/-- Helper for Chapter03 Theorem 3.5.11: along any convergent subsequence of normalized
least-eigenvalue directions, the limiting direction lies in the Hessian kernel at the cluster
point. -/
lemma secondOrderStepRule_clusterPoint_limitDirectionInKernel
    {D : Set Point} {f : Point → ℝ} {x s d : ℕ → Point} {α : ℕ → ℝ}
    {leastEigenvalueSeq : ℕ → ℝ} {x₀ y dBar : Point} {ρ σ : ℝ} {φ : ℕ → ℕ}
    (hD : IsOpen D)
    (hC2 : ContDiffOn ℝ 2 f D)
    (hLevelCompact : IsCompact (negativeCurvatureLevelSet D f x₀))
    (hSeq : IsNegativeCurvatureDirectionSequenceOn f D x₀ x s d α ρ σ)
    (hLeastEigenDirection :
      ∀ k, hessianAt f (x k) (d k) = leastEigenvalueSeq k • d k)
    (hφ : StrictMono φ)
    (hφTendsto : Tendsto (x ∘ φ) atTop (nhds y))
    (hdTendsto : Tendsto (d ∘ φ) atTop (nhds dBar)) :
    hessianAt f y dBar = 0 := by
  have hyLevel :
      y ∈ negativeCurvatureLevelSet D f x₀ := by
    have hLevelEventually :
        ∀ᶠ k in atTop, (x ∘ φ) k ∈ negativeCurvatureLevelSet D f x₀ :=
      Filter.Eventually.of_forall fun k ↦
        secondOrderStepRule_iterates_memLevelSet hSeq.toIsBoundedNegativeCurvatureDirectionSequenceOn (φ k)
    -- Closedness of the compact level set keeps the subsequential limit inside the same set.
    exact hLevelCompact.isClosed.mem_of_tendsto hφTendsto hLevelEventually
  have hy_mem : y ∈ D := hyLevel.1
  have hLeastSubseq :
      Tendsto (fun k ↦ leastEigenvalueSeq (φ k)) atTop (nhds 0) := by
    -- The least-eigenvalue sequence already tends to `0`, so every subsequence does too.
    exact
      (leastEigenvalue_tendsto_zero_of_secondOrderStepRule
        hD hC2 hLevelCompact hSeq hLeastEigenDirection).comp hφ.tendsto_atTop
  have hHessianCont :
      ContinuousAt (fun z : Point ↦ hessianAt f z) y := by
    -- The Hessian operator is the derivative of `gradient f` at a `C²` point.
    simpa [hessianAt] using
      continuousAt_gradientFDeriv_of_contDiffOn f hD hC2 hy_mem
  have hLeft :
      Tendsto
        (fun k ↦ hessianAt f (x (φ k)) (d (φ k)))
        atTop
        (nhds (hessianAt f y dBar)) := by
    have hHessianAlong :
        Tendsto (fun k ↦ hessianAt f (x (φ k))) atTop (nhds (hessianAt f y)) :=
      hHessianCont.tendsto.comp hφTendsto
    -- Evaluate the convergent Hessian operators along the convergent direction subsequence.
    exact
      (Continuous.clm_apply continuous_fst continuous_snd).continuousAt.tendsto.comp
        (Filter.Tendsto.prodMk_nhds hHessianAlong hdTendsto)
  have hRight :
      Tendsto
        (fun k ↦ hessianAt f (x (φ k)) (d (φ k)))
        atTop
        (nhds 0) := by
    have hEigenEq :
        (fun k ↦ hessianAt f (x (φ k)) (d (φ k))) =ᶠ[atTop]
          fun k ↦ leastEigenvalueSeq (φ k) • d (φ k) := by
      -- Each chosen direction is an eigenvector for the least eigenvalue.
      exact Filter.Eventually.of_forall fun k ↦ hLeastEigenDirection (φ k)
    have hSmul :
        Tendsto
          (fun k ↦ leastEigenvalueSeq (φ k) • d (φ k))
          atTop
          (nhds ((0 : ℝ) • dBar)) := by
      exact hLeastSubseq.smul hdTendsto
    -- The vanishing least eigenvalues kill the limiting eigenvector equation.
    exact Tendsto.congr' hEigenEq.symm (by simpa using hSmul)
  exact tendsto_nhds_unique hLeft hRight

/-- Helper for Chapter03 Theorem 3.5.11: if every convergent subsequence limit of `x` lies in `S`,
then the full sequence eventually stays within any prescribed positive distance of `S`. -/
lemma eventuallyCloseToSet_of_clusterSubset
    {K S : Set Point} {x : ℕ → Point}
    (hKCompact : IsCompact K)
    (hxK : ∀ k, x k ∈ K)
    (hCluster :
      ∀ {y : Point} {φ : ℕ → ℕ},
        StrictMono φ → Tendsto (x ∘ φ) atTop (nhds y) → y ∈ S)
    {ε : ℝ}
    (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∃ y ∈ S, dist (x k) y < ε := by
  classical
  let nearS : Set Point := {z | ∃ y ∈ S, dist z y < ε}
  have hNearSOpen : IsOpen nearS := by
    -- Any point already near `S` stays near `S` inside one open ball around the same witness.
    rw [isOpen_iff_mem_nhds]
    intro z hz
    rcases hz with ⟨y, hyS, hyz⟩
    refine Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hyz) ?_
    intro w hw
    exact ⟨y, hyS, hw⟩
  by_contra hEventuallyNear
  have hFrequentlyFar :
      ∃ᶠ k in atTop, ¬ ∃ y ∈ S, dist (x k) y < ε := by
    exact Filter.not_eventually.1 hEventuallyNear
  have hFrequentlyBad :
      ∃ᶠ k in atTop, x k ∈ K ∩ nearSᶜ := by
    refine (hFrequentlyFar.and_eventually (Filter.Eventually.of_forall hxK)).mono ?_
    intro k hk
    exact ⟨hk.2, hk.1⟩
  have hBadClosed : IsClosed (K ∩ nearSᶜ) :=
    hKCompact.isClosed.inter hNearSOpen.isClosed_compl
  have hBadCompact : IsCompact (K ∩ nearSᶜ) :=
    hKCompact.of_isClosed_subset hBadClosed Set.inter_subset_left
  rcases hBadCompact.tendsto_subseq' hFrequentlyBad with
    ⟨y, hyBad, φ, hφ, hφTendsto⟩
  have hyS : y ∈ S := hCluster hφ hφTendsto
  have hyNearS : y ∈ nearS := by
    exact ⟨y, hyS, by simpa using hε⟩
  exact hyBad.2 hyNearS

/-- Helper for Chapter03 Theorem 3.5.11: if the cluster set of `x` is a finite subset `S` and the
successive differences `x (k + 1) - x k` vanish, then the whole sequence converges to a point of
`S`. -/
lemma finiteCluster_tendsto_of_steps_tendsto_zero
    {K S : Set Point} {x : ℕ → Point}
    (hKCompact : IsCompact K)
    (hxK : ∀ k, x k ∈ K)
    (hSFinite : S.Finite)
    (hCluster :
      ∀ {y : Point} {φ : ℕ → ℕ},
        StrictMono φ → Tendsto (x ∘ φ) atTop (nhds y) → y ∈ S)
    (hStep :
      Tendsto (fun k ↦ x (k + 1) - x k) atTop (nhds 0)) :
    ∃ y ∈ S, Tendsto x atTop (nhds y) := by
  classical
  rcases hKCompact.tendsto_subseq hxK with ⟨xBar, hxBarK, φ, hφ, hφTendsto⟩
  have hxBarS : xBar ∈ S := hCluster hφ hφTendsto
  by_cases hSub : S.Subsingleton
  · refine ⟨xBar, hxBarS, ?_⟩
    refine Metric.tendsto_atTop.2 ?_
    intro ε hε
    -- When `S` is a singleton, eventual closeness to `S` is exactly convergence to `xBar`.
    rcases (eventuallyCloseToSet_of_clusterSubset
        hKCompact hxK hCluster hε).exists_forall_of_atTop with
      ⟨N, hN⟩
    refine ⟨N, ?_⟩
    intro k hk
    rcases hN k hk with ⟨y, hyS, hyDist⟩
    have hyEq : y = xBar := hSub hyS hxBarS
    simpa [hyEq] using hyDist
  · have hSNontrivial : S.Nontrivial := Set.not_subsingleton_iff.1 hSub
    have hInfsepPos : 0 < S.infsep :=
      (hSFinite.infsep_pos_iff_nontrivial).2 hSNontrivial
    let ε₀ : ℝ := S.infsep / 3
    have hε₀ : 0 < ε₀ := by
      dsimp [ε₀]
      linarith
    have hNear₀ :
        ∀ᶠ k in atTop, ∃ y ∈ S, dist (x k) y < ε₀ :=
      eventuallyCloseToSet_of_clusterSubset hKCompact hxK hCluster hε₀
    rcases hNear₀.exists_forall_of_atTop with ⟨Nnear, hNear₀N⟩
    have hStepDist :
        Tendsto (fun k ↦ dist (x (k + 1)) (x k)) atTop (nhds 0) := by
      simpa [dist_eq_norm] using hStep.norm
    have hStepSmall :
        ∀ᶠ k in atTop, dist (x (k + 1)) (x k) < ε₀ := by
      exact hStepDist.eventually (Iio_mem_nhds hε₀)
    rcases hStepSmall.exists_forall_of_atTop with ⟨Nstep, hStepSmallN⟩
    let N₀ : ℕ := max Nnear Nstep
    let center : ℕ → Point := fun k ↦
      if hk : Nnear ≤ k then Classical.choose (hNear₀N k hk) else xBar
    have hCenter_mem : ∀ k, Nnear ≤ k → center k ∈ S := by
      intro k hk
      dsimp [center]
      simp [hk, (Classical.choose_spec (hNear₀N k hk)).1]
    have hCenter_dist : ∀ k, Nnear ≤ k → dist (x k) (center k) < ε₀ := by
      intro k hk
      dsimp [center]
      simpa [hk] using (Classical.choose_spec (hNear₀N k hk)).2
    have hCenter_eq_succ : ∀ k, N₀ ≤ k → center (k + 1) = center k := by
      intro k hk
      have hkNear : Nnear ≤ k := le_trans (Nat.le_max_left _ _) hk
      have hkNearSucc : Nnear ≤ k + 1 := le_trans hkNear (Nat.le_succ _)
      have hkStep : dist (x (k + 1)) (x k) < ε₀ :=
        hStepSmallN k (le_trans (Nat.le_max_right _ _) hk)
      by_contra hNe
      have hInfsepLe :
          S.infsep ≤ dist (center k) (center (k + 1)) :=
        Set.infsep_le_dist_of_mem
          (hCenter_mem k hkNear)
          (hCenter_mem (k + 1) hkNearSucc)
          (by exact fun hEq ↦ hNe hEq.symm)
      have hTailLe :
          dist (center k) (center (k + 1)) ≤
            dist (center k) (x k) +
              dist (x k) (x (k + 1)) +
                dist (x (k + 1)) (center (k + 1)) := by
        calc
          dist (center k) (center (k + 1)) ≤
              dist (center k) (x k) + dist (x k) (center (k + 1)) := by
                exact dist_triangle _ _ _
          _ ≤ dist (center k) (x k) +
                (dist (x k) (x (k + 1)) + dist (x (k + 1)) (center (k + 1))) := by
                gcongr
                exact dist_triangle _ _ _
          _ = dist (center k) (x k) +
                dist (x k) (x (k + 1)) +
                dist (x (k + 1)) (center (k + 1)) := by
                ring
      have hDistCenter : dist (center k) (x k) < ε₀ := by
        simpa [dist_comm] using hCenter_dist k hkNear
      have hDistCenterSucc : dist (x (k + 1)) (center (k + 1)) < ε₀ :=
        hCenter_dist (k + 1) hkNearSucc
      have hStrict :
          dist (center k) (center (k + 1)) < 3 * ε₀ := by
        have hkStep' : dist (x k) (x (k + 1)) < ε₀ := by
          simpa [dist_comm] using hkStep
        have hAll1 :
            dist (center k) (x k) + dist (x k) (x (k + 1)) < ε₀ + ε₀ := by
          exact add_lt_add hDistCenter hkStep'
        have hAll :
            dist (center k) (x k) + dist (x k) (x (k + 1)) +
                dist (x (k + 1)) (center (k + 1)) <
              3 * ε₀ := by
          have hTmp :
              dist (center k) (x k) + dist (x k) (x (k + 1)) +
                  dist (x (k + 1)) (center (k + 1)) <
                (ε₀ + ε₀) + dist (x (k + 1)) (center (k + 1)) :=
            add_lt_add_left hAll1 _
          have hRight :
              (ε₀ + ε₀) + dist (x (k + 1)) (center (k + 1)) < 3 * ε₀ := by
            nlinarith [hDistCenterSucc]
          exact lt_trans hTmp hRight
        exact lt_of_le_of_lt hTailLe hAll
      have hThree : 3 * ε₀ = S.infsep := by
        dsimp [ε₀]
        ring
      have hThreeLe : 3 * ε₀ ≤ dist (center k) (center (k + 1)) := by
        rw [hThree]
        exact hInfsepLe
      exact False.elim (not_lt_of_ge hThreeLe hStrict)
    have hCenter_const :
        ∀ m : ℕ, center (N₀ + m) = center N₀ := by
      intro m
      induction m with
      | zero =>
          simp
      | succ m hm =>
          have hEq : center (N₀ + m + 1) = center (N₀ + m) := by
            simpa [Nat.add_assoc] using
              hCenter_eq_succ (N₀ + m) (Nat.le_add_right _ _)
          simpa [Nat.add_assoc, hm] using hEq
    let xLim : Point := center N₀
    have hNnear : Nnear ≤ N₀ := Nat.le_max_left _ _
    have hxLimS : xLim ∈ S := by
      dsimp [xLim]
      exact hCenter_mem N₀ hNnear
    have hCenter_tail :
        ∀ k, N₀ ≤ k → dist (x k) xLim < ε₀ := by
      intro k hk
      have hkNear : Nnear ≤ k := le_trans hNnear hk
      have hkEq :
          center k = xLim := by
        have hk' : k = N₀ + (k - N₀) := by
          exact (Nat.add_sub_of_le hk).symm
        rw [hk', hCenter_const]
      simpa [xLim, hkEq] using hCenter_dist k hkNear
    have hUnique_center :
        ∀ {k : ℕ} {y : Point}, N₀ ≤ k → y ∈ S → dist (x k) y < ε₀ → y = xLim := by
      intro k y hk hyS hyDist
      by_contra hNe
      have hInfsepLe : S.infsep ≤ dist y xLim :=
        Set.infsep_le_dist_of_mem hyS hxLimS hNe
      have hDistTail : dist (x k) xLim < ε₀ := hCenter_tail k hk
      have hTriangle : dist y xLim ≤ dist y (x k) + dist (x k) xLim :=
        dist_triangle _ _ _
      have hStrict : dist y xLim < 2 * ε₀ := by
        have hyDist' : dist y (x k) < ε₀ := by
          simpa [dist_comm] using hyDist
        have hSum : dist y (x k) + dist (x k) xLim < ε₀ + ε₀ := by
          nlinarith [hyDist', hDistTail]
        exact lt_of_le_of_lt hTriangle (by simpa [two_mul] using hSum)
      have hTwo : 2 * ε₀ < S.infsep := by
        dsimp [ε₀]
        nlinarith [hInfsepPos]
      have hTwoLt : 2 * ε₀ < dist y xLim := lt_of_lt_of_le hTwo hInfsepLe
      exact False.elim (not_lt_of_ge hTwoLt.le hStrict)
    refine ⟨xLim, hxLimS, Metric.tendsto_atTop.2 ?_⟩
    intro ε hε
    have hNearε :
        ∀ᶠ k in atTop, ∃ y ∈ S, dist (x k) y < min ε ε₀ :=
      eventuallyCloseToSet_of_clusterSubset hKCompact hxK hCluster (lt_min hε hε₀)
    -- Once the auxiliary centers stabilize, any sufficiently close point of `S` must be `xLim`.
    rcases hNearε.exists_forall_of_atTop with ⟨Nε, hNε⟩
    refine ⟨max N₀ Nε, ?_⟩
    intro k hk
    have hkTail : N₀ ≤ k := le_trans (Nat.le_max_left _ _) hk
    have hkNear : Nε ≤ k := le_trans (Nat.le_max_right _ _) hk
    rcases hNε k hkNear with ⟨y, hyS, hyDist⟩
    have hyEq : y = xLim :=
      hUnique_center hkTail hyS (lt_of_lt_of_le hyDist (min_le_right _ _))
    simpa [hyEq] using lt_of_lt_of_le hyDist (min_le_left _ _)

/-- Helper for Chapter03 Theorem 3.5.11: rewriting `s k = -gradient f (x k)` shows that the
auxiliary gradient step sequence converges to `0`. -/
lemma secondOrderStepRule_auxiliaryStep_tendsto_zero
    {D : Set Point} {f : Point → ℝ} {x s d : ℕ → Point} {α : ℕ → ℝ} {x₀ : Point} {ρ σ : ℝ}
    (hD : IsOpen D)
    (hC2 : ContDiffOn ℝ 2 f D)
    (hLevelCompact : IsCompact (negativeCurvatureLevelSet D f x₀))
    (hSeq : IsBoundedNegativeCurvatureDirectionSequenceOn f D x₀ x s d α ρ σ) :
    Tendsto s atTop (nhds 0) := by
  have hGradientNorm :
      Tendsto (fun k ↦ ‖gradient f (x k)‖) atTop (nhds 0) :=
    gradientNorm_tendsto_zero_of_secondOrderStepRule hD hC2 hLevelCompact hSeq
  have hNormEq :
      (fun k ↦ ‖s k‖) = fun k ↦ ‖gradient f (x k)‖ := by
    funext k
    rw [hSeq.gradient_step k]
    simp
  -- The vector limit follows from the norm limit after rewriting `s k`.
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simpa [hNormEq] using hGradientNorm

/-- Helper for Chapter03 Theorem 3.5.11: every combined second-order coefficient
`negativeCurvatureInitialCurvature f (x k) (s k) (d k)` is nonpositive because `(s k, d k)` is a
descent pair. -/
lemma secondOrderStepRule_initialCurvature_nonpos
    {D : Set Point} {f : Point → ℝ} {x s d : ℕ → Point} {α : ℕ → ℝ} {x₀ : Point} {ρ σ : ℝ}
    (hSeq : IsNegativeCurvatureDirectionSequenceOn f D x₀ x s d α ρ σ)
    (k : ℕ) :
    negativeCurvatureInitialCurvature f (x k) (s k) (d k) ≤ 0 := by
  -- Expand the owner once and use the descent-pair sign information on both pieces.
  have hLeft :
      inner ℝ (s k) (gradient f (x k)) ≤ 0 :=
    IsDescentPairAt.inner_left_nonpos (hSeq.descent_pair k)
  have hCurvature :
      hessianQuadraticAt f (x k) (d k) ≤ 0 :=
    IsDescentPairAt.hessianQuadratic_nonpos (hSeq.descent_pair k)
  dsimp [negativeCurvatureInitialCurvature]
  linarith

/-- Helper for Chapter03 Theorem 3.5.11: the sufficient-decrease inequality makes the objective
sequence `f (x k)` nonincreasing. -/
lemma secondOrderStepRule_objectiveStep_le
    {D : Set Point} {f : Point → ℝ} {x s d : ℕ → Point} {α : ℕ → ℝ} {x₀ : Point} {ρ σ : ℝ}
    (hSeq : IsNegativeCurvatureDirectionSequenceOn f D x₀ x s d α ρ σ)
    (k : ℕ) :
    f (x (k + 1)) ≤ f (x k) := by
  -- The accepted step adds a nonnegative scalar multiple of a nonpositive coefficient.
  have hScale_nonneg : 0 ≤ (ρ / 2) * (α k) ^ (2 : ℕ) := by
    have hρ_nonneg : 0 ≤ ρ := hSeq.rho_mem_Ioo.1.le
    positivity
  have hDrop_nonpos :
      (ρ / 2) * (α k) ^ (2 : ℕ) *
          negativeCurvatureInitialCurvature f (x k) (s k) (d k) ≤
        0 := by
    exact mul_nonpos_of_nonneg_of_nonpos hScale_nonneg
      (secondOrderStepRule_initialCurvature_nonpos hSeq k)
  linarith [hSeq.sufficient_decrease k]

/-- Helper for Chapter03 Theorem 3.5.11: the objective values form an antitone sequence. -/
lemma secondOrderStepRule_objectiveAntitone
    {D : Set Point} {f : Point → ℝ} {x s d : ℕ → Point} {α : ℕ → ℝ} {x₀ : Point} {ρ σ : ℝ}
    (hSeq : IsNegativeCurvatureDirectionSequenceOn f D x₀ x s d α ρ σ) :
    Antitone (fun k : ℕ ↦ f (x k)) := by
  -- One-step descent upgrades to antitonicity on `ℕ`.
  refine antitone_nat_of_succ_le fun k ↦ ?_
  exact secondOrderStepRule_objectiveStep_le hSeq k

/-- Helper for Chapter03 Theorem 3.5.11: compactness of the level set prevents the objective
sequence from diverging to `-∞`. -/
lemma secondOrderStepRule_objective_not_tendsto_atBot
    {D : Set Point} {f : Point → ℝ} {x s d : ℕ → Point} {α : ℕ → ℝ} {x₀ : Point} {ρ σ : ℝ}
    (hC2 : ContDiffOn ℝ 2 f D)
    (hLevelCompact : IsCompact (negativeCurvatureLevelSet D f x₀))
    (hSeq : IsNegativeCurvatureDirectionSequenceOn f D x₀ x s d α ρ σ) :
    ¬ Tendsto (fun k : ℕ ↦ f (x k)) atTop atBot := by
  have hContinuousOnD : ContinuousOn f D := hC2.continuousOn
  have hContinuousOnLevel :
      ContinuousOn f (negativeCurvatureLevelSet D f x₀) := by
    -- Restrict the ambient continuity from `D` to the compact level set.
    exact ContinuousOn.mono hContinuousOnD fun _ hx ↦ hx.1
  rcases IsCompact.bddBelow_image hLevelCompact hContinuousOnLevel with ⟨m, hm⟩
  intro hBot
  rw [tendsto_atTop_atBot] at hBot
  rcases hBot (m - 1) with ⟨N, hN⟩
  have hMemN : x N ∈ negativeCurvatureLevelSet D f x₀ :=
    secondOrderStepRule_iterates_memLevelSet hSeq.toIsBoundedNegativeCurvatureDirectionSequenceOn N
  have hmN : m ≤ f (x N) := hm ⟨x N, hMemN, rfl⟩
  have hBotN : f (x N) ≤ m - 1 := hN N le_rfl
  linarith

/-- Helper for Chapter03 Theorem 3.5.11: the monotone objective gaps
`f (x k) - f (x (k + 1))` converge to `0`. -/
lemma secondOrderStepRule_objectiveGap_tendsto_zero
    {D : Set Point} {f : Point → ℝ} {x s d : ℕ → Point} {α : ℕ → ℝ} {x₀ : Point} {ρ σ : ℝ}
    (hC2 : ContDiffOn ℝ 2 f D)
    (hLevelCompact : IsCompact (negativeCurvatureLevelSet D f x₀))
    (hSeq : IsNegativeCurvatureDirectionSequenceOn f D x₀ x s d α ρ σ) :
    Tendsto (fun k ↦ f (x k) - f (x (k + 1))) atTop (nhds 0) := by
  have hAntitone :
      Antitone (fun k : ℕ ↦ f (x k)) :=
    secondOrderStepRule_objectiveAntitone hSeq
  rcases tendsto_atTop_of_antitone hAntitone with hBot | ⟨l, hl⟩
  · exact False.elim <|
      secondOrderStepRule_objective_not_tendsto_atBot hC2 hLevelCompact hSeq hBot
  · have hl_shift : Tendsto (fun k : ℕ ↦ f (x (k + 1))) atTop (nhds l) :=
      hl.comp (tendsto_add_atTop_nat 1)
    -- Subtracting the shifted convergent tail yields the vanishing objective gap.
    simpa using hl.sub hl_shift

/-- Helper for Chapter03 Theorem 3.5.11: the `C²` hypothesis makes `gradient f` continuous on
the open domain `D`. -/
lemma secondOrderStepRule_gradient_continuousOn
    {D : Set Point} {f : Point → ℝ}
    (hD : IsOpen D)
    (hC2 : ContDiffOn ℝ 2 f D) :
    ContinuousOn (gradient f) D := by
  have hC1fderiv : ContDiffOn ℝ 1 (fderiv ℝ f) D := by
    -- Differentiate the `C²` objective once on the open domain.
    simpa using hC2.fderiv_of_isOpen hD (by norm_num)
  have hC1grad : ContDiffOn ℝ 1 (gradient f) D := by
    -- Rewrite the gradient as the Riesz representative of `fderiv`.
    change ContDiffOn ℝ 1
      (fun z ↦ (InnerProductSpace.toDual ℝ Point).symm (fderiv ℝ f z)) D
    exact (InnerProductSpace.toDual ℝ Point).symm.contDiff.comp_contDiffOn hC1fderiv
  exact hC1grad.continuousOn

/-- Helper for Chapter03 Theorem 3.5.11: compactness of the current level set uniformly bounds the
gradient-step sequence `s k = -gradient f (x k)`. -/
lemma secondOrderStepRule_auxiliaryStepNormBound
    {D : Set Point} {f : Point → ℝ} {x s d : ℕ → Point} {α : ℕ → ℝ} {x₀ : Point} {ρ σ : ℝ}
    (hD : IsOpen D)
    (hC2 : ContDiffOn ℝ 2 f D)
    (hLevelCompact : IsCompact (negativeCurvatureLevelSet D f x₀))
    (hSeq : IsNegativeCurvatureDirectionSequenceOn f D x₀ x s d α ρ σ) :
    ∃ Rs ≥ 0, ∀ k, ‖s k‖ ≤ Rs := by
  have hGradCont :
      ContinuousOn (gradient f) (negativeCurvatureLevelSet D f x₀) := by
    exact
      (secondOrderStepRule_gradient_continuousOn hD hC2).mono fun _ hx ↦ hx.1
  rcases hLevelCompact.exists_bound_of_continuousOn hGradCont with ⟨Rs, hRs⟩
  refine ⟨max Rs 0, le_max_right _ _, ?_⟩
  intro k
  have hk_level : x k ∈ negativeCurvatureLevelSet D f x₀ :=
    secondOrderStepRule_iterates_memLevelSet hSeq.toIsBoundedNegativeCurvatureDirectionSequenceOn k
  calc
    ‖s k‖ = ‖gradient f (x k)‖ := by
      rw [hSeq.gradient_step k]
      simp
    _ ≤ Rs := hRs _ hk_level
    _ ≤ max Rs 0 := le_max_left _ _

/-- Helper for Chapter03 Theorem 3.5.11: the search directions `d k` stay in the unit closed ball,
so their range is bounded. -/
lemma secondOrderStepRule_direction_bounded
    {D : Set Point} {f : Point → ℝ} {x s d : ℕ → Point} {α : ℕ → ℝ} {x₀ : Point} {ρ σ : ℝ}
    (hSeq : IsNegativeCurvatureDirectionSequenceOn f D x₀ x s d α ρ σ) :
    Bornology.IsBounded (Set.range d) := by
  refine (Metric.isBounded_closedBall (x := (0 : Point)) (r := 1)).subset ?_
  rintro _ ⟨k, rfl⟩
  simpa [Metric.mem_closedBall, dist_eq_norm, hSeq.direction_unit k]

/-- Helper for Chapter03 Theorem 3.5.11: the auxiliary gradient steps form a bounded sequence
because the iterates stay in a compact level set and `gradient f` is continuous there. -/
lemma secondOrderStepRule_auxiliaryStep_bounded
    {D : Set Point} {f : Point → ℝ} {x s d : ℕ → Point} {α : ℕ → ℝ} {x₀ : Point} {ρ σ : ℝ}
    (hD : IsOpen D)
    (hC2 : ContDiffOn ℝ 2 f D)
    (hLevelCompact : IsCompact (negativeCurvatureLevelSet D f x₀))
    (hSeq : IsNegativeCurvatureDirectionSequenceOn f D x₀ x s d α ρ σ) :
    Bornology.IsBounded (Set.range s) := by
  rcases secondOrderStepRule_auxiliaryStepNormBound hD hC2 hLevelCompact hSeq with
    ⟨Rs, hRs_nonneg, hRs⟩
  refine (Metric.isBounded_closedBall (x := (0 : Point)) (r := Rs)).subset ?_
  rintro _ ⟨k, rfl⟩
  simpa [Metric.mem_closedBall, dist_eq_norm] using hRs k

/-- Helper for Chapter03 Theorem 3.5.11: the Chapter 3.5.6 model term already tends to `0`
along a second-order-step-rule sequence because the auxiliary steps and normalized directions stay
uniformly bounded on the compact level set. -/
lemma secondOrderStepRule_modelTerm_tendsto_zero
    {D : Set Point} {f : Point → ℝ} {x s d : ℕ → Point} {α : ℕ → ℝ}
    {backtrackingExponent : ℕ → ℕ} {x₀ : Point} {ρ σ γ : ℝ}
    (hD : IsOpen D)
    (hC2 : ContDiffOn ℝ 2 f D)
    (hLevelCompact : IsCompact (negativeCurvatureLevelSet D f x₀))
    (hSeq : IsNegativeCurvatureDirectionSequenceOn f D x₀ x s d α ρ σ)
    (hLineSearch :
      IsNegativeCurvatureLineSearchSequence f x s d backtrackingExponent x₀ ρ γ) :
    Tendsto
      (fun k ↦ negativeCurvatureModelTerm (f := f) (x := x) (s := s) (d := d) k)
      atTop (nhds 0) := by
  have hs_bounded :
      Bornology.IsBounded (Set.range s) :=
    secondOrderStepRule_auxiliaryStep_bounded hD hC2 hLevelCompact hSeq
  have hd_bounded :
      Bornology.IsBounded (Set.range d) :=
    secondOrderStepRule_direction_bounded hSeq
  -- Reuse the Chapter 3.5.6 owner theorem once the boundedness side conditions are available.
  exact
    negativeCurvature_model_term_tendsto_zero
      (D := D) (f := f) (x := x) (s := s) (d := d)
      (backtrackingExponent := backtrackingExponent) (x₀ := x₀) (ρ := ρ) (γ := γ)
      hD hC2 hLevelCompact hSeq.mem_domain hs_bounded hd_bounded hLineSearch hSeq.descent_pair

/-- Helper for Chapter03 Theorem 3.5.11: if a fixed positive multiple of `u k ^ 2` is dominated
by a null sequence, then `u k → 0`. -/
theorem secondOrderStepRule_tendstoZeroOfMulSqLeOfTendstoZero
    {a : ℝ} (ha : 0 < a) {u v : ℕ → ℝ}
    (hBound : ∀ k, a * u k ^ 2 ≤ v k)
    (hv : Tendsto v atTop (nhds 0)) :
    Tendsto u atTop (nhds 0) := by
  -- First squeeze the scaled square to zero.
  have hau_sq : Tendsto (fun k ↦ a * u k ^ 2) atTop (nhds 0) := by
    refine squeeze_zero ?_ hBound hv
    intro k
    positivity
  have hu_sq : Tendsto (fun k ↦ u k ^ 2) atTop (nhds 0) := by
    -- Divide by the fixed positive scalar `a` to isolate the squares.
    simpa [one_div, ha.ne', mul_assoc] using
      ((tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ 1 / a) atTop (nhds (1 / a))).mul hau_sq)
  have hu_abs : Tendsto (fun k ↦ |u k|) atTop (nhds 0) := by
    -- Taking square roots converts convergence of squares to convergence of absolute values.
    simpa [Real.sqrt_sq_eq_abs] using Filter.Tendsto.sqrt hu_sq
  exact (tendsto_zero_iff_abs_tendsto_zero _).2 hu_abs

/-- Helper for Chapter03 Theorem 3.5.11: the combined second-order coefficient
`negativeCurvatureInitialCurvature f (x k) (s k) (d k)` converges to `0`. -/
lemma secondOrderStepRule_initialCurvature_tendsto_zero
    {D : Set Point} {f : Point → ℝ} {x s d : ℕ → Point} {α : ℕ → ℝ} {x₀ : Point} {ρ σ : ℝ}
    (hD : IsOpen D)
    (hC2 : ContDiffOn ℝ 2 f D)
    (hLevelCompact : IsCompact (negativeCurvatureLevelSet D f x₀))
    (hSeq : IsNegativeCurvatureDirectionSequenceOn f D x₀ x s d α ρ σ) :
    Tendsto (fun k ↦ negativeCurvatureInitialCurvature f (x k) (s k) (d k))
      atTop (nhds 0) := by
  have hPairing :
      Tendsto (fun k ↦ inner ℝ (s k) (gradient f (x k))) atTop (nhds 0) :=
    negativeCurvatureDirection_firstOrderPairing_tendsto_zero hD hC2 hLevelCompact hSeq.toIsBoundedNegativeCurvatureDirectionSequenceOn
  have hCurvature :
      Tendsto (fun k ↦ hessianQuadraticAt f (x k) (d k)) atTop (nhds 0) :=
    negativeCurvatureDirection_hessianQuadratic_tendsto_zero hD hC2 hLevelCompact hSeq.toIsBoundedNegativeCurvatureDirectionSequenceOn
  -- Add the vanishing first- and second-order contributions in the source owner.
  have hTwoPairing :
      Tendsto (fun k ↦ 2 * inner ℝ (s k) (gradient f (x k))) atTop (nhds 0) := by
    simpa using tendsto_const_nhds.mul hPairing
  have hSum :
      Tendsto
        (fun k ↦ 2 * inner ℝ (s k) (gradient f (x k)) + hessianQuadraticAt f (x k) (d k))
        atTop (nhds 0) := by
    simpa using hTwoPairing.add hCurvature
  simpa [negativeCurvatureInitialCurvature] using hSum

/-- Helper for Chapter03 Theorem 3.5.11: the sufficient-decrease estimate forces the scaled
quantity `(α k)^2 * (-negativeCurvatureInitialCurvature ...)` to converge to `0`. -/
lemma secondOrderStepRule_scaledInitialCurvature_tendsto_zero
    {D : Set Point} {f : Point → ℝ} {x s d : ℕ → Point} {α : ℕ → ℝ} {x₀ : Point} {ρ σ : ℝ}
    (hC2 : ContDiffOn ℝ 2 f D)
    (hLevelCompact : IsCompact (negativeCurvatureLevelSet D f x₀))
    (hSeq : IsNegativeCurvatureDirectionSequenceOn f D x₀ x s d α ρ σ) :
    Tendsto
      (fun k ↦ (α k) ^ (2 : ℕ) *
        (-negativeCurvatureInitialCurvature f (x k) (s k) (d k)))
      atTop (nhds 0) := by
  have hGap :
      Tendsto (fun k ↦ f (x k) - f (x (k + 1))) atTop (nhds 0) :=
    secondOrderStepRule_objectiveGap_tendsto_zero hC2 hLevelCompact hSeq
  have hρ_pos : 0 < ρ := hSeq.rho_mem_Ioo.1
  have hScaled_nonneg :
      ∀ k,
        0 ≤ (α k) ^ (2 : ℕ) *
          (-negativeCurvatureInitialCurvature f (x k) (s k) (d k)) := by
    intro k
    have hNonpos :
        negativeCurvatureInitialCurvature f (x k) (s k) (d k) ≤ 0 :=
      secondOrderStepRule_initialCurvature_nonpos hSeq k
    have hNeg_nonneg :
        0 ≤ -negativeCurvatureInitialCurvature f (x k) (s k) (d k) := by
      linarith
    exact mul_nonneg (sq_nonneg (α k)) hNeg_nonneg
  have hScaled_le :
      ∀ k,
        (α k) ^ (2 : ℕ) *
            (-negativeCurvatureInitialCurvature f (x k) (s k) (d k)) ≤
          (2 / ρ) * (f (x k) - f (x (k + 1))) := by
    intro k
    have hDrop :
        (ρ / 2) * ((α k) ^ (2 : ℕ) *
            (-negativeCurvatureInitialCurvature f (x k) (s k) (d k))) ≤
          f (x k) - f (x (k + 1)) := by
      have hStep := hSeq.sufficient_decrease k
      linarith
    have hρu :
        ρ * ((α k) ^ (2 : ℕ) *
            (-negativeCurvatureInitialCurvature f (x k) (s k) (d k))) ≤
          2 * (f (x k) - f (x (k + 1))) := by
      nlinarith [hDrop]
    have hDiv :
        (α k) ^ (2 : ℕ) *
            (-negativeCurvatureInitialCurvature f (x k) (s k) (d k)) ≤
          (2 * (f (x k) - f (x (k + 1)))) / ρ := by
      exact (le_div_iff₀ hρ_pos).2 (by simpa [mul_comm, mul_left_comm, mul_assoc] using hρu)
    simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hDiv
  have hUpper :
      Tendsto (fun k ↦ (2 / ρ) * (f (x k) - f (x (k + 1)))) atTop (nhds 0) := by
    simpa [mul_comm, mul_left_comm, mul_assoc] using hGap.const_mul (2 / ρ)
  -- Squeeze the nonnegative scaled curvature term beneath the vanishing objective-gap majorant.
  exact squeeze_zero hScaled_nonneg hScaled_le hUpper

/-- Helper for Chapter03 Theorem 3.5.11: if the accepted step sizes fail to converge to `0`,
then some strict-mono subsequence stays uniformly bounded below by a positive constant. -/
lemma secondOrderStepRule_badAlphaSubseq
    {α : ℕ → ℝ}
    (hα_pos : ∀ k, 0 < α k)
    (hNot : ¬ Tendsto α atTop (nhds 0)) :
    ∃ ε > 0, ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ n, ε ≤ α (φ n) := by
  rw [Metric.tendsto_nhds] at hNot
  push Not at hNot
  rcases hNot with ⟨ε, hε, hfreq⟩
  have hfreq_ge : ∃ᶠ k in atTop, ε ≤ α k := by
    refine hfreq.mono ?_
    intro k hk
    have hk' : ε ≤ |α k| := by
      simpa [Real.dist_eq] using hk
    simpa [abs_of_pos (hα_pos k)] using hk'
  obtain ⟨φ, hφmono, hφge⟩ := Filter.extraction_of_frequently_atTop hfreq_ge
  exact ⟨ε, hε, φ, hφmono, hφge⟩

/-- Helper for Chapter03 Theorem 3.5.11: a bad accepted-scale subsequence can be refined to one
with constant backtracking exponent. -/
lemma secondOrderStepRule_constantExponentSubseq_of_alpha_lb
    {D : Set Point} {f : Point → ℝ} {x s d : ℕ → Point} {α : ℕ → ℝ}
    {backtrackingExponent : ℕ → ℕ} {x₀ : Point} {ρ σ γ : ℝ}
    (hLineSearch :
      IsNegativeCurvatureLineSearchSequence f x s d backtrackingExponent x₀ ρ γ)
    (hα : ∀ k, α k = γ ^ backtrackingExponent k)
    {ε : ℝ} (hε : 0 < ε)
    {φ : ℕ → ℕ} (hφmono : StrictMono φ)
    (hLower : ∀ n, ε ≤ α (φ n)) :
    ∃ β : ℕ, ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      ∀ n, backtrackingExponent (φ (ψ n)) = β := by
  rcases hLineSearch with ⟨_, hγ, _, _⟩
  let u : ℕ → ℕ := fun n ↦ backtrackingExponent (φ n)
  have hu_bdd : BddAbove (Set.range u) := by
    by_contra hu_unbdd
    obtain ⟨ψ, hψmono, hψexp⟩ :=
      unbounded_nat_subsequence_tendsto_atTop (u := u) hu_unbdd
    have hpow :
        Tendsto (fun n : ℕ ↦ γ ^ n) atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (le_of_lt hγ.1) hγ.2
    have hpowSub :
        Tendsto (fun n ↦ γ ^ backtrackingExponent (φ (ψ n))) atTop (nhds 0) := by
      change Tendsto ((fun n : ℕ ↦ γ ^ n) ∘ (u ∘ ψ)) atTop (nhds 0)
      exact hpow.comp hψexp
    have hAlphaSub :
        Tendsto (fun n ↦ α (φ (ψ n))) atTop (nhds 0) := by
      have hEq :
          (fun n ↦ α (φ (ψ n))) =ᶠ[atTop]
            fun n ↦ γ ^ backtrackingExponent (φ (ψ n)) := by
        exact Filter.Eventually.of_forall fun n ↦ by simp [hα]
      exact Tendsto.congr' hEq.symm hpowSub
    have hEventuallySmall : ∀ᶠ n in atTop, α (φ (ψ n)) < ε :=
      hAlphaSub.eventually (Iio_mem_nhds hε)
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hEventuallySmall
    have hLowerN : ε ≤ α (φ (ψ N)) := hLower (ψ N)
    exact not_lt_of_ge hLowerN (hN N le_rfl)
  rcases hu_bdd with ⟨βMax, hβMax⟩
  have hRangeSubset : Set.range u ⊆ Set.Icc 0 βMax := by
    intro m hm
    rcases hm with ⟨n, rfl⟩
    exact ⟨Nat.zero_le _, hβMax ⟨n, rfl⟩⟩
  have hRangeFinite : (Set.range u).Finite :=
    (Set.finite_Icc 0 βMax).subset hRangeSubset
  obtain ⟨β', hβ⟩ := hRangeFinite.exists_infinite_fiber
    fun n ↦ (⟨u n, Set.mem_range_self n⟩ : Set.range u)
  have hβSet :
      Set.Infinite
        ((fun n ↦ (⟨u n, Set.mem_range_self n⟩ : Set.range u)) ⁻¹'
          ({β'} : Set (Set.range u))) := Set.infinite_coe_iff.mp hβ
  let β : ℕ := β'.1
  have hFrequent : ∀ N : ℕ, ∃ n > N, u n = β := by
    intro N
    obtain ⟨n, hnmem, hNn⟩ := hβSet.exists_gt N
    exact ⟨n, hNn, by simpa [u, β] using congrArg Subtype.val hnmem⟩
  obtain ⟨ψ, hψmono, hψconst⟩ := Nat.exists_strictMono_subsequence hFrequent
  exact ⟨β, ψ, hψmono, fun n ↦ by simpa [u] using hψconst n⟩

end
